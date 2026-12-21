#!/usr/bin/env python3
"""
find_producers.py - Discover Indian hip-hop (DHH) producers, rank them by the
YouTube popularity of the songs they produced, and export contact leads to CSV.

Pipeline
  1. Genius discovery  seed artists -> top songs -> title, pageviews, producer credits
  2. YouTube views     each produced song -> viewCount of the best-matching upload
  3. Aggregate & tier  per producer: total views, hit count, notable songs, tier
  4. Enrichment        Instagram handle (Genius artist profile) + email (YouTube descriptions)
  5. Instagram         followers + bio contacts via Apify; producers with no handle on
                       Genius are found by Instagram name search (optional, APIFY_TOKEN)
  Export               dhh_producers.csv sorted by Total YT Views, plus
                       dhh_producers_songs.csv (per-song audit trail)

YouTube quota: 10,000 free units/day. search().list = 100 units, videos().list = 1.
Every API response is cached in .dhh_cache.json, so when the quota runs out you can
re-run the next day and already-looked-up songs/producers cost nothing.

Usage
  python find_producers.py
  python find_producers.py --seeds 'Seedhe Maut, Rawal, KR$NA' --songs-per-artist 15
  python find_producers.py --skip-email      # Genius + view counts only, saves quota
"""

from __future__ import annotations

import argparse
import contextlib
import html
import json
import logging
import os
import re
import sys
import time
import unicodedata
from dataclasses import asdict, dataclass, field
from pathlib import Path
from urllib.parse import quote_plus, unquote

import lyricsgenius
import pandas as pd
import requests
from dotenv import load_dotenv
from googleapiclient.discovery import build
from googleapiclient.errors import HttpError
from requests.exceptions import HTTPError

# --------------------------------------------------------------------------- #
# Configuration
# --------------------------------------------------------------------------- #

# Indian hip-hop artists only - their producers are what we collect. Mid-size
# artists surface mid / lower-mid producers; megastars mostly surface High-End ones.
SEED_ARTISTS = [
    # original list
    "Seedhe Maut", "Rawal", "Yashraj", "Farhan Khan", "Dhanji", "The Siege", "Karun",
    "Yungsta", "Shreyas", "Ahmer", "J Trix", "Divine", "KR$NA", "Prabh Deep",
    # mid-tier / underground DHH
    "Encore ABJ", "Fotty Seven", "Ikka", "Kaam Bhaari", "Sikander Kahlon", "Naezy",
    "MC Altaf", "Tsumyoki", "Chaar Diwaari", "Lashcurry", "Tienas", "Arpit Bala",
    "Brodha V", "Smokey the Ghost", "MC Kode", "Dino James", "Siyaahi", "Muhfaad",
    "Bella", "Deep Kalsi", "Dee MC", "Agsy", "Abhi the Nomad", "Rapper Big Deal",
    "Paradox", "Hanumankind", "Bali", "Qaab", "Naam Sujal", "DeeKing", "Frappe Ash",
    "Karma", "OG Lucifer", "MC Square",
]

# Seeds whose name is ambiguous on Genius (or only exists as "Name (IND)"):
# pin them to the right Genius artist id. Find ids via the artist page's API link
# or by checking the log line "-> Genius artist '...'" after a run.
SEED_GENIUS_IDS = {
    "Encore ABJ": 1050179,
    "Bella": 2778153,      # Bella (IND), not Bella Poarch
    "Paradox": 3509765,    # Paradox (IND)
    "Bali": 2598384,       # Bali (IND)
    "Karma": 2196772,      # Karma (DHH)
    "MC Square": 170846,
}

SONGS_PER_ARTIST = 25           # Genius songs (by popularity) per seed; deep cuts surface newer producers
PRIMARY_ARTIST_ONLY = True      # skip the seed's guest features (Bollywood / Punjabi-pop placements)
MIN_VIEWS = 50_000              # songs below this YouTube view count are dropped (no beginners)
HIGH_END_MIN_VIEWS = 5_000_000  # total views >= this -> High-End
MID_TIER_MIN_VIEWS = 500_000    # total views >= this -> Mid-Tier, else Lower-Mid
OUTPUT_TIERS = ("Mid-Tier", "Lower-Mid")  # tiers written to the CSV (--include-high-end adds High-End)

SCRIPT_DIR = Path(__file__).resolve().parent
OUTPUT_CSV = "dhh_producers.csv"
CACHE_FILE = SCRIPT_DIR / ".dhh_cache.json"
CACHE_TTL_DAYS = 14

GENIUS_SLEEP = 0.5   # seconds between Genius requests
YOUTUBE_SLEEP = 0.2  # seconds between YouTube requests

# Genius often stores the song's official YouTube link. Checking it costs 1 quota
# unit (videos().list) instead of 100 (search().list), so try it first.
USE_GENIUS_YOUTUBE_LINKS = True
SONG_SEARCH_RESULTS = 5
# Songs without a Genius YouTube link need a 100-unit search. Cap them per run so
# quota is left for email searches; the rest are picked up on the next run.
MAX_SONG_SEARCHES_PER_RUN = 40

EMAIL_QUERIES = ("{name} type beat", "{name} producer")  # 2nd runs only if 1st finds nothing
EMAIL_VIDEOS_TO_SCAN = 3
# "<Producer> type beat" videos are mostly uploaded by *other* beatmakers, so their
# descriptions carry those uploaders' emails. When True, an email is kept only if the
# video is on a channel named after the producer, or the address contains their name.
STRICT_EMAIL_MATCH = True

# Instagram followers + bio contacts via Apify (Instagram blocks anonymous lookups).
# Needs APIFY_TOKEN in .env; skipped without it. Apify's free plan includes $5 of
# usage per month - this stage never spends more than APIFY_MAX_USD_PER_RUN, nor
# more than what is left of the month's free credit. Results are cached, so a
# re-run only pays for producers not looked up yet.
APIFY_PROFILE_ACTOR = "apify~instagram-profile-scraper"
APIFY_SEARCH_ACTOR = "apify~instagram-search-scraper"
APIFY_PRICE_PER_PROFILE = 0.0026        # USD, free-plan price per profile
APIFY_PRICE_PER_SEARCH_RESULT = 0.0027  # USD, free-plan price per search result
APIFY_MAX_USD_PER_RUN = 1.50
APIFY_RUN_TIMEOUT_SECS = 3600  # the search actor is slow (minutes even for a few names)
APIFY_POLL_SECS = 5
IG_SEARCH_RESULTS = 3  # accounts fetched per name search for producers with no known handle

OUTPUT_COLUMNS = [
    "Producer",
    "Tier",
    "Hit Count",
    "Notable Songs",
    "Total YT Views",
    "Instagram",
    "IG Followers",
    "IG Contact",
    "Email",
    "Genius URL",
]

# --------------------------------------------------------------------------- #
# Regex & constants
# --------------------------------------------------------------------------- #

EMAIL_RE = re.compile(r"[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}")
JUNK_EMAIL_RE = re.compile(r"(\.(png|jpe?g|gif|webp|svg)$|@example\.com$)", re.I)
YOUTUBE_ID_RE = re.compile(r"(?:[?&]v=|youtu\.be/|/embed/|/shorts/)([A-Za-z0-9_-]{11})")
INSTAGRAM_URL_RE = re.compile(r"instagram\.com/([A-Za-z0-9._]{1,30})", re.I)
INSTAGRAM_HANDLE_RE = re.compile(r"[A-Za-z0-9._]{1,30}")
INSTAGRAM_RESERVED_PATHS = {"p", "reel", "reels", "explore", "accounts", "stories", "tv", "about"}
PHONE_RE = re.compile(r"(?<![\w+])\+?\d[\d \-]{8,16}\d(?!\w)")
MENTION_RE = re.compile(r"@([A-Za-z0-9._]{2,30})")
# Bio lines like "Mgmt: @xyz" / "Bookings - @abc" point at whoever handles contact.
CONTACT_LINE_RE = re.compile(
    r"\b(mgmt|management|manager|managed|booking|bookings|enquir\w*|inquir\w*|business|contact|collab\w*|work)\b",
    re.I,
)
# A searched account only counts as the producer's if it looks like a music account
# ('produc' alone would match 'Products', 'music' alone 'Musical Instrument Store')...
MUSIC_HINT_RE = re.compile(
    r"(producer|production|produced|\bprod\b|beat(?:s|z|maker)?\b|\bmusic\b|musician|composer|songwriter"
    r"|\brap\b|rapper|hip[ -]?hop|\bdj\b|mixing|mastering|audio engineer|sound engineer|\brecords\b"
    r"|🎹|🎧|🎵|🎶|🎤|🎛)",
    re.I,
)
# ...and doesn't look like a same-named shop, tattoo studio, illustrator, etc.
NOT_PRODUCER_RE = re.compile(
    r"(tattoo|illustrat|fashion|clothing|apparel|boutique|\bshop\b|\bstore\b|guitars|photograph|makeup"
    r"|salon|poetry|\bwriter\b|real estate|supplement|t-?shirt|\btees\b|wedding|🛒)",
    re.I,
)
# What may surround the name in a handle: 'bhaaribeatz_official', 'realrakht', 'illanoyz187'.
HANDLE_AFFIX_RE = re.compile(r"(?:official|music|musik|beats|beatz|prod|producer|the|real|its|iam|dj|thisis|\d)*")
SEARCH_PUNCTUATION_RE = re.compile(r"[!?.,:;\-+=*&%$#@/\\~^|<>()\[\]{}\"'`]")
NAME_SUFFIX_RE = re.compile(r"\s*\((?:[A-Z]{2,3}|producer|music|musician|beats?)\)\s*$", re.I)
NON_SONG_RE = re.compile(
    r"\b(tracklist|track list|album art|liner notes|credits|interview|skit|setlist"
    r"|snippet|translation)\b",
    re.I,
)
TITLE_EXTRAS_RE = re.compile(r"\s*[(\[](?:ft|feat|featuring|prod|with)\b[^)\]]*[)\]]", re.I)
NON_ORIGINAL_VIDEO_RE = re.compile(
    r"\b(react\w*|jukebox|full album|slowed|reverb|8d|lofi|lo-fi|cover|karaoke"
    r"|instrumental|remix|type beat)\b",
    re.I,
)
API_KEY_RE = re.compile(r"(key=)[^&\s\"']+")
ARTIST_SPLIT_RE = re.compile(r"\s*(?:&|,|\+|\bx\b|\band\b)\s*", re.I)
NAME_STOPWORDS = {"the", "on", "beat", "beats", "prod", "music", "official", "producer", "dj", "and"}

QUOTA_REASONS = {"quotaExceeded", "dailyLimitExceeded", "dailyLimitExceededUnreg"}
FATAL_YT_REASONS = {
    "keyInvalid",
    "keyExpired",
    "API_KEY_INVALID",
    "accessNotConfigured",
    "SERVICE_DISABLED",
    "API_KEY_SERVICE_BLOCKED",
    "API_KEY_HTTP_REFERRER_BLOCKED",
    "API_KEY_IP_ADDRESS_BLOCKED",
    "ipRefererBlocked",
}
PLACEHOLDER_PREFIX = "your_"

_MISSING = object()

log = logging.getLogger("find_producers")


class QuotaExceeded(Exception):
    """YouTube daily quota is used up; only cached responses are available."""


class SearchDeferred(Exception):
    """Uncached search skipped because this run's song-search budget is spent."""


class FatalAPIError(Exception):
    """Bad credentials / disabled API - no point continuing."""


# --------------------------------------------------------------------------- #
# Data model
# --------------------------------------------------------------------------- #


@dataclass
class Song:
    id: int
    title: str
    artist: str
    url: str
    pageviews: int | None
    producers: list[dict]    # [{'id', 'name', 'url'}] from Genius producer_artists
    youtube_ids: list[str]   # YouTube links Genius already has for this song
    yt_views: int = 0
    yt_video_id: str = ""
    yt_video_title: str = ""
    yt_status: str = ""

    @property
    def label(self) -> str:
        return f"{self.title} - {self.artist}"


@dataclass
class Producer:
    name: str
    genius_url: str
    genius_ids: list[int] = field(default_factory=list)
    songs: list[Song] = field(default_factory=list)
    instagram: str = ""
    emails: list[str] = field(default_factory=list)
    ig_followers: int | None = None
    ig_contact: list[str] = field(default_factory=list)  # emails / phones / mgmt handles / links from the bio

    @property
    def total_views(self) -> int:
        return sum(s.yt_views for s in self.songs)


# --------------------------------------------------------------------------- #
# Helpers
# --------------------------------------------------------------------------- #


def _norm(text: str) -> str:
    """Lowercase alphanumerics only, accents stripped: 'KR$NA' -> 'krna'."""
    decomposed = unicodedata.normalize("NFKD", text or "")
    return "".join(ch for ch in decomposed if ch.isalnum()).casefold()


def _clean_title(title: str) -> str:
    """'Nanchaku (Ft. MC STΔN)' -> 'Nanchaku'."""
    return TITLE_EXTRAS_RE.sub("", title or "").strip()


def _name_tokens(name: str) -> list[str]:
    """Distinctive parts of a producer name: 'Sez on the Beat' -> ['sez']."""
    tokens = [_norm(t) for t in re.split(r"[\s&,._-]+", name)]
    tokens = [t for t in tokens if len(t) >= 3 and t not in NAME_STOPWORDS]
    return tokens or ([_norm(name)] if len(_norm(name)) >= 2 else [])


def _youtube_id(url: str) -> str | None:
    match = YOUTUBE_ID_RE.search(url or "")
    return match.group(1) if match else None


def _describe_error(exc: Exception) -> str:
    """Short, key-free error text (HttpError's str() embeds the URL with the API key)."""
    text = f"HTTP {exc.status_code}: {exc.reason}" if isinstance(exc, HttpError) else str(exc)
    return API_KEY_RE.sub(r"\1***", text)


class RedactingFormatter(logging.Formatter):
    def format(self, record: logging.LogRecord) -> str:
        return API_KEY_RE.sub(r"\1***", super().format(record))


def tier_for(total_views: int) -> str:
    if total_views >= HIGH_END_MIN_VIEWS:
        return "High-End"
    if total_views >= MID_TIER_MIN_VIEWS:
        return "Mid-Tier"
    return "Lower-Mid"


def clean_instagram_handle(raw: str) -> str:
    """Genius' instagram_name is free text: usually a handle, sometimes a full
    (even Google-redirect) URL. Return a bare handle, or "" if none is usable."""
    text = unquote(raw.strip())
    urls = INSTAGRAM_URL_RE.findall(text)
    handle = urls[-1] if urls else text.lstrip("@").strip("/")
    if not INSTAGRAM_HANDLE_RE.fullmatch(handle) or handle.casefold() in INSTAGRAM_RESERVED_PATHS:
        return ""
    return handle


def instagram_fallback_url(name: str) -> str:
    query = f'site:instagram.com "{name}" beats OR producer'
    return "https://www.google.com/search?q=" + quote_plus(query, safe=":")


def email_fallback_url(name: str) -> str:
    query = f'"{name}" producer email OR "@gmail.com"'
    return "https://www.google.com/search?q=" + quote_plus(query, safe=":")


def extract_emails(text: str) -> list[str]:
    emails: list[str] = []
    for raw in EMAIL_RE.findall(text or ""):
        email = raw.lower()
        if not JUNK_EMAIL_RE.search(email) and email not in emails:
            emails.append(email)
    return emails


def _email_belongs_to(email: str, producer: str, channel: str) -> bool:
    """Heuristic: is this the producer's own address, not a random uploader's?"""
    tokens = _name_tokens(producer)
    if not tokens:
        return False

    def mentions_producer(text: str) -> bool:
        normalized = _norm(text)
        return all(t in normalized for t in tokens)

    return mentions_producer(channel) or mentions_producer(email)


def extract_bio_contacts(profile: dict) -> list[str]:
    """Contact details an Instagram bio exposes: emails, phone numbers, the
    @handles on 'mgmt / bookings / contact' lines, and the bio links."""
    bio = profile.get("biography") or ""
    contacts = extract_emails(bio)
    without_emails = EMAIL_RE.sub(" ", bio)
    for raw in PHONE_RE.findall(without_emails):
        digits = re.sub(r"\D", "", raw)
        if 10 <= len(digits) <= 13:
            contacts.append(raw.strip())
    for line in without_emails.splitlines():
        if CONTACT_LINE_RE.search(line):
            contacts.extend(f"@{m}" for m in MENTION_RE.findall(line))
    contacts.extend(profile.get("links") or [])
    return list(dict.fromkeys(contacts))


def instagram_search_term(name: str) -> str:
    """Producer name as you'd type it into Instagram search:
    'Moody (IND)' -> 'Moody', 'Shikhar Manchanda a.k.a. RĀKHIS' -> 'RĀKHIS', 'Prod. Ras-Hop' -> 'Ras Hop'.
    Punctuation is dropped because Apify's search actor rejects it."""
    term = re.split(r"\ba\.?k\.?a\b\.?", name, flags=re.I)[-1]
    term = NAME_SUFFIX_RE.sub("", term)
    term = re.sub(r"^\s*prod(?:\.|uced by)?\s+", "", term, flags=re.I)
    term = " ".join(SEARCH_PUNCTUATION_RE.sub(" ", term).split())
    return term or " ".join(SEARCH_PUNCTUATION_RE.sub(" ", name).split())


def pick_instagram_account(name: str, candidates: list[dict]) -> dict | None:
    """The searched account that is this producer: its username or display name
    must match the producer's name, and it must look like a music account."""
    target = _norm(instagram_search_term(name))
    if not target:
        return None

    def exact_name(c: dict) -> bool:
        return target in (_norm(c.get("username", "")), _norm(c.get("fullName", "")))

    def same_name(c: dict) -> bool:
        for field in (_norm(c.get("username", "")), _norm(c.get("fullName", ""))):
            if field == target:
                return True
            # 'bhaaribeatz' in 'bhaaribeatzofficial', but not 'compa' in 'zeemusiccompany'
            start = field.find(target)
            if len(target) >= 5 and start >= 0:
                if HANDLE_AFFIX_RE.fullmatch(field[:start]) and HANDLE_AFFIX_RE.fullmatch(field[start + len(target):]):
                    return True
        return False

    def musical(c: dict) -> bool:
        text = " ".join(str(c.get(k) or "") for k in ("biography", "businessCategoryName", "fullName"))
        if NOT_PRODUCER_RE.search(text):
            return False
        # Many producers only have Instagram's generic creator category; accept that on an exact name match.
        creator = (c.get("businessCategoryName") or "") in ("Artist", "Musician")
        return bool(MUSIC_HINT_RE.search(text)) or (creator and exact_name(c))

    matches = [c for c in candidates if same_name(c) and musical(c)]
    return max(matches, key=lambda c: c.get("followersCount") or 0) if matches else None


# --------------------------------------------------------------------------- #
# Cache
# --------------------------------------------------------------------------- #


class JsonCache:
    """Small persistent key/value store so re-runs don't re-spend API quota."""

    def __init__(self, path: Path, ttl_days: float, read_enabled: bool = True):
        self.path = path
        self.ttl_seconds = ttl_days * 86_400
        self.read_enabled = read_enabled
        self._data: dict[str, dict] = {}
        self._unsaved = 0
        if path.exists():
            try:
                self._data = json.loads(path.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError) as exc:
                log.warning("Ignoring unreadable cache %s (%s)", path, exc)

    def get(self, key: str):
        if not self.read_enabled:
            return _MISSING
        entry = self._data.get(key)
        if not entry or time.time() - entry.get("t", 0) > self.ttl_seconds:
            return _MISSING
        return entry.get("v")

    def set(self, key: str, value) -> None:
        self._data[key] = {"t": time.time(), "v": value}
        self._unsaved += 1
        if self._unsaved >= 25:
            self.save()

    def save(self) -> None:
        if not self._unsaved:
            return
        try:
            tmp = self.path.with_suffix(".tmp")
            tmp.write_text(json.dumps(self._data), encoding="utf-8")
            tmp.replace(self.path)
            self._unsaved = 0
        except OSError as exc:
            log.warning("Could not write cache %s (%s)", self.path, exc)


# --------------------------------------------------------------------------- #
# Genius
# --------------------------------------------------------------------------- #


class GeniusClient:
    def __init__(self, token: str, cache: JsonCache):
        self.api = lyricsgenius.Genius(token, timeout=15, sleep_time=GENIUS_SLEEP, retries=3)
        self.cache = cache

    @staticmethod
    def _request(fn, *args, **kwargs) -> dict:
        try:
            return fn(*args, **kwargs) or {}
        except HTTPError as exc:
            # lyricsgenius < 3.4 puts the status code in args[0] and leaves .response unset
            status = exc.response.status_code if exc.response is not None else (exc.args or [None])[0]
            if status == 401:
                raise FatalAPIError(
                    "Genius rejected the access token (401). Check GENIUS_ACCESS_TOKEN in .env."
                ) from exc
            raise

    def find_artist(self, name: str) -> dict | None:
        """Resolve a seed name to {'id', 'name'} on Genius."""
        pinned = {_norm(seed): artist_id for seed, artist_id in SEED_GENIUS_IDS.items()}.get(_norm(name))
        if pinned:
            return {"id": pinned, "name": f"{name} (pinned id {pinned})"}

        key = f"genius:artist-search:{_norm(name)}"
        cached = self.cache.get(key)
        if cached is not _MISSING:
            return cached

        target = _norm(name)
        hits = self._request(self.api.search_songs, name).get("hits", [])
        song_artists = [
            h["result"]["primary_artist"]
            for h in hits
            if (h.get("result") or {}).get("primary_artist", {}).get("id")
        ]
        match = next((a for a in song_artists if _norm(a["name"]) == target), None)

        if match is None:
            # The developer API has no artist search; fall back to the public one.
            try:
                response = self._request(self.api.search_artists, name, per_page=10)
                artists = [
                    h["result"]
                    for section in response.get("sections", [])
                    if section.get("type") == "artist"
                    for h in section.get("hits", [])
                ]
                match = next((a for a in artists if _norm(a["name"]) == target), None)
                match = match or (artists[0] if artists else None)
            except FatalAPIError:
                raise
            except Exception as exc:
                log.debug("Genius public artist search failed for %r: %s", name, exc)

        if match is None:
            # Whole-word match only ("Raga" must not pick "Ragal Ironbull").
            words = set(re.findall(r"\w+", name.casefold()))
            match = next(
                (a for a in song_artists if words <= set(re.findall(r"\w+", a["name"].casefold()))),
                None,
            )

        result = {"id": match["id"], "name": match["name"]} if match else None
        self.cache.set(key, result)
        return result

    def top_song_ids(self, artist_id: int, limit: int) -> list[int]:
        """IDs of the artist's most popular songs, skipping tracklists/translations etc."""
        key = f"genius:artist-songs:{artist_id}:{limit}:{'primary' if PRIMARY_ARTIST_ONLY else 'all'}"
        cached = self.cache.get(key)
        if cached is not _MISSING:
            return cached

        song_ids: list[int] = []
        page = 1
        while page and len(song_ids) < limit:
            response = self._request(
                self.api.artist_songs, artist_id, per_page=50, page=page, sort="popularity"
            )
            for song in response.get("songs", []):
                primary = song.get("primary_artist") or {}
                if (
                    (PRIMARY_ARTIST_ONLY and primary.get("id") != artist_id)
                    or primary.get("name", "").casefold().startswith("genius ")
                    or NON_SONG_RE.search(song.get("title", ""))
                    or song.get("lyrics_state") == "unreleased"
                ):
                    continue
                song_ids.append(song["id"])
                if len(song_ids) >= limit:
                    break
            page = response.get("next_page")

        self.cache.set(key, song_ids)
        return song_ids

    def song(self, song_id: int) -> Song:
        key = f"genius:song:{song_id}"
        cached = self.cache.get(key)
        if cached is not _MISSING:
            try:
                return Song(**cached)
            except TypeError:
                pass  # cache written by an older version of this script

        data = self._request(self.api.song, song_id).get("song") or {}
        song = Song(
            id=song_id,
            title=(data.get("title") or "").strip(),
            artist=((data.get("primary_artist") or {}).get("name") or "").strip(),
            url=data.get("url") or "",
            pageviews=(data.get("stats") or {}).get("pageviews"),
            producers=[
                {"id": p["id"], "name": p["name"].strip(), "url": p.get("url") or ""}
                for p in data.get("producer_artists") or []
                if p.get("id") and p.get("name")
            ],
            youtube_ids=[
                vid
                for m in data.get("media") or []
                if m.get("provider") == "youtube" and (vid := _youtube_id(m.get("url", "")))
            ],
        )
        self.cache.set(key, asdict(song))
        return song

    def instagram_handle(self, artist_id: int) -> str:
        key = f"genius:artist-instagram:{artist_id}"
        cached = self.cache.get(key)
        if cached is not _MISSING:
            return cached

        data = self._request(self.api.artist, artist_id).get("artist") or {}
        handle = clean_instagram_handle(data.get("instagram_name") or "")
        self.cache.set(key, handle)
        return handle


# --------------------------------------------------------------------------- #
# YouTube
# --------------------------------------------------------------------------- #


def _youtube_error_reasons(exc: HttpError) -> set[str]:
    try:
        error = json.loads(exc.content.decode("utf-8")).get("error", {})
    except (ValueError, AttributeError):
        return set()
    reasons = {e.get("reason", "") for e in error.get("errors", []) if isinstance(e, dict)}
    reasons |= {d.get("reason", "") for d in error.get("details", []) if isinstance(d, dict)}
    return reasons - {""}


class YouTubeClient:
    def __init__(self, api_key: str, cache: JsonCache):
        self.service = build("youtube", "v3", developerKey=api_key, cache_discovery=False)
        self.cache = cache
        self.units_used = 0
        self.search_calls = 0  # successful uncached search().list calls this run
        # Endpoints whose daily quota is used up. Google enforces a separate
        # "Search Queries per day" limit, so videos().list can outlive search().list.
        self.exhausted: set[str] = set()

    @property
    def quota_exhausted(self) -> bool:
        return bool(self.exhausted)

    def _execute(self, request, cost: int, endpoint: str) -> dict:
        if endpoint in self.exhausted:
            raise QuotaExceeded()
        time.sleep(YOUTUBE_SLEEP)
        try:
            response = request.execute(num_retries=2)
        except HttpError as exc:
            reasons = _youtube_error_reasons(exc)
            if reasons & QUOTA_REASONS:
                self.exhausted |= {"search", "videos"}
                raise QuotaExceeded() from exc
            if "quota exceeded" in exc.reason.lower():  # 429 per-endpoint daily limit
                self.exhausted.add(endpoint)
                raise QuotaExceeded() from exc
            if reasons & FATAL_YT_REASONS:
                raise FatalAPIError(
                    f"YouTube API rejected the key ({', '.join(sorted(reasons))}): {exc.reason}. "
                    "Check YOUTUBE_API_KEY in .env and that YouTube Data API v3 is enabled."
                ) from exc
            raise
        self.units_used += cost
        return response

    def check_access(self) -> None:
        """Fail fast on a bad key before spending minutes on Genius."""
        try:
            self._execute(self.service.videos().list(part="id", id="jNQXAC9IVRw"), cost=1, endpoint="videos")
        except QuotaExceeded:
            log.warning("YouTube quota is already exhausted for today - only cached lookups will be used.")

    def search_video_ids(self, query: str, max_results: int, allow_live: bool = True) -> list[str]:
        key = f"yt:search:{max_results}:{query.casefold()}"
        cached = self.cache.get(key)
        if cached is not _MISSING:
            return cached
        if not allow_live:
            raise SearchDeferred()

        response = self._execute(
            self.service.search().list(part="snippet", q=query, type="video", maxResults=max_results),
            cost=100,
            endpoint="search",
        )
        self.search_calls += 1
        ids = [item["id"]["videoId"] for item in response.get("items", []) if item.get("id", {}).get("videoId")]
        self.cache.set(key, ids)
        return ids

    def videos(self, video_ids: list[str]) -> dict[str, dict]:
        """{video_id: {'title', 'channel', 'description', 'views'}} in input order."""
        found: dict[str, dict] = {}
        missing: list[str] = []
        for vid in dict.fromkeys(video_ids):
            cached = self.cache.get(f"yt:video:{vid}")
            if cached is _MISSING:
                missing.append(vid)
            elif cached:
                found[vid] = cached

        for start in range(0, len(missing), 50):
            batch = missing[start : start + 50]
            response = self._execute(
                self.service.videos().list(part="snippet,statistics", id=",".join(batch)),
                cost=1,
                endpoint="videos",
            )
            returned = {}
            for item in response.get("items", []):
                snippet, stats = item.get("snippet", {}), item.get("statistics", {})
                returned[item["id"]] = {
                    "title": snippet.get("title", ""),
                    "channel": snippet.get("channelTitle", ""),
                    "description": snippet.get("description", ""),
                    "views": int(stats.get("viewCount") or 0),
                }
            for vid in batch:
                self.cache.set(f"yt:video:{vid}", returned.get(vid))  # None = private/deleted
            found.update(returned)

        return {vid: found[vid] for vid in dict.fromkeys(video_ids) if vid in found}


def _pick_matching_video(song: Song, candidates: list[tuple[str, dict]]) -> tuple[str, dict] | None:
    """Choose the official upload among search results (in YouTube relevance order)."""
    want = _norm(_clean_title(song.title))
    artists = [_norm(a) for a in ARTIST_SPLIT_RE.split(song.artist) if _norm(a)]
    song_is_remix = bool(NON_ORIGINAL_VIDEO_RE.search(song.title))

    def title_ok(info: dict) -> bool:
        return bool(want) and want in _norm(html.unescape(info["title"]))

    def artist_ok(info: dict) -> bool:
        haystack = _norm(html.unescape(info["title"])) + " " + _norm(info["channel"])
        return any(a in haystack for a in artists)

    originals = [
        (vid, info)
        for vid, info in candidates
        if song_is_remix or not NON_ORIGINAL_VIDEO_RE.search(info["title"])
    ]
    strong = [c for c in originals if title_ok(c[1]) and artist_ok(c[1])]
    if strong:
        # Official video vs. official audio vs. label re-upload: keep the most viewed.
        return max(strong, key=lambda c: c[1]["views"])
    # Titles are often transliterated differently; accept the top result if it
    # at least matches the title or the artist.
    return next((c for c in originals if title_ok(c[1]) or artist_ok(c[1])), None)


def find_song_video(yt: YouTubeClient, song: Song, allow_search: bool = True) -> tuple[str, dict] | None:
    """Best YouTube upload for a song: Genius' own link first, then search."""
    if USE_GENIUS_YOUTUBE_LINKS and song.youtube_ids:
        details = yt.videos(song.youtube_ids)
        if details:
            return max(details.items(), key=lambda kv: kv[1]["views"])

    query = f"{song.artist} {_clean_title(song.title)} official"
    ids = yt.search_video_ids(query, SONG_SEARCH_RESULTS, allow_live=allow_search)
    details = yt.videos(ids)
    return _pick_matching_video(song, list(details.items()))


def find_producer_emails(yt: YouTubeClient, name: str) -> list[str]:
    emails: list[str] = []
    for template in EMAIL_QUERIES:
        ids = yt.search_video_ids(template.format(name=name), EMAIL_VIDEOS_TO_SCAN)
        for info in yt.videos(ids).values():
            for email in extract_emails(info["description"]):
                if email in emails:
                    continue
                if not STRICT_EMAIL_MATCH or _email_belongs_to(email, name, info["channel"]):
                    emails.append(email)
        if emails:
            break
    return emails


# --------------------------------------------------------------------------- #
# Instagram (via Apify)
# --------------------------------------------------------------------------- #


class ApifyClient:
    BASE_URL = "https://api.apify.com/v2"
    FINAL_STATES = {"SUCCEEDED", "FAILED", "ABORTED", "TIMED-OUT"}

    def __init__(self, token: str):
        self.session = requests.Session()
        # Token goes in a header, so it never appears in URLs, errors or logs.
        self.session.headers["Authorization"] = f"Bearer {token}"
        self.spent_usd = 0.0  # estimated at free-plan prices

    def _call(self, method: str, path: str, **kwargs):
        response = self.session.request(method, self.BASE_URL + path, timeout=60, **kwargs)
        if response.status_code == 401:
            raise FatalAPIError(
                "Apify rejected APIFY_TOKEN - copy it again from console.apify.com > Settings > API & Integrations."
            )
        if not response.ok:
            try:
                message = response.json()["error"]["message"]
            except Exception:
                message = response.text[:200]
            raise RuntimeError(f"Apify HTTP {response.status_code} on {path}: {message}")
        return response.json()

    def free_credit_left(self) -> float | None:
        """USD left of this month's included usage (None if Apify doesn't report it)."""
        try:
            data = self._call("GET", "/users/me/limits")["data"]
            return float(data["limits"]["maxMonthlyUsageUsd"]) - float(data["current"]["monthlyUsageUsd"])
        except FatalAPIError:
            raise
        except Exception as exc:
            log.warning("Could not read Apify usage limits (%s)", exc)
            return None

    def run_actor(self, actor: str, actor_input: dict, max_usd: float) -> tuple[list[dict], bool]:
        """Run an actor to completion. Returns (dataset items, finished cleanly).
        maxTotalChargeUsd makes Apify itself stop the run at the spending cap."""
        run = self._call(
            "POST", f"/acts/{actor}/runs", params={"maxTotalChargeUsd": f"{max_usd:.4f}"}, json=actor_input
        )["data"]
        deadline = time.monotonic() + APIFY_RUN_TIMEOUT_SECS
        try:
            while run["status"] not in self.FINAL_STATES:
                if time.monotonic() > deadline:
                    log.warning("Apify run is taking too long - aborting it and keeping what it found")
                    self._call("POST", f"/actor-runs/{run['id']}/abort")
                    break
                time.sleep(APIFY_POLL_SECS)
                run = self._call("GET", f"/actor-runs/{run['id']}")["data"]
        except BaseException:
            # Ctrl+C / crash: don't leave a paid run going in the background.
            with contextlib.suppress(Exception):
                self._call("POST", f"/actor-runs/{run['id']}/abort")
            raise

        items = self._call("GET", f"/datasets/{run['defaultDatasetId']}/items", params={"clean": "true"})
        ok = run["status"] == "SUCCEEDED"
        if not ok:
            log.warning(
                "Apify %s run ended %s (%s) - keeping its %d results",
                actor,
                run["status"],
                run.get("statusMessage") or "no message",
                len(items),
            )
        return items, ok


def _ig_profile_key(handle: str) -> str:
    return f"ig:profile:{handle.casefold()}"


def _ig_search_key(term: str) -> str:
    return f"ig:search:{IG_SEARCH_RESULTS}:{term.casefold()}"


def _slim_profile(item: dict) -> dict | None:
    """Keep the fields we use (Apify items also carry posts and are huge)."""
    if not item.get("username") or item.get("error"):
        return None
    links = [link.get("url") for link in item.get("externalUrls") or [] if link.get("url")]
    if item.get("externalUrl"):
        links.insert(0, item["externalUrl"])
    return {
        "username": item["username"],
        "fullName": item.get("fullName") or "",
        "followersCount": item.get("followersCount"),
        "biography": item.get("biography") or "",
        "businessCategoryName": item.get("businessCategoryName") or "",
        "private": bool(item.get("private")),
        "links": list(dict.fromkeys(links)),
    }


def _run_or_warn(apify: ApifyClient, actor: str, actor_input: dict, max_usd: float) -> tuple[list[dict], bool]:
    """A failed Apify call shouldn't lose the rest of the run's results."""
    try:
        return apify.run_actor(actor, actor_input, max_usd)
    except FatalAPIError:
        raise
    except Exception as exc:
        log.warning("Apify %s failed (%s) - continuing without it; re-run to retry", actor, exc)
        return [], False


def _within_budget(producers: list[Producer], unit_cost: float, budget: float, what: str) -> list[Producer]:
    """Biggest producers first, as many as the budget allows - and say what was left out."""
    affordable = producers[: max(0, int(budget // unit_cost))]
    if len(affordable) < len(producers):
        log.warning(
            "Apify budget ($%.2f) covers %d of %d %s - the rest are picked up on the next run",
            budget,
            len(affordable),
            len(producers),
            what,
        )
    return affordable


def enrich_instagram(cache: JsonCache, apify: ApifyClient | None, producers: dict[str, Producer]) -> None:
    """Stage 5: followers + bio contacts. Known handles (from Genius) are looked up
    directly; producers without one are found with an Instagram name search.
    With apify=None only cached lookups are used."""
    ranked = sorted(producers.values(), key=lambda p: p.total_views, reverse=True)

    budget = APIFY_MAX_USD_PER_RUN
    if apify is not None:
        left = apify.free_credit_left()
        if left is not None:
            log.info("Apify free credit left this month: $%.2f (this run may use up to $%.2f)", left, budget)
            budget = min(budget, left)

    # 1. Profiles for handles we already know.
    todo = [p for p in ranked if p.instagram and cache.get(_ig_profile_key(p.instagram)) is _MISSING]
    if apify is not None and todo:
        todo = _within_budget(todo, APIFY_PRICE_PER_PROFILE, budget, "known-handle lookups")
        if todo:
            cost = len(todo) * APIFY_PRICE_PER_PROFILE
            log.info("Looking up %d Instagram profiles (~$%.2f)", len(todo), cost)
            items, ok = _run_or_warn(
                apify,
                APIFY_PROFILE_ACTOR, {"usernames": [p.instagram for p in todo]}, max_usd=cost * 1.2 + 0.01
            )
            apify.spent_usd += len(items) * APIFY_PRICE_PER_PROFILE
            budget -= len(items) * APIFY_PRICE_PER_PROFILE
            found = {s["username"].casefold(): s for s in map(_slim_profile, items) if s}
            for p in todo:
                profile = found.get(p.instagram.casefold())
                if profile or ok:  # None = handle no longer exists; only trust that from a complete run
                    cache.set(_ig_profile_key(p.instagram), profile)

    for p in ranked:
        if p.instagram and cache.get(_ig_profile_key(p.instagram)) is None:
            log.info("  @%s (%s) no longer exists on Instagram - searching by name instead", p.instagram, p.name)
            p.instagram = ""

    # 2. Name search for producers without a (working) handle.
    unresolved = [p for p in ranked if not p.instagram]
    todo, seen_terms = [], set()
    for p in unresolved:
        term = instagram_search_term(p.name)
        if cache.get(_ig_search_key(term)) is _MISSING and term.casefold() not in seen_terms:
            seen_terms.add(term.casefold())
            todo.append(p)
    if apify is not None and todo:
        todo = _within_budget(todo, APIFY_PRICE_PER_SEARCH_RESULT * IG_SEARCH_RESULTS, budget, "name searches")
        if todo:
            terms = [instagram_search_term(p.name) for p in todo]
            cost = len(terms) * IG_SEARCH_RESULTS * APIFY_PRICE_PER_SEARCH_RESULT
            log.info("Searching Instagram for %d producers without a known handle (~$%.2f)", len(terms), cost)
            items, ok = _run_or_warn(
                apify,
                APIFY_SEARCH_ACTOR,
                {"search": ", ".join(terms), "searchType": "user", "searchLimit": IG_SEARCH_RESULTS},
                max_usd=cost * 1.2 + 0.01,
            )
            apify.spent_usd += len(items) * APIFY_PRICE_PER_SEARCH_RESULT
            by_term: dict[str, list[dict]] = {}
            for item in items:
                profile = _slim_profile(item)
                if profile:
                    by_term.setdefault((item.get("searchTerm") or "").strip().casefold(), []).append(profile)
            for term in terms:
                results = by_term.get(term.casefold(), [])
                if results or ok:
                    cache.set(_ig_search_key(term), results)

    # 3. Apply whatever is now known (fresh or cached).
    searched = 0
    for p in ranked:
        profile = cache.get(_ig_profile_key(p.instagram)) if p.instagram else None
        if not p.instagram:
            results = cache.get(_ig_search_key(instagram_search_term(p.name)))
            if results is not _MISSING:
                profile = pick_instagram_account(p.name, results)
                if profile:
                    p.instagram = profile["username"]
                    searched += 1
        if profile and profile is not _MISSING:
            p.ig_followers = profile.get("followersCount")
            p.ig_contact = extract_bio_contacts(profile)

    with_followers = sum(p.ig_followers is not None for p in ranked)
    log.info(
        "Instagram: %d/%d producers with follower counts (%d handles found by search), %d with bio contacts%s",
        with_followers,
        len(ranked),
        searched,
        sum(bool(p.ig_contact) for p in ranked),
        f"; ~${apify.spent_usd:.2f} of Apify credit used" if apify is not None else "",
    )


# --------------------------------------------------------------------------- #
# Pipeline stages
# --------------------------------------------------------------------------- #


def discover_songs(genius: GeniusClient, seeds: list[str], per_artist: int, songs: dict[int, Song]) -> None:
    """Stage 1: fill `songs` in place (so partial progress survives a crash)."""
    for n, seed in enumerate(seeds, 1):
        prefix = f"[{n}/{len(seeds)}] {seed}"
        try:
            artist = genius.find_artist(seed)
            if not artist:
                log.warning("%s: not found on Genius, skipping", prefix)
                continue
            song_ids = genius.top_song_ids(artist["id"], per_artist)
        except FatalAPIError:
            raise
        except Exception as exc:
            log.warning("%s: Genius lookup failed (%s), skipping", prefix, _describe_error(exc))
            continue

        new = 0
        for song_id in song_ids:
            if song_id in songs:
                continue
            try:
                songs[song_id] = genius.song(song_id)
                new += 1
            except FatalAPIError:
                raise
            except Exception as exc:
                log.warning("  could not fetch Genius song %s: %s", song_id, _describe_error(exc))
        log.info("%s -> Genius artist '%s': %d songs (%d new)", prefix, artist["name"], len(song_ids), new)


def fetch_song_views(yt: YouTubeClient, songs: list[Song], max_searches: int) -> None:
    """Stage 2: attach YouTube view counts. Most-viewed Genius pages go first so a
    quota cut-off loses the least important songs. Cached lookups keep working
    after the quota runs out or the per-run search budget is spent."""
    for song in songs:
        if not song.producers:
            song.yt_status = "no producer credits"
    pending = sorted((s for s in songs if s.producers), key=lambda s: s.pageviews or 0, reverse=True)
    log.info("%d songs have producer credits (%d without are skipped)", len(pending), len(songs) - len(pending))

    quota_hits = deferred = 0
    searches_at_start = yt.search_calls
    for n, song in enumerate(pending, 1):
        try:
            match = find_song_video(yt, song, allow_search=yt.search_calls - searches_at_start < max_searches)
        except SearchDeferred:
            song.yt_status = "deferred (search budget)"
            deferred += 1
            continue
        except QuotaExceeded:
            song.yt_status = "quota exhausted"
            if quota_hits == 0:
                log.warning("YouTube quota exhausted - continuing with cached lookups only")
            quota_hits += 1
            continue
        except FatalAPIError:
            raise
        except Exception as exc:
            song.yt_status = f"error: {_describe_error(exc)}"
            log.warning("[%d/%d] %s: YouTube lookup failed (%s)", n, len(pending), song.label, _describe_error(exc))
            continue

        if match is None:
            song.yt_status = "no matching video"
            log.info("[%d/%d] %s: no matching video", n, len(pending), song.label)
            continue
        video_id, info = match
        song.yt_video_id, song.yt_video_title, song.yt_views = video_id, info["title"], info["views"]
        song.yt_status = "ok"
        log.info("[%d/%d] %s: %s views", n, len(pending), song.label, f"{song.yt_views:,}")

    if quota_hits:
        log.warning("%d songs could not be checked (quota). Re-run after the daily reset.", quota_hits)
    if deferred:
        log.warning(
            "%d songs deferred (song-search budget of %d used up, keeping quota for emails). "
            "Re-run to continue - finished lookups are cached.",
            deferred,
            max_searches,
        )


def aggregate_producers(songs, min_views: int) -> dict[str, Producer]:
    """Stage 3: group qualifying songs by producer name."""
    producers: dict[str, Producer] = {}
    for song in songs:
        if song.yt_views < min_views:
            continue
        for credit in song.producers:
            key = _norm(credit["name"]) or credit["name"].casefold()
            producer = producers.setdefault(key, Producer(name=credit["name"], genius_url=credit["url"]))
            if credit["id"] not in producer.genius_ids:
                producer.genius_ids.append(credit["id"])
            if all(s.id != song.id for s in producer.songs):
                producer.songs.append(song)
    return producers


def select_tiers(producers: dict[str, Producer], tiers) -> dict[str, Producer]:
    return {key: p for key, p in producers.items() if tier_for(p.total_views) in tiers}


def enrich_producers(
    genius: GeniusClient, yt: YouTubeClient, producers: dict[str, Producer], skip_email: bool
) -> None:
    """Stage 4: Instagram from Genius, emails from YouTube. Biggest producers first."""
    ranked = sorted(producers.values(), key=lambda p: p.total_views, reverse=True)
    quota_warned = False
    for n, producer in enumerate(ranked, 1):
        for genius_id in producer.genius_ids:
            try:
                handle = genius.instagram_handle(genius_id)
            except FatalAPIError:
                raise
            except Exception as exc:
                log.warning("  Genius profile lookup failed for %s: %s", producer.name, _describe_error(exc))
                continue
            if handle:
                producer.instagram = handle
                break

        if not skip_email:
            try:
                producer.emails = find_producer_emails(yt, producer.name)
            except QuotaExceeded:
                if not quota_warned:
                    log.warning("YouTube quota exhausted - remaining producers get email fallback links")
                    quota_warned = True
            except FatalAPIError:
                raise
            except Exception as exc:
                log.warning("  email search failed for %s: %s", producer.name, _describe_error(exc))

        log.info(
            "[%d/%d] %s: IG=%s email=%s",
            n,
            len(ranked),
            producer.name,
            producer.instagram or "-",
            ", ".join(producer.emails) or "-",
        )


# --------------------------------------------------------------------------- #
# Output
# --------------------------------------------------------------------------- #


def build_producer_table(producers: dict[str, Producer]) -> pd.DataFrame:
    rows = []
    for p in producers.values():
        songs = sorted(p.songs, key=lambda s: s.yt_views, reverse=True)
        # YouTube-found emails first; else any email from the Instagram bio.
        emails = p.emails or [c for c in p.ig_contact if EMAIL_RE.fullmatch(c)]
        rows.append(
            {
                "Producer": p.name,
                "Tier": tier_for(p.total_views),
                "Hit Count": len(songs),
                "Notable Songs": "; ".join(s.label for s in songs),
                "Total YT Views": p.total_views,
                "Instagram": f"https://www.instagram.com/{p.instagram}/" if p.instagram else instagram_fallback_url(p.name),
                "IG Followers": p.ig_followers,
                "IG Contact": "; ".join(p.ig_contact),
                "Email": "; ".join(emails) if emails else email_fallback_url(p.name),
                "Genius URL": p.genius_url,
            }
        )
    df = pd.DataFrame(rows, columns=OUTPUT_COLUMNS)
    df["IG Followers"] = df["IG Followers"].astype("Int64")  # whole numbers, blank when unknown
    return df.sort_values("Total YT Views", ascending=False, kind="stable").reset_index(drop=True)


def build_song_table(songs, min_views: int) -> pd.DataFrame:
    rows = [
        {
            "Song": s.title,
            "Artist": s.artist,
            "Producers": "; ".join(p["name"] for p in s.producers),
            "Genius Pageviews": s.pageviews,
            "YT Views": s.yt_views,
            "Qualifies": s.yt_views >= min_views and bool(s.producers),
            "YT Status": s.yt_status,
            "YouTube URL": f"https://www.youtube.com/watch?v={s.yt_video_id}" if s.yt_video_id else "",
            "YouTube Title": s.yt_video_title,
            "Genius URL": s.url,
        }
        for s in songs
    ]
    df = pd.DataFrame(rows)
    if df.empty:
        return df
    df["Genius Pageviews"] = df["Genius Pageviews"].astype("Int64")
    return df.sort_values("YT Views", ascending=False, kind="stable").reset_index(drop=True)


def write_csv(df: pd.DataFrame, path: Path) -> Path:
    # utf-8-sig so Excel shows Hindi / stylised names (MC STΔN) correctly.
    try:
        df.to_csv(path, index=False, encoding="utf-8-sig")
        return path
    except PermissionError:
        alt = path.with_name(f"{path.stem}_{time.strftime('%Y%m%d_%H%M%S')}{path.suffix}")
        log.warning("%s is locked (open in Excel?) - writing %s instead", path, alt)
        df.to_csv(alt, index=False, encoding="utf-8-sig")
        return alt


def save_results(producers: dict[str, Producer], songs: dict[int, Song], output: Path, min_views: int) -> None:
    if songs:
        audit_path = output.with_name(f"{output.stem}_songs{output.suffix or '.csv'}")
        log.info("Per-song audit written to %s", write_csv(build_song_table(songs.values(), min_views), audit_path))

    if not producers:
        log.warning("No producers qualified (%d songs collected) - %s not written.", len(songs), output)
        return

    df = build_producer_table(producers)
    path = write_csv(df, output)
    tiers = df["Tier"].value_counts()
    log.info(
        "Saved %d producers to %s  (High-End: %d, Mid-Tier: %d, Lower-Mid: %d)",
        len(df),
        path,
        tiers.get("High-End", 0),
        tiers.get("Mid-Tier", 0),
        tiers.get("Lower-Mid", 0),
    )


# --------------------------------------------------------------------------- #
# Entry point
# --------------------------------------------------------------------------- #


def load_api_keys() -> tuple[str, str]:
    load_dotenv(SCRIPT_DIR / ".env")
    load_dotenv()  # also honour a .env in the current directory
    keys = {name: os.getenv(name, "").strip() for name in ("GENIUS_ACCESS_TOKEN", "YOUTUBE_API_KEY")}
    missing = [name for name, value in keys.items() if not value or value.startswith(PLACEHOLDER_PREFIX)]
    if missing:
        log.error("Missing %s - copy .env.example to .env and paste your keys in.", " and ".join(missing))
        sys.exit(1)
    return keys["GENIUS_ACCESS_TOKEN"], keys["YOUTUBE_API_KEY"]


def load_optional_key(name: str) -> str:
    value = os.getenv(name, "").strip()
    return "" if value.startswith(PLACEHOLDER_PREFIX) else value


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Find and rank Indian hip-hop producers.")
    parser.add_argument(
        "--seeds",
        help="Comma-separated seed artists, overriding SEED_ARTISTS. "
        "Use single quotes so the shell leaves $ alone: --seeds 'Divine, KR$NA'",
    )
    parser.add_argument("--songs-per-artist", type=int, default=SONGS_PER_ARTIST)
    parser.add_argument("--min-views", type=int, default=MIN_VIEWS)
    parser.add_argument(
        "--include-high-end",
        action="store_true",
        help=f"Also output High-End producers (default: {' + '.join(OUTPUT_TIERS)} only)",
    )
    parser.add_argument(
        "--song-searches",
        type=int,
        default=MAX_SONG_SEARCHES_PER_RUN,
        help="Max uncached YouTube song searches this run (100 quota units each); the rest wait for the next run",
    )
    parser.add_argument("--output", default=OUTPUT_CSV, help=f"Output CSV (default {OUTPUT_CSV})")
    parser.add_argument(
        "--skip-email",
        action="store_true",
        help="Skip the YouTube email search (saves 100-200 quota units per producer)",
    )
    parser.add_argument(
        "--skip-instagram",
        action="store_true",
        help="Don't spend Apify credit on Instagram lookups (cached ones are still used)",
    )
    parser.add_argument("--refresh", action="store_true", help="Ignore cached API responses")
    parser.add_argument("-v", "--verbose", action="store_true", help="Debug logging")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.INFO)
    for handler in logging.getLogger().handlers:
        handler.setFormatter(RedactingFormatter("%(asctime)s %(levelname)-7s %(message)s", "%H:%M:%S"))
    logging.getLogger("googleapiclient").setLevel(logging.ERROR)  # silence per-retry noise
    logging.getLogger("lyricsgenius").setLevel(logging.WARNING)

    genius_token, youtube_key = load_api_keys()
    apify_token = load_optional_key("APIFY_TOKEN")
    seeds = [s.strip() for s in args.seeds.split(",") if s.strip()] if args.seeds else SEED_ARTISTS
    output = Path(args.output)
    tiers = ("High-End", *OUTPUT_TIERS) if args.include_high_end else OUTPUT_TIERS
    cache = JsonCache(CACHE_FILE, CACHE_TTL_DAYS, read_enabled=not args.refresh)

    songs: dict[int, Song] = {}
    producers: dict[str, Producer] = {}
    yt: YouTubeClient | None = None
    exit_code = 0
    try:
        genius = GeniusClient(genius_token, cache)
        yt = YouTubeClient(youtube_key, cache)
        yt.check_access()

        log.info("Step 1/5: Genius discovery for %d seed artists", len(seeds))
        discover_songs(genius, seeds, args.songs_per_artist, songs)

        log.info("Step 2/5: YouTube view counts")
        fetch_song_views(yt, list(songs.values()), args.song_searches)

        everyone = aggregate_producers(songs.values(), args.min_views)
        producers = select_tiers(everyone, tiers)
        log.info(
            "Step 3/5: %d producers have songs with %s+ views; keeping %d in %s (%d others hidden)",
            len(everyone),
            f"{args.min_views:,}",
            len(producers),
            " / ".join(tiers),
            len(everyone) - len(producers),
        )

        log.info("Step 4/5: Genius Instagram handles & YouTube emails")
        enrich_producers(genius, yt, producers, skip_email=args.skip_email)

        if apify_token and not args.skip_instagram:
            log.info("Step 5/5: Instagram followers & bio contacts (Apify)")
            enrich_instagram(cache, ApifyClient(apify_token), producers)
        else:
            reason = "--skip-instagram" if args.skip_instagram else "no APIFY_TOKEN in .env"
            log.info("Step 5/5: Instagram lookups skipped (%s) - using cached data only", reason)
            enrich_instagram(cache, None, producers)
    except KeyboardInterrupt:
        log.warning("Interrupted - saving partial results")
        exit_code = 130
    except FatalAPIError as exc:
        log.error("%s", exc)
        exit_code = 1
    except Exception:
        log.exception("Unexpected error - saving partial results")
        exit_code = 1
    finally:
        cache.save()

    if not producers:
        producers = select_tiers(aggregate_producers(songs.values(), args.min_views), tiers)
    save_results(producers, songs, output, args.min_views)

    if yt is not None:
        status = (
            f"{' + '.join(sorted(yt.exhausted))} quota EXHAUSTED - re-run after the daily reset (midnight Pacific)"
            if yt.quota_exhausted
            else "ok"
        )
        log.info("YouTube quota used this run: ~%s units (status: %s)", f"{yt.units_used:,}", status)
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
