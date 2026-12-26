"""Massif - training log, load tracking, race predictions, plans and nutrition for any endurance sport.

Run:        python endurance.py
Self-test:  python endurance.py --selftest
Build EXE:  build.ps1 (Windows) or build.sh (Linux)
Data lives in %APPDATA%/EnduranceCoach/data.db on Windows and ~/.local/share/EnduranceCoach/data.db on Linux,
backed up to backups/ on every launch.
"""

import base64
import csv
import datetime as dt
import functools
import glob
import hashlib
import json
import math
import os
import re
import secrets
import shutil
import sqlite3
import struct
import subprocess
import sys
import threading
import time
import urllib.parse
import uuid
import xml.etree.ElementTree as ET
import zlib

# ============================================================================
# FIXED - plumbing, formats and wire protocols. Changing these breaks things; rarely touched.
# ============================================================================

APP = "Massif"  # what people see
# What devices recognise each other by, and what files are marked with. The app's first name, and it stays: a phone and a
# PC on different versions have to go on finding each other. The same goes for DATA_DIR, SERVICE_TYPE and ASSET_NAME.
APP_ID = "Endurance Coach"

def _data_root():
    if os.environ.get("APPDATA"):
        return os.environ["APPDATA"]
    if sys.platform.startswith("linux"):
        return os.environ.get("XDG_DATA_HOME") or os.path.join(os.path.expanduser("~"), ".local", "share")
    return os.path.expanduser("~")


DATA_DIR = os.path.join(_data_root(), "EnduranceCoach")

DB_PATH = os.path.join(DATA_DIR, "data.db")

ONE = dt.timedelta(days=1)

KM_MI, KG_LB, M_FT, L_OZ, YD = 1.609344, 2.20462, 3.28084, 33.814, 0.9144

MODELLED = {"Swim", "Bike", "Run"}  # legs we can predict from thresholds; others use the race's goal time

DOW = ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]

WMO = [
    (0, "Clear"),
    (1, "Mainly clear"),
    (2, "Partly cloudy"),
    (3, "Overcast"),
    (48, "Fog"),
    (55, "Drizzle"),
    (57, "Freezing drizzle"),
    (65, "Rain"),
    (67, "Freezing rain"),
    (77, "Snow"),
    (82, "Rain showers"),
    (86, "Snow showers"),
    (99, "Thunderstorms"),
]

WET = lambda code: 51 <= code <= 67 or 80 <= code <= 82 or code >= 95

ICY = lambda code: code in (56, 57, 66, 67) or 71 <= code <= 77 or code in (85, 86)

OUTDOOR = {"Run", "Bike", "Brick", "Walk", "Hike", "Ski", "Paddle", "Row", "Other"}

ISSUE_KINDS = ["Injury", "Illness", "Fatigue", "Other"]

SEVERITY = {1: "Niggle", 2: "Mild", 3: "Moderate", 4: "Severe", 5: "Can't train"}

DEFAULT_RAMP_DAYS = 14  # fallback for issues resolved before a ramp length was stored

RAMP_BASE_DAYS = {1: 5, 2: 7, 3: 10, 4: 14, 5: 21}  # floor on the graded return, by severity

LOWER = ["Run", "Hike", "Walk"]

ORDER = ["rest", "easy", "moderate", "normal", "push"]

STRAVA_TYPES = {
    "run": "Run",
    "trailrun": "Run",
    "virtualrun": "Run",
    "ride": "Bike",
    "virtualride": "Bike",
    "ebikeride": "Bike",
    "mountainbikeride": "Bike",
    "gravelride": "Bike",
    "emountainbikeride": "Bike",
    "velomobile": "Bike",
    "handcycle": "Bike",
    "swim": "Swim",
    "rowing": "Row",
    "virtualrow": "Row",
    "nordicski": "Ski",
    "backcountryski": "Ski",
    "rollerski": "Ski",
    "alpineski": "Ski",
    "hike": "Hike",
    "walk": "Walk",
    "snowshoe": "Hike",
    "kayaking": "Paddle",
    "canoeing": "Paddle",
    "standuppaddling": "Paddle",
    "weighttraining": "Strength",
    "crossfit": "Strength",
    "yoga": "Mobility",
    "pilates": "Mobility",
}

STRAVA_DATE_FORMATS = (
    "%b %d, %Y, %I:%M:%S %p",
    "%d %b %Y, %H:%M:%S",
    "%Y-%m-%d %H:%M:%S",
    "%Y-%m-%dT%H:%M:%SZ",
    "%m/%d/%Y %H:%M",
    "%d/%m/%Y %H:%M",
)

SPORT_FAMILY = {"Brick": "Bike"}

# Apple Health workout types -> app sports. `transition` (triathlon T1/T2) is skipped; unknown types become Other.
# overnight readings the watch takes while you sleep -> wellness column; early signs of illness or poor recovery
NIGHT_KINDS = dict(respiratoryRate="resp", oxygenSaturation="spo2", appleSleepingWristTemperature="wrist_c")
HEALTH_COLS = ("rhr", "hrv", "sleep_h", "weight_kg", "vo2max", *NIGHT_KINDS.values())  # an Apple Health import fills
HEALTH_SPORTS = {
    **dict.fromkeys(["running", "runningTreadmill", "trackAndField", "wheelchairRunPace"], "Run"),
    **dict.fromkeys(["cycling", "bikingStationary", "handCycling"], "Bike"),
    **dict.fromkeys(["swimming", "swimmingPool", "swimmingOpenWater"], "Swim"),
    **dict.fromkeys(["rowing", "rowingMachine"], "Row"),
    **dict.fromkeys(["crossCountrySkiing", "skiing", "downhillSkiing", "snowSports"], "Ski"),
    **dict.fromkeys(["hiking", "snowshoeing"], "Hike"),
    **dict.fromkeys(["walking", "wheelchairWalkPace"], "Walk"),
    **dict.fromkeys(["paddleSports", "paddling"], "Paddle"),
    **dict.fromkeys(
        [
            "strengthTraining",
            "traditionalStrengthTraining",
            "functionalStrengthTraining",
            "weightlifting",
            "coreTraining",
        ],
        "Strength",
    ),
    **dict.fromkeys(
        ["yoga", "pilates", "flexibility", "stretching", "mindAndBody", "cooldown", "preparationAndRecovery"],
        "Mobility",
    ),
    "transition": None,
}

SCHEMA = """
CREATE TABLE IF NOT EXISTS workouts(id INTEGER PRIMARY KEY, date TEXT, sport TEXT, dur_s REAL, dist_km REAL,
    rpe REAL, avg_hr REAL, avg_w REAL, tss REAL, kcal REAL, notes TEXT);
CREATE TABLE IF NOT EXISTS wellness(date TEXT PRIMARY KEY, weight_kg REAL, sleep_h REAL, rhr REAL, hrv REAL,
    soreness INTEGER, stress INTEGER, notes TEXT);
CREATE TABLE IF NOT EXISTS kv(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS races(id INTEGER PRIMARY KEY, name TEXT, date TEXT, preset TEXT, legs TEXT,
    priority TEXT, temp_c REAL, t1 REAL, t2 REAL, goal_s REAL, result_s REAL, notes TEXT);
CREATE TABLE IF NOT EXISTS issues(id INTEGER PRIMARY KEY, kind TEXT, name TEXT, area TEXT, side TEXT, severity INTEGER,
    sports TEXT, start TEXT, "end" TEXT, notes TEXT, ramp_days INTEGER);
CREATE TABLE IF NOT EXISTS habits(id INTEGER PRIMARY KEY, uid TEXT, name TEXT, days TEXT, sort INTEGER, archived INTEGER DEFAULT 0);
CREATE TABLE IF NOT EXISTS habit_log(hkey TEXT PRIMARY KEY, habit TEXT, date TEXT, done INTEGER);
CREATE TABLE IF NOT EXISTS reminders(id INTEGER PRIMARY KEY, uid TEXT, title TEXT, time TEXT, days TEXT, active INTEGER DEFAULT 1);
CREATE TABLE IF NOT EXISTS quotes(id INTEGER PRIMARY KEY, uid TEXT, text TEXT, author TEXT);
CREATE TABLE IF NOT EXISTS scheduled(id INTEGER PRIMARY KEY, uid TEXT, date TEXT, time TEXT, sport TEXT, kind TEXT,
    dur_s REAL, dist_km REAL, notes TEXT);
CREATE TABLE IF NOT EXISTS gear(id INTEGER PRIMARY KEY, name TEXT, kind TEXT, sports TEXT, purchased TEXT,
    retire_km REAL, active INTEGER DEFAULT 1, is_default INTEGER DEFAULT 0, notes TEXT);
CREATE TABLE IF NOT EXISTS plan_edits(id INTEGER PRIMARY KEY, uid TEXT, src TEXT, date TEXT, sport TEXT, dur_s REAL,
    tss REAL, desc TEXT, pinned INTEGER DEFAULT 0, group_info TEXT);
CREATE TABLE IF NOT EXISTS day_locks(id INTEGER PRIMARY KEY, uid TEXT, date TEXT, kind TEXT, note TEXT);
CREATE TABLE IF NOT EXISTS session_templates(id INTEGER PRIMARY KEY, uid TEXT, name TEXT, cfg TEXT);
CREATE TABLE IF NOT EXISTS plan_weeks(id INTEGER PRIMARY KEY, uid TEXT, start TEXT, mode TEXT, budget_h REAL);
CREATE TABLE IF NOT EXISTS scenarios(id INTEGER PRIMARY KEY, uid TEXT, name TEXT, change TEXT);
CREATE TABLE IF NOT EXISTS goals(id INTEGER PRIMARY KEY, uid TEXT, kind TEXT, sport TEXT, dist_km REAL,
    target REAL, start_val REAL, start_date TEXT, by_date TEXT, note TEXT);
CREATE TABLE IF NOT EXISTS undo_log(seq INTEGER PRIMARY KEY AUTOINCREMENT, label TEXT, ts INTEGER, tbl TEXT,
    rows_json TEXT, profile_json TEXT, created_json TEXT);
CREATE TABLE IF NOT EXISTS issue_log(issue_id INTEGER, date TEXT, severity INTEGER);
"""

UNDO_KEEP = 50
UNDO_NOUN = dict(
    workouts="workout",
    wellness="check-in",
    races="race",
    issues="issue",
    habits="habit",
    reminders="reminder",
    quotes="quote",
    scheduled="scheduled session",
    gear="gear",
    plan_edits="session",
    day_locks="blocked day",
    session_templates="saved session",
    plan_weeks="week setting",
    scenarios="scenario",
    goals="goal",
)

DATA_TABLES = (
    "workouts",
    "wellness",
    "races",
    "issues",
    "habits",
    "habit_log",
    "reminders",
    "quotes",
    "scheduled",
    "gear",
    "plan_edits",
    "day_locks",
    "session_templates",
    "plan_weeks",
    "scenarios",
    "goals",
)

GEAR_WARN_PCT = 90  # retire-at warning kicks in this close to the limit; 100+ is past it

# ---------------------------------------------------------------- sync (desktop hub <-> phones over Wi-Fi)
# Every synced row has a permanent id (uid; wellness uses its date), `updated` (ms, the edit time used for
# last-writer-wins) and `rev` (this database's change counter, used for "what changed since"). Triggers stamp
# them on every local write and record deletes as tombstones, so the app's normal write paths need no changes.
SYNC_TABLES = {
    "workouts": "uid",
    "races": "uid",
    "issues": "uid",
    "wellness": "date",
    "habits": "uid",
    "habit_log": "hkey",
    "reminders": "uid",
    "quotes": "uid",
    "scheduled": "uid",
    "gear": "uid",
    "plan_edits": "uid",
    "day_locks": "uid",
    "session_templates": "uid",
    "plan_weeks": "uid",
    "scenarios": "uid",
    "goals": "uid",
}

LOCAL_KEYS = {
    "theme",
    "map_tiles",
    "sync_host",
    "sync_code",
    "sync_remote_rev",
    "sync_pushed_rev",
    "sync_last",
    "sync_peers",
    "hub_on",
    "ics_token",
    "hub_code",
    "hub_last",
    "health_on",
    "health_last",
    "watchfolder_path",
    "watchfolder_on",
    "watchfolder_last",
    "device_id",
    "device_name",
    "serve_assets",
}

NOW_MS = "CAST((julianday('now') - 2440587.5) * 86400000 AS INTEGER)"

LOCAL = "NOT EXISTS (SELECT 1 FROM kv WHERE k='applying')"

OLD_RACE_TYPES = {
    "Sprint": "Sprint triathlon",
    "Olympic": "Olympic triathlon",
    "70.3": "70.3 / half-distance triathlon",
    "140.6": "Ironman / full-distance triathlon",
}

# the Life page sets these where they act: the night with the sleep card, the rest with the reminders
SLEEP_KEYS = ["wake_weekday", "wake_weekend", "school_days", "sleep_goal", "winddown", "notify_bedtime"]
NOTIFY_KEYS = ["notify_checkin", "checkin_time", "notify_nudge", "nudge_time", "brief_min"]

# ---------------------------------------------------------------- sync: being a client of another device's hub
# The phone drives this from bridge.js with native HTTP. A second computer needs the same thing in Python, so a
# laptop pairs with the desktop exactly the way a phone does: one hub, every other device a client of it.
# ---------------------------------------------------------------- finding a hub by name instead of by address
# Reading an IP address off one screen and typing it into another was always the wrong interface: it is an
# implementation detail, and DHCP invalidates it without telling anyone. A hub now advertises itself over mDNS
# and clients browse for it, so devices are found by name, on any network, and keep working when the router
# moves them. The subnet sweep further down survives only as a last resort for networks that block multicast.
SERVICE_TYPE = "_endurancecoach._tcp.local."

SYNC_PORTS = (8977, 8978, 8979)  # the hub takes the next free port if 8977 is busy

IS_PHONE = sys.platform == "emscripten"  # Pyodide: the iPhone build runs the engine in the browser

# ---------------------------------------------------------------- handing the UI and engine to the phone
# The phone runs this exact engine and this exact UI, but it gets them inside an App Store build, so every
# change to either one costs a build. It does not have to: both are plain text the phone already fetches at
# runtime, so a hub can simply hand over the copies it is running and the phone can use those instead.
#
# That makes editing ui.html on this PC show up on the phone with a pull-to-refresh. It is off by default -
# serving files is not what a sync hub is for - and it only ever serves these two, by exact name.
ASSET_FILES = ("ui.html", "endurance.py")

# ---------------------------------------------------------------- updating itself from GitHub releases
# The desktop app ships as one unsigned exe, so there is no store to update it. It asks GitHub what the latest
# release is, and - only when the athlete clicks - downloads that release's exe and swaps itself for it.
#
# Nothing is downloaded or run without being asked for: a background check only ever reports a version number.
# Windows will not let a running exe be overwritten, but it will let one be renamed, so the swap is: write the
# new build alongside, rename the running one out of the way, move the new one into its place, and clear the
# leftover on the next launch.
# a public mirror: this source repo is private, and the updater cannot read a private repo's releases
UPDATE_REPO = "AntiSocialRaven/ECMirror"

RELEASES_API = f"https://api.github.com/repos/{UPDATE_REPO}/releases/latest"

ASSET_NAME = "EnduranceCoach-linux" if sys.platform.startswith("linux") else "EnduranceCoach.exe"


# ============================================================================
# TUNABLE - reference times, tiers, presets, defaults, wording. Edit freely.
# ============================================================================

VERSION = "1.1.0"  # the release workflow checks the v* tag against this

ALL_SPORTS = ["Swim", "Bike", "Run", "Brick", "Row", "Ski", "Hike", "Walk", "Paddle", "Strength", "Mobility", "Other"]

LEG_SPORTS = ["Swim", "Bike", "Run", "Row", "Ski", "Hike", "Paddle", "Other"]

PRESETS = {  # name -> (group, [(sport, km)])
    "Sprint triathlon": ("Triathlon", [("Swim", 0.75), ("Bike", 20), ("Run", 5)]),
    "Olympic triathlon": ("Triathlon", [("Swim", 1.5), ("Bike", 40), ("Run", 10)]),
    "70.3 / half-distance triathlon": ("Triathlon", [("Swim", 1.9), ("Bike", 90), ("Run", 21.1)]),
    "Ironman / full-distance triathlon": ("Triathlon", [("Swim", 3.8), ("Bike", 180.2), ("Run", 42.2)]),
    "Sprint duathlon": ("Duathlon", [("Run", 5), ("Bike", 20), ("Run", 2.5)]),
    "Standard duathlon": ("Duathlon", [("Run", 10), ("Bike", 40), ("Run", 5)]),
    "Aquabike (half)": ("Aquabike", [("Swim", 1.9), ("Bike", 90)]),
    "5K": ("Run", [("Run", 5)]),
    "10K": ("Run", [("Run", 10)]),
    "Half marathon": ("Run", [("Run", 21.0975)]),
    "Marathon": ("Run", [("Run", 42.195)]),
    "50K ultra": ("Run", [("Run", 50)]),
    "50-mile ultra": ("Run", [("Run", 80.47)]),
    "100K ultra": ("Run", [("Run", 100)]),
    "100-mile ultra": ("Run", [("Run", 160.93)]),
    "Backyard ultra": ("Run", [("Run", 24 * 6.7056)]),  # 24 yards; the distance sets the target
    "40K time trial": ("Bike", [("Bike", 40)]),
    "Gran fondo (120 km)": ("Bike", [("Bike", 120)]),
    "Century (100 mi)": ("Bike", [("Bike", 160.93)]),
    "1500 m swim": ("Swim", [("Swim", 1.5)]),
    "5K open-water swim": ("Swim", [("Swim", 5)]),
    "10K open-water swim": ("Swim", [("Swim", 10)]),
    "Rowing 2K": ("Other", [("Row", 2)]),
    "Rowing half marathon": ("Other", [("Row", 21.0975)]),
    "XC ski marathon": ("Other", [("Ski", 42)]),
    "Custom": ("Custom", [("Run", 10)]),
}

DEFAULTS = dict(
    name="",
    units="imperial",
    sex="M",
    age=30,
    weight_kg=75.0,
    height_cm=178.0,
    sports=["Swim", "Bike", "Run", "Strength"],
    ftp=200.0,
    lthr=165.0,
    max_hr=188.0,
    rest_hr=55.0,
    vo2max=0.0,
    hr_model="lthr",
    run_thr_pace=300.0,
    css=115.0,
    recent_race_km=0.0,
    recent_race_s=0.0,
    cda=0.30,
    crr=0.004,
    bike_kg=10.0,
    plan_start=dt.date.today().isoformat(),
    weekly_hours=7.0,
    peak_hours=12.0,
    days_per_week=6,
    long_day=6,
    recovery_every=4,
    taper_weeks=0,
    availability={},
    build_frac=0.45,
    peak_weeks=3,
    week_shape={},
    recovery_cut=35.0,
    taper_floor=60.0,
    race_week_pct=40.0,
    ramp_style="linear",
    strength_min=30.0,
    plan_weeks=12,
    strength=True,
    auto_adapt=True,
    plan_race="",
    plan_goal="",
    thr_log={},  # threshold: [[value, day it was set or ""], ...], newest last (note_thresholds)
    pr_skip=[],  # "Sport:key@ident" results the athlete keeps out of a PR (pr_ident)
    twice_ok=[],  # "uid|uid" workouts that look like one recorded twice and are not (keep_apart)
    goal="maintain",
    activity="light",
    protein_gkg=0.0,
    gut_carbs=75.0,
    gel_carbs=25.0,
    sweat_rate=1.0,
    sweat_na=900.0,
    caffeine_mg=0.0,
    caffeine_sensitivity="normal",
    theme="system",
    setup_done=False,
    sync_host="",
    sync_code="",
    sync_remote_rev=0,
    sync_pushed_rev=0,
    sync_last="",
    sync_peers=[],
    hub_on=False,
    ics_token="",
    hub_code="",
    hub_last="",
    serve_assets=False,
    coach_keep="",
    map_tiles=False,
    device_id="",
    device_name="",
    health_on=False,
    health_last="",
    watchfolder_path="",
    watchfolder_on=False,
    watchfolder_last="",
    team_on=False,
    team_days=[0, 1, 2, 3, 4],
    team_min=90.0,
    team_label="Team practice",
    team_sport="Run",
    wake_weekday="06:30",
    wake_weekend="08:00",
    wake_once={},
    school_days=[0, 1, 2, 3, 4],
    sleep_goal=0.0,
    winddown=30,
    notify_bedtime=True,
    notify_checkin=True,
    checkin_time="07:00",
    notify_nudge=True,
    nudge_time="19:00",
    brief_min=45,
    home_place="",
    home_lat=0.0,
    home_lon=0.0,
    train_time="07:00",
    team_time="15:30",
)

LIN = {
    "dist": (1 / KM_MI, "km", "mi"),
    "weight": (KG_LB, "kg", "lb"),
    "height": (1 / 2.54, "cm", "in"),
    "elev": (M_FT, "m", "ft"),
    "vol": (L_OZ, "L", "oz"),
}

MET = {
    "Swim": 8,
    "Bike": 8,
    "Run": 10,
    "Brick": 9,
    "Row": 8.5,
    "Ski": 9,
    "Hike": 6,
    "Walk": 4,
    "Paddle": 6,
    "Strength": 5,
    "Mobility": 2.5,
    "Other": 6,
}

# Open-class references (seconds), men then women. Running: world records - track for the mile/5K/10K, road for
# the half and marathon. Swimming: long-course freestyle world records. Plain constants: edit when a record falls.
REF_TIMES = {
    ("Run", "1mi"): (223.13, 247.64),
    ("Run", "2mi"): (474.10, 538.58),
    ("Run", "5k"): (755.36, 840.21),
    ("Run", "10k"): (1571.0, 1734.14),
    ("Run", "half"): (3402.0, 3772.0),
    ("Run", "mar"): (7235.0, 7796.0),
    ("Swim", "100m"): (46.40, 51.71),
    ("Swim", "400m"): (220.0, 235.0),
    ("Swim", "1500m"): (871.0, 920.5),
    ("Row", "2k"): (335.8, 381.1),  # 2 km erg world records (Concept2), not on-water
    # Bike: the UCI hour record (56.79 km men, 50.46 km women) carried to each distance with a fatigue decay -
    # 59 / 56.8 / 51.5 / 49 km/h for 20 / 40 / 100 / 160 km, women at the hour-record ratio. Pure time-trial speeds.
    # ponytail: a road race is drafted, hilly or both, so a good result there reads low (or high, in a peloton)
    # against these; the page says so. Course-adjusting would need elevation and wind per ride.
    # Short bike efforts: track world records - flying 200 m (Lavreysen), standing 1 km (Hoogland), 4 km pursuit
    # (Ganna) - and 10 km on the hour-record curve; women at the same hour-record ratio as the rest.
    ("Bike", "200m"): (9.088, 10.23),
    ("Bike", "1k"): (55.433, 62.38),
    ("Bike", "4k"): (239.64, 269.69),
    ("Bike", "10k"): (604.0, 679.7),
    ("Bike", "20k"): (1220.0, 1373.0),
    ("Bike", "40k"): (2535.0, 2854.0),
    ("Bike", "100k"): (6990.0, 7868.0),
    ("Bike", "160k"): (11755.0, 13232.0),
}

RECORD_EVENTS = [  # sport, key, label, km - the distances a best effort is hunted for
    ("Run", "1mi", "1 mile", 1.609344),
    ("Run", "2mi", "2 mile", 3.218688),
    ("Run", "5k", "5K", 5.0),
    ("Run", "10k", "10K", 10.0),
    ("Run", "half", "Half marathon", 21.0975),
    ("Run", "mar", "Marathon", 42.195),
    ("Swim", "100m", "100 m", 0.1),
    ("Swim", "400m", "400 m", 0.4),
    ("Swim", "1500m", "1500 m", 1.5),
    ("Row", "2k", "2 km", 2.0),
    ("Bike", "200m", "200 m sprint", 0.2),
    ("Bike", "1k", "1 km", 1.0),
    ("Bike", "4k", "4 km", 4.0),
    ("Bike", "10k", "10 km ride", 10.0),
    ("Bike", "20k", "20 km ride", 20.0),
    ("Bike", "40k", "40 km ride", 40.0),
    ("Bike", "100k", "100 km ride", 100.0),
    ("Bike", "160k", "160 km ride", 160.0),
]

# Peak power, graded as W/kg against the top row of the Coggan power profile (5 s, 1 min, 5 min, FTP); 20 min is
# FTP / 0.95 and 60 min is the FTP row itself. (secs, label, (men W/kg, women W/kg)); None = shown, not ranked.
POWER_EVENTS = [
    (5, "5 s", (24.04, 19.42)),
    (15, "15 s", None),
    (30, "30 s", None),
    (60, "1 min", (11.50, 9.29)),
    (300, "5 min", (7.60, 6.61)),
    (1200, "20 min", (6.78, 5.99)),
    (3600, "60 min", (6.44, 5.69)),
]

# Threshold references: world-class sustainable output. Run = the one-hour run records (21.33 km / 18.93 km) as
# s/km; swim = world-record 1500 pace as s/100 m; bike = the top row of the Coggan power profile, W/kg at FTP.
REF_THRESHOLD = {("Run", "thr"): (168.8, 190.2), ("Swim", "thr"): (58.1, 61.4), ("Bike", "thr"): (6.44, 5.69)}

# Coggan/Allen power profile, FTP column: W/kg -> a Coggan score, used ONLY to name the power-profile row (Cat 5 ... Cat 1,
# Exceptional, World class) shown beside a bike rank. The rank itself is scored like running: your W/kg as a share of the
# world-best hour (REF_THRESHOLD), age-adjusted. The Coggan table is a lot stricter than that at the low end (it put 2.4 W/kg
# in Iron while a 4:30/km threshold pace was Platinum), so it no longer decides the tier.
COGGAN = {
    "M": [(2.21, 25), (2.79, 35), (3.47, 47), (4.20, 58), (4.94, 70), (5.69, 82), (6.44, 100)],
    "F": [(1.80, 25), (2.26, 35), (2.90, 47), (3.60, 58), (4.30, 70), (5.03, 82), (5.69, 100)],
}

COGGAN_LABEL = [
    (25, "Cat 5 / untrained"),
    (35, "Cat 4"),
    (47, "Cat 3"),
    (58, "Cat 2"),
    (70, "Cat 1"),
    (82, "Exceptional"),
    (100, "World class"),
]

# Age factor: what share of an open-class athlete's standard applies at this age - 1.0 through the peak years, under it
# for juniors and masters so both get credit for racing off peak. These are the 10 km road factors of the 2020 WMA /
# USATF tables (Alan Jones; read from the CC BY 4.0 copy at github.com/Runalyze/age-grade), men then women: the sexes
# age differently, and one hand-drawn curve for both gave a man of 70 a tenth more credit than the tables do.
# ponytail: one distance stands for every event, and running for the bike and the water, where ageing is a bit kinder.
AGE_CURVE = {
    "M": [
        (8, 0.7556), (10, 0.8356), (12, 0.8996), (14, 0.9476), (16, 0.9796), (18, 0.9993), (20, 1.0), (30, 1.0),
        (35, 0.9795), (40, 0.9443), (45, 0.9076), (50, 0.8709), (55, 0.8341), (60, 0.7974), (65, 0.7607), (70, 0.7212),
        (75, 0.6669), (80, 0.5965), (85, 0.5099), (90, 0.4071),
    ],
    "F": [
        (8, 0.7794), (10, 0.8333), (12, 0.8798), (14, 0.9191), (16, 0.9520), (18, 0.9820), (20, 1.0), (30, 1.0),
        (35, 0.9730), (40, 0.9429), (45, 0.9017), (50, 0.8524), (55, 0.8027), (60, 0.7530), (65, 0.7033), (70, 0.6536),
        (75, 0.6005), (80, 0.5299), (85, 0.4403), (90, 0.3317),
    ],
}

# Tier bands on the score, carrying running's age-grade class names. Three divisions inside each band (III at the
# bottom, I at the top) give a visible next step: Gold III -> Gold II -> Gold I -> Platinum III.
#
# The scale is still anchored on the literal world record (grade_time: ref/actual*100, so matching the WR exactly
# is 100) - that part is sound and worth keeping, since it is the one truly objective, unfakeable reference point
# this app has, with no backend and no real leaderboard to grade against instead. But banding that scale evenly
# in tens (50/60/70/80/90) packed nearly all of real human achievement into Iron through Silver: even a 15:00 5K,
# itself a genuinely elite open adult time, only cleared Platinum, while Diamond and Elite sat reserved for
# performances within a few percent of the outright world record - i.e. for nobody who isn't a professional
# record-holder. A locally competitive runner, clearly ahead of most of a real field, read as barely above
# Iron. These bands are re-spaced so a strong-but-human performance lands where it reads as strong.
#
# The lines are one set, not a list of numbers: move one and the others have to follow (records_selftest checks it).
# Elite (14:09 for the 5K of a man of 18) and Champion (15:00, the fifth runner of a top Division I team) are fixed,
# judged by people who race there. Below them every step is a little longer than the one above, because a second costs
# more the faster you are: 17 s a division in Champion, then 20, 24, 32, 42, 60, 88, 132. So each tier is also rarer
# than the last by a factor that grows evenly. The lines come out at 15:59, 17:13, 18:48, 20:56, 23:57, 28:22, 35:00.
#
# The score is what makes that possible: among men of 20 to 30 it is a bell curve (Running Level's 5, 20, 50, 80 and
# 95 % of the 5K fit a mean of 55.8 and a spread of 9.5 within 0.15 points; the marathon gives the same curve). It puts
# one high school boy in 162 under 16:00, and the season's results count one in 167.
TIERS = [
    ("Iron",     0,    36,   "", "#8a919c"),
    ("Bronze",   36,   44.4, "", "#b5783c"),
    ("Silver",   44.4, 52.6, "", "#9aa5b1"),
    ("Gold",     52.6, 60.2, "", "#d9a521"),
    ("Platinum", 60.2, 67,   "", "#2fb8bf"),
    ("Emerald",  67,   73.2, "", "#17b26a"),
    ("Ruby",     73.2, 78.8, "", "#e03131"),
    ("Diamond",  78.8, 84,   "", "#4f8dff"),
    ("Champion", 84,   89,   "", "#ec4899"),
    ("Elite",    89,   None, "World Class", "#b45bff"),
]
TIER_LIST = [dict(tier=n, at=lo, cls=lab, colour=c) for n, lo, _, lab, c in TIERS]  # the way the screens want them

WINDOW_SLACK = 1.15  # how far a block of splits may overshoot the target before it stops counting as that effort

# Multisport: one reference total per standard distance, men then women. Unlike a track record these are far
# more course-dependent - wetsuit and current on the swim, elevation and draft-legal racing on the bike - so the
# page says so and the rank is a guide, not a stopwatch. Approximate world-best performances.
MULTI_EVENTS = [  # key, label, the PRESETS entry whose legs it matches, reference total
    ("tri_sprint", "Sprint triathlon", "Sprint triathlon", (3060, 3390)),
    ("tri_oly", "Olympic triathlon", "Olympic triathlon", (6240, 6840)),
    ("tri_70", "70.3 / half-distance", "70.3 / half-distance triathlon", (12544, 13890)),
    ("tri_full", "Ironman", "Ironman / full-distance triathlon", (26600, 28960)),
    ("du_sprint", "Sprint duathlon", "Sprint duathlon", (3120, 3480)),
    ("du_std", "Standard duathlon", "Standard duathlon", (6300, 7020)),
    ("aquabike", "Aquabike (half)", "Aquabike (half)", (7700, 8600)),
]

# A run off the bike is not a standalone run, so it is graded against world-class triathlon run splits instead
# of track records. The gap widens with distance, which is the bike fatigue showing up.
REF_OFF_BIKE = {5.0: (870, 990), 10.0: (1740, 1950), 21.0975: (4080, 4560), 42.195: (9000, 9840)}

OFF_BIKE_LABEL = {
    5.0: "5K off the bike",
    10.0: "10K off the bike",
    21.0975: "Half marathon off the bike",
    42.195: "Marathon off the bike",
}

# (weekday Mon=0, key, sport, share of weekly hours, typical IF, priority 1=key session)
TEMPLATES = {
    "tri": [
        (0, "swim_easy", "Swim", 0.06, 0.65, 3),
        (1, "bike_q", "Bike", 0.15, 0.85, 1),
        (1, "run_easy", "Run", 0.07, 0.70, 4),
        (2, "swim_q", "Swim", 0.10, 0.80, 2),
        (2, "run_q", "Run", 0.10, 0.85, 1),
        (3, "bike_mid", "Bike", 0.12, 0.75, 2),
        (4, "swim_end", "Swim", 0.08, 0.72, 3),
        (5, "long_bike", "Bike", 0.22, 0.72, 1),
        (6, "long_run", "Run", 0.12, 0.72, 1),
    ],
    "run": [
        (1, "run_q", "Run", 0.16, 0.88, 1),
        (2, "run_easy", "Run", 0.12, 0.70, 3),
        (3, "run_tempo", "Run", 0.15, 0.85, 1),
        (4, "run_easy", "Run", 0.10, 0.68, 4),
        (5, "run_strides", "Run", 0.13, 0.70, 3),
        (6, "long_run", "Run", 0.34, 0.74, 1),
    ],
    "bike": [
        (1, "bike_q", "Bike", 0.17, 0.88, 1),
        (2, "bike_easy", "Bike", 0.12, 0.62, 4),
        (3, "bike_mid", "Bike", 0.17, 0.80, 1),
        (5, "bike_end", "Bike", 0.20, 0.70, 2),
        (6, "long_bike", "Bike", 0.34, 0.72, 1),
    ],
    "swim": [
        (0, "swim_easy", "Swim", 0.14, 0.65, 3),
        (1, "swim_q", "Swim", 0.20, 0.82, 1),
        (2, "swim_end", "Swim", 0.18, 0.72, 2),
        (3, "swim_easy", "Swim", 0.12, 0.65, 4),
        (4, "swim_q", "Swim", 0.16, 0.82, 1),
        (6, "swim_long", "Swim", 0.20, 0.72, 1),
    ],
    "du": [
        (1, "bike_q", "Bike", 0.17, 0.85, 1),
        (2, "run_easy", "Run", 0.10, 0.70, 3),
        (3, "run_q", "Run", 0.15, 0.86, 1),
        (4, "bike_easy", "Bike", 0.10, 0.62, 4),
        (5, "long_bike", "Bike", 0.26, 0.72, 1),
        (6, "long_run", "Run", 0.22, 0.73, 1),
    ],
    "aquabike": [
        (0, "swim_easy", "Swim", 0.10, 0.65, 3),
        (1, "bike_q", "Bike", 0.18, 0.85, 1),
        (2, "swim_q", "Swim", 0.14, 0.80, 1),
        (3, "bike_mid", "Bike", 0.16, 0.76, 2),
        (4, "swim_end", "Swim", 0.12, 0.72, 2),
        (6, "long_bike", "Bike", 0.30, 0.72, 1),
    ],
    "generic": [
        (1, "gen_q", "*", 0.18, 0.86, 1),
        (2, "gen_easy", "*", 0.14, 0.68, 3),
        (3, "gen_tempo", "*", 0.18, 0.80, 1),
        (5, "gen_easy", "*", 0.15, 0.68, 3),
        (6, "gen_long", "*", 0.35, 0.72, 1),
    ],
}

DESC = {
    "swim_easy": {
        "Recovery": "Easy swim, drills only. Relaxed.",
        "*": "Technique swim: drills (catch-up, scull, 6-kick switch) then easy @ {css_easy}.",
    },
    "swim_q": {
        "Base": "CSS set: 8-10 x 100 @ {cssp}, 15 s rest.",
        "Build": "CSS set: 3 x (4x200 @ CSS+2s, 20 s rest), 1 min between rounds.",
        "Peak": "Race-pace set: 3 x 400 @ race effort, 45 s rest. Sight every 6-8 strokes.",
        "Taper": "6x100 @ {cssp} with full rest. Short and sharp.",
        "Recovery": "Easy swim, drills.",
    },
    "swim_end": {
        "Base": "Endurance: 4x400 steady @ {css_easy}, 30 s rest.",
        "Build": "Endurance: 3x600 @ CSS+3s, pull buoy on the last one.",
        "Peak": "Continuous 2000-2500 steady. Practise starts and sighting.",
        "*": "Easy aerobic swim @ {css_easy}.",
    },
    "swim_long": {
        "Base": "Long aerobic swim, continuous or 5x500 @ {css_easy}.",
        "Build": "Long swim: 2 x 1000 @ CSS+4s, 1 min rest.",
        "Peak": "Race-distance rehearsal at goal effort, ideally in open water with feeding practice.",
        "*": "Steady aerobic swim @ {css_easy}.",
    },
    "bike_q": {
        "Base": "Sweet spot: 3x10 min @ {ssw}, 5 min easy between; rest Z2 {z2w}. Cadence 85-95.",
        "Build": "Threshold: 3x12-15 min @ {thrw}, 5 min recoveries.",
        "Peak": "Race-specific: 2x20-25 min @ {racew} + 4x3 min @ {vo2w}.",
        "Taper": "3x8 min @ {racew}. Keep sharpness, drop volume.",
        "Recovery": "Easy spin Z1-Z2 {z2w} with a few high-cadence spin-ups.",
    },
    "bike_mid": {
        "Base": "Endurance Z2 @ {z2w} with 3x5 min high cadence (100+).",
        "Build": "Tempo: 2x20 min @ {racew}, race position.",
        "Peak": "Endurance with 3x10 min @ {racew}. Rehearse race fueling.",
        "*": "Easy endurance ride Z2 @ {z2w}.",
    },
    "bike_easy": {"*": "Recovery spin 45-60 min Z1 (under {z1w}). Legs should feel better after."},
    "bike_end": {
        "Base": "Endurance ride Z2 @ {z2w}.",
        "Build": "Endurance ride with 30 min @ tempo {tempow}.",
        "Peak": "Endurance ride with 2x15 min @ {racew}.",
        "*": "Easy endurance ride Z2 @ {z2w}.",
    },
    "long_bike": {
        "Base": "Long ride Z2 @ {z2w}. Fuel ~60 g carbs/h. Extend duration gradually.",
        "Build": "Long ride Z2, last 45-60 min @ {racew}.{brick} Fuel {carbs} g carbs/h.",
        "Peak": "Race simulation: long ride with 2x45 min @ {racew}.{brick} Full race kit + nutrition.",
        "Taper": "60-90 min with 20 min @ {racew}.",
        "Recovery": "Easy ride Z1-Z2. Coffee stop allowed.",
    },
    "run_easy": {
        "Recovery": "Easy 20-30 min jog @ {easy}, or skip if sore.",
        "*": "Easy run Z2 @ {easy}, conversational.",
    },
    "run_strides": {"*": "Easy run Z2 @ {easy} finishing with 6 x 20 s strides (fast, relaxed, full recovery)."},
    "run_q": {
        "Base": "Hills: 8 x 60 s uphill hard, jog down. Builds strength and economy.",
        "Build": "Threshold: 3-4 x 8 min @ {thr}, 2 min jog.",
        "Peak": "VO2 / race sharpening: 5 x 3 min @ {vo2p}, 2 min jog, or race-pace blocks @ {race_run}.",
        "Taper": "3 x 5 min @ {race_run}, easy otherwise.",
        "Recovery": "Easy run Z2 @ {easy}.",
    },
    "run_tempo": {
        "Base": "Steady: 20-30 min Z3 @ {steady} inside an easy run.",
        "Build": "Tempo: 25-35 min continuous @ {thr} to {steady}.",
        "Peak": "Race-pace run: 2 x 20 min @ {race_run}.",
        "Taper": "15 min @ {race_run} inside an easy run.",
        "Recovery": "Easy run Z2 @ {easy}.",
    },
    "long_run": {
        "Base": "Long run Z2 @ {easy}. Grow it no more than ~10%/week.",
        "Build": "Long run Z2 @ {easy}, last 20 min @ {steady}. Practise fueling.",
        "Peak": "Long run with 3 x 15 min @ {race_run}. Rehearse race shoes, kit and gels.",
        "Taper": "Shorter long run, easy, with 10 min @ {race_run}.",
        "Recovery": "Easy run @ {easy}.",
    },
    "gen_q": {
        "Base": "{sport}: 6 x 3 min hard (Z4, {hr4}) with 2 min easy.",
        "Build": "{sport}: 4 x 8 min at threshold (Z4, {hr4}), 3 min easy.",
        "Peak": "{sport}: race-pace blocks, 3 x 10 min at goal effort.",
        "Taper": "{sport}: short, 4 x 2 min at race effort.",
        "Recovery": "{sport}: easy Z1-Z2 ({hr2}).",
    },
    "gen_tempo": {
        "*": "{sport}: 2 x 15 min tempo (Z3), rest aerobic Z2 ({hr2}).",
        "Recovery": "{sport}: easy Z2 ({hr2}).",
    },
    "gen_easy": {"*": "{sport}: easy aerobic Z2 ({hr2}), smooth technique."},
    "gen_long": {
        "Base": "{sport}: long aerobic session Z2 ({hr2}). Build duration gradually.",
        "Build": "{sport}: long session Z2 with the last 20 min at race effort.",
        "Peak": "{sport}: race simulation at goal effort with race fueling.",
        "*": "{sport}: aerobic Z2 ({hr2}).",
    },
}

# Race-pace work is sized for the event, not the phase. key_session does that for the weeks that build; these swap the
# half-marathon-sized taper lines above for shorter events (keyed by the exact text; pace placeholders still apply).
EVENT_TEXT = {
    "short": {  # a run leg under about 12 minutes: the mile, the 1500
        "3 x 5 min @ {race_run}, easy otherwise.": "3 x 400 m @ {race_run}, easy otherwise.",
        "15 min @ {race_run} inside an easy run.": "2 x 300 m @ {race_run} inside an easy run.",
        "Shorter long run, easy, with 10 min @ {race_run}.":
            "Shorter long run, easy, with 4 x 20 s strides at the end.",
    },
    "mid": {  # 12-50 minutes: the 5K and 10K
        "3 x 5 min @ {race_run}, easy otherwise.": "3 x 3 min @ {race_run}, easy otherwise.",
        "15 min @ {race_run} inside an easy run.": "10 min @ {race_run} inside an easy run.",
        "Shorter long run, easy, with 10 min @ {race_run}.": "Shorter long run, easy, with 5 min @ {race_run}.",
    },
}

# Sessions that only vary: the plan walks each list week by week so the same easy run or long ride doesn't read the
# same every time. The ones with work in them are written by key_session, which sizes the work as well.
VARIANTS = {
    "long_run": {
        "Base": [
            "Long run Z2 @ {easy}. Grow it no more than ~10%/week.",
            "Long run Z2 @ {easy} on a hillier route, walk the steepest parts if needed.",
            "Long run Z2 @ {easy}, with 4 x 20 s strides in the last 10 minutes.",
        ],
    },
    "run_easy": {
        "Base": [
            "Easy run Z2 @ {easy}, conversational.",
            "Easy run Z2 @ {easy} on soft ground if you can. Relax the shoulders.",
            "Easy run Z2 @ {easy} with 4 x 20 s strides at the end.",
        ],
        "Build": [
            "Easy run Z2 @ {easy}, conversational.",
            "Easy run Z2 @ {easy}, short and relaxed. It should make tomorrow better.",
            "Easy run Z2 @ {easy} with 6 x 20 s strides at the end.",
        ],
    },
    "bike_mid": {
        "Base": [
            "Endurance Z2 @ {z2w} with 3x5 min high cadence (100+).",
            "Endurance Z2 @ {z2w} with 6 x 1 min tempo bursts @ {tempow}.",
            "Endurance Z2 @ {z2w}, steady. Practise riding relaxed and aero.",
        ],
    },
    "long_bike": {
        "Base": [
            "Long ride Z2 @ {z2w}. Fuel ~60 g carbs/h. Extend duration gradually.",
            "Long ride Z2 @ {z2w} on rolling terrain, keep it steady up the climbs. Fuel ~60 g carbs/h.",
        ],
    },
    "bike_end": {
        "Base": [
            "Endurance ride Z2 @ {z2w}.",
            "Endurance ride Z2 @ {z2w} with 5 x 30 s high-cadence spin-ups.",
        ],
    },
}
for _k, _phases in VARIANTS.items():
    DESC[_k].update(_phases)

RACE_WEEK_DESC = {
    "Swim": "Short swim with 4 x 100 at race effort. Stay loose.",
    "Bike": "Openers: 3 x 3 min at race effort, rest easy.",
    "Run": "Easy run with 4 x 20 s strides.",
    "*": "Short and easy with a few 1-min race-effort pickups.",
}

PHASE_FOCUS = {
    "Base": "Aerobic engine, technique, strength. Mostly Z2.",
    "Build": "Threshold work and race-specific sessions.",
    "Peak": "Race simulations at goal pace; rehearse nutrition and kit.",
    "Recovery": "Absorb the training. Easy volume only.",
    "Taper": "Volume down, keep some intensity.",
    "Race week": "Stay fresh, fuel up, execute.",
    "Checkpoint": "A lighter week, then a test of what the block has built.",
}

TEAM_TAG = "Team practice"

# ---------------------------------------------------------------- sessions the athlete schedules themselves
# kind -> (intensity factor, run pace as a multiple of threshold pace (slow end, fast end), heart-rate zone index)
SCHED_KINDS = {
    "Easy": (0.70, (1.29, 1.14), 1),
    "Long": (0.72, (1.29, 1.14), 1),
    "Recovery": (0.62, (1.45, 1.29), 0),
    "Tempo": (0.85, (1.13, 1.06), 2),
    "Intervals": (0.88, (0.99, 0.94), 4),
    "Race pace": (0.90, (1.05, 1.0), 3),
}

SCHED_DETAIL = {
    "Easy": "conversational, Z2",
    "Long": "steady Z2 the whole way; practise your fueling",
    "Recovery": "very easy, shorter than you think",
    "Tempo": "comfortably hard, Z3, after a 10-15 min warm-up",
    "Intervals": "hard reps with easy recoveries, after a 15 min warm-up",
    "Race pace": "blocks at goal race effort",
}

PACED = {"Run": 1.0, "Walk": 2.3, "Hike": 2.8}  # rough pace multiples for sports that can be timed from a distance

SEVERITY_HELP = {
    1: "Train as planned, keep it easy and watch it.",
    2: "Shorter, easier sessions in the affected sports.",
    3: "Affected sports swapped for cross-training.",
    4: "Cross-training only, reduced volume.",
    5: "Rest and rehab only.",
}

BODY = {  # area -> default restricted sports, rehab, when to get it checked
    "Ankle": (
        LOWER,
        "Ankle circles and alphabet, towel scrunches; once walking is pain-free: calf raises (two legs, then one) and single-leg balance, eyes open then closed.",
        "Get it checked if you couldn't take 4 steps straight after the injury or can't now, if the bony back edge or tip of either ankle bone or the base of the 5th toe bone is tender to press, or if swelling and bruising are severe.",
    ),
    "Foot / plantar": (
        LOWER,
        "Towel scrunches, rolling the arch on a ball, calf stretches, slow single-leg calf raises.",
        "Get it checked if pain is sharp and pinpoint on a bone, or worse at rest or at night (possible stress fracture).",
    ),
    "Achilles / calf": (
        LOWER,
        "Isometric calf holds (5 x 45 s), then slow heavy calf raises straight- and bent-knee as pain allows.",
        "Get it checked urgently if you felt a pop or kick at the back of the ankle or can't rise onto your toes.",
    ),
    "Shin": (
        LOWER,
        "Calf raises, tibialis raises against a wall, hip and glute work. Swap impact for bike or pool.",
        "Get it checked if the pain is pinpoint on the bone, hurts to hop, or aches at rest or at night (possible stress fracture).",
    ),
    "Knee": (
        LOWER + ["Bike"],
        "Quad sets, straight-leg raises, glute bridges, side-lying leg raises, step-downs within a pain-free range.",
        "Get it checked if the knee swelled quickly, locks or gives way, or you can't straighten it fully.",
    ),
    "Hip / groin": (
        LOWER,
        "Glute bridges, clamshells, side planks, gentle adductor squeezes.",
        "Get it checked if there's deep groin pain on weight-bearing or pain at night (possible stress fracture).",
    ),
    "Hamstring": (
        ["Run"],
        "Isometric bridge holds, then bridges and Nordic lowers progressed slowly; no stretching into pain early on.",
        "Get it checked if there was a pop, large bruising, or you can't walk normally.",
    ),
    "IT band / outer knee": (
        LOWER,
        "Hip abductor work (side-lying raises, banded walks), glute bridges, foam-roll the outer thigh (not the knee).",
        "",
    ),
    "Lower back": (
        ["Run", "Row"],
        "Walking, cat-cow, bird-dog, dead bug, glute bridges. Stay gently active.",
        "Get urgent care for numbness in the groin or saddle area, bladder or bowel changes, or leg weakness.",
    ),
    "Shoulder": (
        ["Swim", "Row", "Paddle", "Ski"],
        "Band external rotations, scapular retraction, wall slides within a pain-free range.",
        "Get it checked if you can't lift the arm, it looks deformed, or there's numbness down the arm.",
    ),
    "Wrist / hand": (
        ["Row", "Paddle", "Ski"],
        "Gentle range of motion, grip squeezes as pain allows.",
        "Get it checked if there's bony tenderness at the base of the thumb (possible scaphoid fracture).",
    ),
    "Other": (
        [],
        "Gentle pain-free mobility and strength for the area.",
        "Get it checked if it's not clearly improving within 1-2 weeks.",
    ),
}

KIND_GUIDANCE = {
    "Injury": [
        "First 2-3 days: protect it, elevate it and use gentle compression. Avoid anything that sharply increases pain.",
        "Then load it gradually: pain up to about 3/10 during exercise is acceptable if it has settled by the next morning.",
        "Keep fitness with pain-free cross-training. The plan swaps affected sessions automatically.",
    ],
    "Illness": [
        "Neck check: symptoms only above the neck (runny nose, mild sore throat) mean easy exercise is fine if you feel up to it.",
        "Fever, chest symptoms, body aches or stomach bugs mean rest. Don't train through a fever.",
        "Return once you've been symptom-free for 24-48 h, starting easy. The plan ramps you back over 2 weeks.",
    ],
    "Fatigue": [
        "Protect sleep (8+ h in bed), eat enough carbohydrate, and drop intensity before you drop volume.",
        "Persistent fatigue is often under-fuelling (RED-S), low iron or ferritin, low vitamin D, illness, or life stress.",
        "If it doesn't lift after 2-3 weeks of lighter training, see a doctor and ask for bloodwork (full blood count, ferritin, vitamin D, thyroid).",
    ],
    "Other": ["Adjust training around it and note what helps. See a professional if it isn't improving."],
}

SWAP = {
    "Run": ["Bike", "Swim", "Row", "Ski", "Paddle"],
    "Bike": ["Swim", "Run", "Row"],
    "Swim": ["Bike", "Run", "Row"],
    "Row": ["Bike", "Swim", "Run"],
    "Hike": ["Bike", "Swim"],
    "Walk": ["Bike", "Swim"],
}

SWAP_DESC = {
    "Bike": "Bike (indoor trainer is fine)",
    "Swim": "Pool session: swim, or aqua jog if you're a runner",
    "Row": "Rowing erg",
    "Run": "Run",
    "Ski": "Ski / ski erg",
    "Paddle": "Paddle",
}

# ---------------------------------------------------------------- what the coach says
# The plan templates have always kept their prose in a catalog keyed by session and phase (see DESC below);
# the advisory layer grew its sentences inline instead. These are the same idea: an id, a template, and the
# numbers filled in at the point of use, so the wording can be rewritten - or swapped for another voice, or
# translated - without reading the logic that decides which line applies.
#
# Keys are stable identifiers and are never shown. Values are str.format templates. Anything that is not
# prose - SQL, column names, sport names that are also database values - stays where it is on purpose.
COPY = {
    # why today is what it is. Ordered loosely by how decisive the reason tends to be.
    "advice.issue": "{name} is active ({severity})",
    "advice.streak.many": "{n} hard days back to back - that is where injuries come from",
    "advice.streak.owed": "Two hard days in a row and {hours:.0f} h of recovery still owed",
    "advice.streak.two": "Two hard days in a row already",
    "advice.recovery.deep": "{hours:.0f} h of recovery still owed from the last few sessions",
    "advice.recovery.some": "{hours:.0f} h of recovery still owed",
    "advice.recovery.tail": "{hours:.0f} h of recovery left to run down",
    "advice.rest.none": "{n} days straight without a day off",
    "advice.rest.few": "{n} days since your last day off",
    "advice.acwr.spike": "This week is {acwr:.1f}x your usual load - back off after a jump that size",
    "advice.acwr.high": "This week is running {acwr:.1f}x your usual load",
    "advice.new": "Follow the plan as it is written. It starts adjusting to you once you have logged a session or two",
    "advice.acwr.low": "Load has dropped to {acwr:.1f}x your usual - you can afford more",
    "advice.monotony": "Every day has looked the same this week (monotony {monotony:.1f}) - hard days need easy days around them",
    "advice.ready.poor": "Readiness {score}/100 from this morning's check-in",
    "advice.ready.low": "Readiness {score}/100",
    "advice.ready.mid": "Readiness {score}/100",
    "advice.ready.good": "Readiness {score}/100 and nothing left to recover from",
    "advice.ready.plan": "Readiness {score}/100: a good day to do the plan's work well, not to add to it",
    "advice.form.hole": "Form is {tsb:+d} - you are deep in the hole",
    "advice.form.low": "Form is {tsb:+d}",
    "advice.form.fresh": "Form is {tsb:+d} - you are fresh",
    "advice.on_plan": "You are on plan (load {done} of {planned} over the last week), and it already leaves room to "
    "absorb its own hard days",
    "advice.nothing": "Nothing in your load or check-ins says to change anything",
    "advice.gap": "{n} days since your last logged session - ease back in before anything hard",
    "advice.phase.fresh": "Fresh, as a {phase} week should leave you - the plan keeps it easy on purpose",
    "advice.race.near": "{name} is in {n} days - bank the freshness for race day",
    # what the verdict does to the session
    "session.rest.had": "Rest day. {why}. The plan had {planned} today - move it to tomorrow, the week will absorb it.",
    "session.rest.empty": "Rest day. {why}. Nothing was planned anyway.",
    "session.easy": "Easy only today. {why}. Keep it Z1-Z2 ({lo:.0f}-{hi:.0f} bpm), no intervals, and cut it "
    "short if it still feels like work. Originally planned: {was}",
    "session.moderate": "Hold it at tempo or below. {why}. Drop any reps above threshold and keep the rest of "
    "the session as written. Originally planned: {was}",
    # where the training is going
    "status.none": "Log a couple of weeks of training and this starts reading your direction.",
    "status.detraining": "Fitness is falling {drop:.1f} a week. If this is not a planned break, get a regular week back in.",
    "status.planned": "Fitness is easing {drop:.1f} a week while {why}. "
    "That is planned: it comes back once you build again.",
    "status.overreach.load": "Load has spiked well above what you are used to.",
    "status.overreach.form": "Form at {tsb:+d} is far enough down that fitness stops being the thing that improves.",
    "status.peaking": "Fitness is high and you are coming fresh. This is the shape you want on race day.",
    "status.productive": "Fitness is climbing {ramp:.1f} a week and you are absorbing it. Keep doing what you are doing.",
    "status.unproductive": "Load is going up but your pace at a given heart rate is drifting the wrong way. "
    "Usually sleep, stress or fuel.",
    "status.recovery": "A lighter week than usual, and form is coming back. This is where the work lands.",
    "status.maintaining": "Fitness is holding steady. Enough to keep what you have, not enough to build.",
    # how the last four weeks were spent
    "mix.polarised": "Close to the 80/20 shape most endurance training works best in.",
    "mix.grey": "{moderate}% of your time sits in the moderate band - hard enough to tire you, easy "
    "enough not to drive much adaptation. Push the hard days harder and let the easy days "
    "be genuinely easy.",
    "mix.close": "{easy}% easy. A little more of it genuinely easy would bring you to the 80/20 shape most endurance "
    "training works best in.",
    "mix.too_easy": "Almost all of it is easy. That builds a base, but you need some genuinely hard work to get faster.",
    "mix.too_hard": "{hard}% hard is a lot. Most of it should be easy enough to hold a conversation.",
    # bests
    "pr.unclaimed": "Race or log a {label} to claim this rank",
    "pr.unclaimed.multi": "{label}: log a finish time to claim this rank",
    "pr.near": "Your {logged} on {date} is close, but too far off {target} to count. Edit it to the "
    "real distance if that is what it was.",
    "pr.source.logged": "Logged session",
    "pr.source.adjusted": "Logged as {logged}, adjusted",
    "pr.source.block": "Best block of a longer session",
    "pr.source.within": "Inside {name}",
    "pr.source.passing": "Fastest stretch of an easy run",
    "pr.source.power": "Power meter",
    "pr.source.est_power": "Estimated from GPS",
    "pr.unclaimed.power": "Ride with a power meter, or outdoors with GPS, to set a {label} best",
    "pr.source.pace": "Average pace of a {dist} session",
    "pr.source.profile": "Profile benchmark race",
    "pr.trend.none": "Not enough dated history here yet to project a trend",
    "pr.trend.flat": "Your times here aren't trending down, so there's no honest rate to project from",
    "pr.trend.eta": "{rank} around {date}, at the rate you are improving",
    "pr.trend.arrived": "Your recent results point past {rank} already: one more go should show it",
}

# verdict -> (label, how much of the planned session survives, what it turns into)
VERDICTS = {
    "rest": ("Take the day off", 0.0, "rest"),
    "easy": ("Keep it easy", 0.65, "easy"),
    "moderate": ("Train, but cap the intensity", 0.9, "moderate"),
    "normal": ("Go as planned", 1.0, "normal"),
    "push": ("You have room to push", 1.0, "push"),
}

# Where the training is actually going. One label, the way a watch gives you one, but with the reasoning shown.
STATUS_COLOUR = {
    "Peaking": "#b45bff",
    "Productive": "#12b76a",
    "Maintaining": "#00a3ff",
    "Recovery": "#0fb5ae",
    "Overreaching": "#e07800",
    "Unproductive": "#f0387c",
    "Detraining": "#8a919c",
    "No data": "#8a919c",
}

DEFAULT_HABITS = [
    ("h-bed", "In bed by bedtime"),
    ("h-stretch", "10 min stretching or mobility"),
    ("h-water", "Eat within an hour of a hard session"),  # uid kept: databases seeded before share it
]

DEFAULT_QUOTES = [
    ("Let it offend you that someone could be handed your days and turn them into something great.", "Seneca"),
    ("We are what we repeatedly do. Excellence, then, is not an act, but a habit.", "Will Durant"),
    ("I am not what happened to me, I am what I choose to become.", "Carl Jung"),
    ("Whether you think you can or you think you can't, you're right.", "Henry Ford"),
    ("Discipline is choosing between what you want now and what you want most.", "Unknown"),
    ("You don't have to be great to start, but you have to start to be great.", "Zig Ziglar"),
    ("Fall seven times, stand up eight.", "Japanese proverb"),
    ("You have power over your mind, not outside events. Realize this, and you will find strength.", "Marcus Aurelius"),
    ("Suffer the pain of discipline or suffer the pain of regret.", "Jim Rohn"),
    ("The miracle isn't that I finished. The miracle is that I had the courage to start.", "John Bingham"),
    ("No man is free who is not master of himself.", "Epictetus"),
    ("The greater the difficulty, the more glory in surmounting it.", "Epictetus"),
    ("You have to be able to feel comfortable being uncomfortable.", "Georges St-Pierre"),
    ("You can't cross the sea merely by standing and staring at the water.", "Rabindranath Tagore"),
    ("Nobody cares about your excuses. Nobody feels sorry for you. And nobody's going to do it for you.", "Unknown"),
    ("The obstacle in the path becomes the path.", "Marcus Aurelius"),
    ("There is no elevator to success; you have to take the stairs.", "Zig Ziglar"),
    ("Your brain will always quit before your legs do.", "Unknown"),
    ("You don't finish a marathon because you're strong. You finish because you refuse to stop.", "Unknown"),
]

# starter content that was dropped or corrected, applied once to databases seeded before, to rows nobody has edited
CURATED_QUOTES = dict(
    drop=[
        "Pain is temporary. Quitting lasts forever.",
        "The only thing standing between you and your goal is the story you keep telling yourself about why you can't "
        "achieve it.",
        "The wall is a myth. There's no such thing as hitting the wall. "
        "It's just a matter of how hard you're willing to push.",
    ],
    unknown=["Discipline is choosing between what you want now and what you want most."],
    habits=[("h-water", "Drink 8 glasses of water", "Eat within an hour of a hard session")],
)

# later additions ship as their own batch, so existing databases get them once too
QUOTE_BATCHES = [
    (
        "seeded_quotes2",
        [
            ("We suffer more often in imagination than in reality.", "Seneca"),
            ("Difficulties strengthen the mind, as labor does the body.", "Seneca"),
            ("Rule your mind or it will rule you.", "Horace"),
            (
                "Man cannot remake himself without suffering, for he is both the marble and the sculptor.",
                "Alexis Carrel",
            ),
            ("It is not the mountain we conquer, but ourselves.", "Edmund Hillary"),
            ("Do not pray for an easy life, pray for the strength to endure a difficult one.", "Bruce Lee"),
            (
                "If you want to run, run a mile. If you want to experience a different life, run a marathon.",
                "Emil Zátopek",
            ),
        ],
    ),
    (
        "seeded_quotes3",
        [
            ("Somebody may beat me, but they are going to have to bleed to do it.", "Steve Prefontaine"),
            (
                "The man who can drive himself further once the effort gets painful is the man who will win.",
                "Roger Bannister",
            ),
            ("Don't wish it were easier; wish you were better.", "Jim Rohn"),
            ("Don't stop when you're tired. Stop when you're done.", "David Goggins"),
        ],
    ),
]

ACTIVITY = {"sedentary": 1.25, "light": 1.35, "moderate": 1.5, "active": 1.7}

# key -> (label, kind, help). kind: str/int/float/date/time/pace/swim/weight/height/dist/vol/bool/sports/
# or ("select", [(value, label), ...])
PROFILE_META = {
    "name": ("Name", "str", ""),
    "units": ("Units", ("select", [("imperial", "Imperial"), ("metric", "Metric")]), ""),
    "sex": ("Sex", ("select", [("M", "Male"), ("F", "Female")]), "Used for BMR"),
    "age": ("Age", "int", ""),
    "weight_kg": ("Weight", "weight", ""),
    "height_cm": ("Height", "height", ""),
    "sports": ("Your disciplines", "sports", "What counts in your overall rank. Also shapes the log, zones, tests and plan when you have no race"),
    "ftp": ("FTP", "float", "W · 95% of a 20-min all-out"),
    "lthr": ("Lactate threshold HR", "float", "bpm · unknown? ~89% of max HR"),
    "max_hr": ("Max HR", "float", "bpm"),
    "rest_hr": ("Resting HR", "float", "bpm"),
    "vo2max": (
        "Watch VO2max", "float", "ml/kg/min · optional; Apple Health keeps it current. Unlocks your mental factor"
    ),
    "hr_model": (
        "Heart-rate zone model",
        (
            "select",
            [("lthr", "Lactate threshold (Friel)"), ("max", "% of max HR"), ("hrr", "Heart-rate reserve (Karvonen)")],
        ),
        "",
    ),
    "run_thr_pace": ("Run threshold pace", "pace", "Pace you could hold ~1 hour (m:ss)"),
    "css": ("Swim CSS pace", "swim", "Critical swim speed (m:ss)"),
    "recent_race_km": ("Recent run race distance", "dist", "0 = none; anchors run predictions"),
    "recent_race_s": ("Recent run race time", "time", "h:mm:ss"),
    "cda": ("Bike CdA", "float", "m² · 0.25 aero bars – 0.35 hoods"),
    "crr": ("Tyre rolling resistance", "float", "Crr · 0.003 race tyres – 0.008 gravel"),
    "bike_kg": ("Bike + kit weight", "weight", ""),
    "plan_start": ("Plan start", "date", ""),
    "weekly_hours": ("Current weekly hours", "float", "h"),
    "peak_hours": ("Peak weekly hours", "float", "h"),
    "days_per_week": ("Training days per week", ("select", [(n, str(n)) for n in range(1, 8)]), ""),
    "long_day": ("Long-session day", ("select", list(enumerate(DOW))), ""),
    "recovery_every": ("Recovery week every", "float", "weeks · 0 = never"),
    "recovery_cut": ("Recovery week volume cut", "float", "% less than the week before"),
    "ramp_style": (
        "How the weekly hours climb",
        ("select", [("linear", "Steadily"), ("stepped", "In steps, every 3 weeks"), ("late", "Slow, then steep")]),
        "",
    ),
    "taper_floor": ("Week before the race", "float", "% of peak hours"),
    "race_week_pct": ("Race week", "float", "% of peak hours"),
    "strength_min": ("Strength session length", "float", "minutes"),
    "plan_weeks": ("Plan length with no race", "float", "weeks"),
    "taper_weeks": (
        "Taper length",
        ("select", [(0, "Auto (by race length)")] + [(n, f"{n} week{'s' * (n > 1)}") for n in range(1, 7)]),
        "",
    ),
    "strength": ("Include strength sessions", "bool", ""),
    "goal": ("Body-comp goal", ("select", [("maintain", "Maintain"), ("lose", "Lose weight"), ("gain", "Gain")]), ""),
    "activity": (
        "Activity outside training",
        (
            "select",
            [
                ("sedentary", "Sedentary"),
                ("light", "Light (desk + walking)"),
                ("moderate", "Moderate (on feet)"),
                ("active", "Very active job"),
            ],
        ),
        "",
    ),
    "protein_gkg": ("Protein target", "float", "g/kg · 0 = auto (1.8, or 2.2 when losing)"),
    "gut_carbs": ("Trained gut carbs", "float", "g/h you can tolerate"),
    "gel_carbs": ("Carbs per gel", "float", "g · for gel counts"),
    "sweat_rate": ("Sweat rate", "vol", "per hour · use the sweat test"),
    "sweat_na": ("Sweat sodium", "float", "mg/L · typical 400–1500"),
    "caffeine_mg": ("Habitual daily caffeine", "float", "mg · a coffee is ~95 mg, an energy drink ~80 mg"),
    "caffeine_sensitivity": (
        "Caffeine sensitivity",
        ("select", [("low", "Low (well tolerated)"), ("normal", "Normal"), ("high", "High (gets jittery easily)")]),
        "Sets where in the 3–6 mg/kg range race-day dosing sits",
    ),
    "theme": ("Theme", ("select", [("system", "Match system"), ("light", "Light"), ("dark", "Dark")]), ""),
    "map_tiles": (
        "Street maps under routes",
        "bool",
        "Off draws the route alone. On fetches OpenStreetMap tiles, which tells them roughly where you train",
    ),
    "team_on": (
        "I train with a team or coach",
        "bool",
        "Practice days show your coach's session instead of the plan's",
    ),
    "team_days": ("Practice days", "weekdays", ""),
    "team_min": ("Typical practice length", "float", "minutes"),
    "team_label": ("What to call it", "str", "e.g. XC practice"),
    "team_sport": ("Practice sport", ("select", [(x, x) for x in LEG_SPORTS]), ""),
    "team_time": ("Practice start time", "clock", "For the weather on practice days"),
    "train_time": (
        "Usual training time",
        "clock",
        "For the weather on planned sessions and logged workouts without a start time",
    ),
    "wake_weekday": ("Wake-up on school/work days", "clock", "Bedtime counts back from this"),
    "wake_weekend": ("Wake-up on other days", "clock", ""),
    "school_days": ("School/work days", "weekdays", ""),
    "sleep_goal": ("Sleep goal", "float", "hours · 0 = auto (9 for teens, 8 for adults)"),
    "winddown": ("Wind-down reminder", "int", "minutes before bedtime"),
    "notify_bedtime": ("Bedtime reminder", "bool", ""),
    "notify_checkin": ("Morning check-in reminder", "bool", ""),
    "checkin_time": ("Check-in reminder time", "clock", ""),
    "notify_nudge": ("Evening nudge if things aren't done", "bool", "With one of your quotes"),
    "nudge_time": ("Nudge time", "clock", ""),
    "brief_min": (
        "Briefing before a scheduled session",
        "int",
        "minutes before you start · weather, what to wear, what to bring · 0 = off",
    ),
}

# set on Zones & tests, beside the zones they draw and the field tests that move them
THRESHOLD_KEYS = ["ftp", "lthr", "max_hr", "rest_hr", "vo2max", "hr_model", "run_thr_pace", "css", "recent_race_km",
                  "recent_race_s"]
NUTRITION_KEYS = ["goal", "activity", "protein_gkg", "gut_carbs", "gel_carbs", "sweat_rate", "sweat_na", "caffeine_mg",
                  "caffeine_sensitivity"]
PROFILE_SECTIONS = [
    ("Athlete", ["name", "units", "sex", "age", "weight_kg", "height_cm", "sports", "cda", "crr", "bike_kg"]),
]

CHECK_ITEMS = {
    "Swim": ["Wetsuit / swimskin", "Goggles x2 (clear + tinted)", "Swim cap", "Anti-chafe"],
    "Bike": [
        "Helmet",
        "Bike shoes",
        "Sunglasses",
        "Bottles filled",
        "Spare tube + CO2 + levers",
        "Bike checked, tyres pumped",
    ],
    "Run": ["Run shoes", "Visor / cap", "Socks", "Gels / flask"],
    "Row": ["Boat / erg settings checked"],
    "Ski": ["Skis waxed", "Poles", "Layers for conditions"],
    "Hike": ["Poles", "Headlamp", "Layers"],
    "Paddle": ["PFD", "Paddle", "Spray skirt"],
    "General": [
        "Race number + timing chip",
        "ID + phone",
        "Race nutrition packed",
        "Sunscreen / weather kit",
        "Breakfast prepped",
        "Alarm x2",
    ],
}

LEVELS = {  # rough starting points when the athlete doesn't know a number; field tests refine them
    "new": dict(
        label="New to endurance sport", sub="Under a year of regular training", wkg=2.0, thr=405, css=150, hours=(4, 7)
    ),
    "recreational": dict(
        label="Recreational", sub="Train most weeks, finish races comfortably", wkg=2.6, thr=330, css=125, hours=(6, 10)
    ),
    "experienced": dict(
        label="Experienced", sub="Structured training, several seasons", wkg=3.2, thr=285, css=105, hours=(8, 13)
    ),
    "competitive": dict(
        label="Competitive", sub="Age-group podiums or better", wkg=3.9, thr=250, css=90, hours=(11, 16)
    ),
}

P = dict(DEFAULTS)  # active profile, metric internally

# ---------------------------------------------------------------- units & formatting


def imp():
    return P.get("units") == "imperial"


def num(v):
    return f"{v:.2f}".rstrip("0").rstrip(".")


def hms(sec):
    sec = int(round(sec or 0))
    h, r = divmod(sec, 3600)
    m, s = divmod(r, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"


def parse_clock(s):
    t = 0.0
    for part in str(s).strip().split(":"):
        t = t * 60 + float(part or 0)
    return t


def parse_dur(s):
    """'1:30:00' / '45:00' clock, or a bare number = minutes."""
    s = str(s).strip()
    return parse_clock(s) if ":" in s else float(s or 0) * 60


def to_ui(kind, v):
    i = imp()
    if kind == "vol" and i:
        return f"{v * L_OZ:.0f}"
    if kind in LIN:
        v = v * LIN[kind][0] if i else v
        return num(v) if kind == "dist" else f"{v:.1f}".rstrip("0").rstrip(".")
    if kind == "temp":
        return f"{v * 9 / 5 + 32 if i else v:.0f}"
    if kind == "pace":
        return hms(v * KM_MI if i else v)
    if kind == "swim":
        return hms(v * YD if i else v)
    if kind == "time":
        return hms(v)
    if kind in ("float", "int"):
        return num(float(v))
    return str(v)


def from_ui(kind, s):
    s = str(s).strip()
    i = imp()
    if kind in LIN:
        v = float(s or 0)
        return v / LIN[kind][0] if i else v
    if kind == "temp":
        v = float(s)
        return (v - 32) * 5 / 9 if i else v
    if kind == "pace":
        v = parse_clock(s)
        return v / KM_MI if i else v
    if kind == "swim":
        v = parse_clock(s)
        return v / YD if i else v
    if kind == "time":
        return parse_dur(s)
    if kind == "int":
        return int(float(s))
    if kind == "float":
        return float(s or 0)
    if kind == "date":
        return dt.date.fromisoformat(s).isoformat()
    return s


def unit(kind):
    if kind in LIN:
        return LIN[kind][2 if imp() else 1]
    return {
        "temp": "°F" if imp() else "°C",
        "pace": "/mi" if imp() else "/km",
        "swim": "/100yd" if imp() else "/100m",
    }.get(kind, "")


def fd(kind, v):
    u = unit(kind)
    return to_ui(kind, v) + (u if kind in ("pace", "swim") else (" " + u if u else ""))


def speed_ui(kmh):
    return f"{kmh / KM_MI:.1f} mph" if imp() else f"{kmh:.1f} km/h"


def swim_dist_ui(km):
    return f"{km * 1000 / YD:.0f} yd" if imp() else f"{km * 1000:.0f} m"


def leg_dist_ui(sport, km):
    """Editable number: swims in m/yd, everything else km/mi."""
    if sport == "Swim":  # a 1500 m swim is "1640 yd" in yards, not 1640.42
        return num(round(km * 1000 / YD) if imp() else km * 1000)
    return num(km / KM_MI if imp() else km)


def leg_dist_from(sport, s):
    v = float(s or 0)
    return v * (YD if imp() else 1) / 1000 if sport == "Swim" else (v * KM_MI if imp() else v)


def leg_label(sport, km):
    return swim_dist_ui(km) if sport == "Swim" else fd("dist", km)


# ---------------------------------------------------------------- training science


def rpe_if(rpe):
    return 0.45 + 0.055 * max(1.0, min(10.0, rpe or 5))


def max_if(hours):
    """Highest intensity factor a session of this length is scored at. A safety net, not an estimate: 1.2 up to an
    hour, easing (log-linearly) to 0.85 at six hours and beyond. Stale or mistaken thresholds - an FTP of 90 W against
    a 160 W ride - otherwise score a whole-day ride as if every minute were a 1.2 effort. The ceiling sits well above
    what people actually hold: full-distance bike legs average IF ~0.67-0.75 (coaching pacing guides; TrainerRoad's
    medians ~0.70), Olympic-distance legs 0.80-0.88."""
    if hours <= 1:
        return 1.2
    return max(0.85, 1.2 - 0.35 * math.log(hours) / math.log(6))


def hr_load(p, avg_hr):
    """Load per hour at this heart rate, as a share of an hour at threshold: Banister's TRIMP (heart-rate reserve,
    weighted exponentially) over the same hour at LTHR. A straight ratio to LTHR scores a gentle hour far too high,
    because heart rate never falls to zero: 110 bpm against a threshold of 165 is a stroll, not two thirds of a race."""
    lo, hi, k = p["rest_hr"], p["max_hr"], 1.67 if _female(p) else 1.92
    if not lo < p["lthr"] < hi:
        return (avg_hr / p["lthr"]) ** 2
    trimp = lambda hr: max(0.0, (hr - lo) / (hi - lo)) * math.exp(k * max(0.0, (hr - lo) / (hi - lo)))
    return trimp(min(avg_hr, hi)) / trimp(p["lthr"])


def estimate_tss(p, sport, dur_s, dist_km=0, rpe=None, avg_hr=None, avg_w=None):
    """Power > pace > HR > RPE, the usual TrainingPeaks-style hierarchy. `avg_w` is normalised power when the ride
    has it (see normalised), and `dist_km` the flat-ground equivalent when the run has a profile (see graded_km)."""
    h = (dur_s or 0) / 3600
    if h <= 0:
        return 0.0
    IF = None
    if sport in ("Bike", "Brick") and avg_w and p["ftp"]:
        IF = avg_w / p["ftp"]
    elif sport == "Run" and dist_km and p["run_thr_pace"]:
        IF = p["run_thr_pace"] / (dur_s / dist_km)
    elif sport == "Swim" and dist_km and p["css"]:
        ratio = p["css"] / (dur_s / (dist_km * 10))
        return round(h * min(ratio, max_if(h)) ** 3 * 100, 1)
    if IF is None and avg_hr and p["lthr"]:
        IF = math.sqrt(hr_load(p, avg_hr))
    if IF is None:
        IF = rpe_if(rpe)
    tss = h * min(IF, max_if(h)) ** 2 * 100
    return round(tss * (0.5 if sport in ("Strength", "Mobility") else 1), 1)


def segments(track, key=None):
    """(seconds, metres, mean of `key`, metres climbed) between consecutive points of a stored track, moving only:
    a stop is a gap in the training, not slow running."""
    out = []
    for a, b in zip(track or [], (track or [])[1:]):
        dt_, dd = b["t_s"] - a["t_s"], (b.get("dist_m") or 0) - (a.get("dist_m") or 0)
        if dt_ <= 0 or dt_ > 300 or dd < 0:
            continue
        v = None if key is None or a.get(key) is None or b.get(key) is None else (a[key] + b[key]) / 2
        if key == "w" and v is not None:
            v = b["w"]  # a stored point's power is the mean of the stretch that ends at it
        up = b["ele_m"] - a["ele_m"] if a.get("ele_m") is not None and b.get("ele_m") is not None else 0.0
        out.append((dt_, dd, v, up))
    return out


def coarse(seg, secs):
    """Segments merged until each lasts at least `secs`. A track may be stored every second or every half minute, and one
    second of GPS or power is mostly noise."""
    out, t, d, u, tv, have = [], 0.0, 0.0, 0.0, 0.0, 0.0
    for dt_, dd, v, up in seg:
        t, d, u = t + dt_, d + dd, u + up
        if v is not None:
            tv, have = tv + v * dt_, have + dt_
        if t >= secs:
            out.append((t, d, tv / have if have else None, u))
            t = d = u = tv = have = 0.0
    return out


def guessed(track):
    """Whether a track's power stream is the app's own estimate (ride_power) rather than a meter's."""
    return bool(track) and bool(track[0].get("est"))


def mark_guess(track):
    """Flag a track's power as the app's own. The flag goes in ahead of the power, where ride_power leaves it when it
    works the ride out again: a device on an older version would otherwise see a changed row and send it back, forever."""
    w = track[0].pop("w", None)
    track[0]["est"] = 1
    track[0]["w"] = w


def normalised(track):
    """Normalised power of a stored ride: the fourth-power mean of 30 s averages, which is what makes 5 x 4 min hard
    cost more than the same average ridden steadily. None unless nearly all of it has a reading, and none from an
    estimated stream, where GPS noise would pass for surges."""
    if guessed(track):
        return None
    seg = segments(track, "w")
    if sum(x[0] for x in seg if x[2] is not None) < 0.8 * sum(x[0] for x in seg):
        return None
    have = [(t, v) for t, _, v, _ in coarse(seg, 30) if v is not None]
    if len(have) < 10:
        return None
    return (sum(t * v**4 for t, v in have) / sum(t for t, _ in have)) ** 0.25


def graded_km(track, dist_km):
    """The flat distance a hilly run was worth, from the energy cost of running on a slope (Minetti et al. 2002,
    J Appl Physiol 93:1039). Grades are taken over ~200 m so altimeter noise doesn't read as hills."""
    seg = [x for x in segments(track) if x[1] > 0]
    if len(seg) < 10 or not dist_km:
        return dist_km
    cost = lambda i: ((((155.4 * i - 30.4) * i - 43.3) * i + 46.3) * i + 19.5) * i + 3.6
    flat = real = dd = up = 0.0
    for _, d, _, u in seg:
        dd, up = dd + d, up + u
        if dd >= 200:
            flat, real, dd, up = flat + dd * cost(max(-0.3, min(0.3, up / dd))) / 3.6, real + dd, 0.0, 0.0
    if real < 0.5 * sum(x[1] for x in seg):
        return dist_km
    return dist_km * max(0.95, min(1.5, flat / real))


def score_workout(p, sport, dur_s, dist_km=0, rpe=None, avg_hr=None, avg_w=None, track=None, np_w=None):
    """(TSS, normalised power) for a workout, using its recorded track where there is one. Every path that stores a
    workout scores it here, so the same session is worth the same however it arrived."""
    if sport in ("Bike", "Brick"):
        np_w = np_w or normalised(track)
    elif sport == "Run" and track:
        dist_km = graded_km(track, dist_km)
    return estimate_tss(p, sport, dur_s, dist_km, rpe, avg_hr, np_w or avg_w), np_w


def estimate_kcal(p, sport, dur_s, dist_km=0, avg_w=None, tss=0):
    h = (dur_s or 0) / 3600
    if h <= 0:
        return 0.0
    if sport == "Bike" and (avg_w or tss):  # kJ of work ~ kcal burned at ~24% efficiency
        return round((avg_w or p["ftp"] * math.sqrt(tss / (h * 100))) * dur_s / 1000)
    if sport == "Run" and (dist_km or tss):  # a planned run has no distance yet: its load says how fast it will be
        km = dist_km or dur_s / p["run_thr_pace"] * math.sqrt(tss / (h * 100))
        return round(1.0 * p["weight_kg"] * km)
    IF = math.sqrt(tss / (h * 100)) if tss else 0.7
    return round(MET.get(sport, 6) * (IF / 0.72) * p["weight_kg"] * h)


# ---- how hard a session was, judged in its own sport
# Intensity factors are not comparable between sports: a runner's easy pace is ~80% of threshold speed, a rider's
# easy hour ~65% of threshold power, a swimmer's ~90% of CSS. One cut-off for all three called every easy run a
# moderate session and every endurance swim a hard one. These edges are the ones zones() shows the athlete.
BAND_EDGE = {"Bike": (0.76, 0.91), "Brick": (0.76, 0.91), "Run": (0.88, 0.945), "Swim": (0.95, 0.975)}
EASY_RATIO = {"Bike": 0.66, "Brick": 0.66, "Run": 0.81, "Swim": 0.90}  # the middle of easy, as a share of threshold
FADE = {"Bike": 0.16, "Brick": 0.16, "Run": 0.06, "Swim": 0.05}  # how the best holdable ratio falls with hours


def ratio_of(sport, dur_s, tss):
    """A session's output as a share of threshold, read back from its load. Uses the thresholds of the day it was
    logged, which is why it starts from the stored load rather than from pace against today's settings."""
    h = (dur_s or 0) / 3600
    if h < 0.05 or not tss:
        return None
    x = tss / h / 100
    return x ** (1 / 3) if sport == "Swim" else x**0.5


def effort_of(sport, dur_s, tss):
    """The same thing on one scale for every sport: 0.65 is easy, 1.0 is threshold."""
    r, easy = ratio_of(sport, dur_s, tss), EASY_RATIO.get(sport, 0.68)
    if r is None:
        return 0.65
    return max(0.5, min(1.25, 0.65 + 0.35 * (r - easy) / (1 - easy)))


def track_bands(p, sport, track):
    """[easy, moderate, hard] seconds from a track: power for a ride, graded pace for a run, else heart rate."""
    lo, hi = BAND_EDGE.get(sport, (0.76, 0.86))
    key = "w" if sport in ("Bike", "Brick") else None
    if key and guessed(track) and any(q.get("hr") for q in track):
        key = "hr"  # a heart rate that was measured beats a power that was worked out
    seg = coarse(segments(track, key or "hr"), 20)
    if len(seg) < 15:
        return None
    if key == "w":
        val = [(t, v / p["ftp"]) for t, _, v, _ in seg if v is not None] if p["ftp"] else []
    elif sport == "Run":
        # ponytail: 1 s of grade cost per metre climbed; graded_km has the full curve, this only sorts points into bands
        val = [(t, p["run_thr_pace"] * (d / 1000) / max(1.0, t - max(0.0, u))) for t, d, _, u in seg if d > 0]
    else:
        val = []
    if sum(t for t, _ in val) < 0.7 * sum(x[0] for x in seg):
        lo, hi = (0.90, 0.95) if sport != "Bike" else (0.90, 0.94)
        val = [(t, v / p["lthr"]) for t, _, v, _ in coarse(segments(track, "hr"), 20) if v is not None]
        if len(val) < 15:
            return None
    out = [0.0, 0.0, 0.0]
    for t, r in val:
        out[0 if r < lo else 1 if r < hi else 2] += t
    return [round(x) for x in out]


def bands_of(w):
    """[easy, moderate, hard] seconds of a logged workout: what was measured when it was saved, else judged from its
    average, with a rating of 7+ taken as proof that the average is hiding intervals."""
    keys = w.keys()
    if "bands" in keys and w["bands"]:
        return json.loads(w["bands"])
    dur, rpe = w["dur_s"] or 0, (w["rpe"] if "rpe" in keys else None) or 0
    r = ratio_of(w["sport"], dur, w["tss"])
    lo, hi = BAND_EDGE.get(w["sport"], (0.76, 0.86))
    if r is None or r < lo:
        return [dur * 0.65, 0, dur * 0.35] if rpe >= 7 else [dur, 0, 0]
    return [0, 0, dur] if r >= hi else [dur * 0.65, 0, dur * 0.35] if rpe >= 7 else [0, dur, 0]


def was_hard(w):
    """Whether a logged workout was a hard one: real time at intensity, or an effort close to the most that can be
    held for that long (three hours at tempo is a hard day even though no minute of it was)."""
    if w["sport"] in ("Rest", "Mobility", "Strength") or (w["tss"] or 0) < 35:
        return False
    h, r = (w["dur_s"] or 0) / 3600, ratio_of(w["sport"], w["dur_s"], w["tss"])
    if bands_of(w)[2] >= min(600, 0.15 * (w["dur_s"] or 0)):
        return True
    if not r or h < 1:
        return False
    # how far up from easy towards the most that can be held for this long; the gap itself is wide on a bike and
    # narrow in the water, so it is the share of it that says how hard this was
    easy, most = EASY_RATIO.get(w["sport"], 0.68), h ** -FADE.get(w["sport"], 0.12)
    return r - easy >= 0.58 * max(0.02, most - easy)


def pmc(daily, start, end, ctl=0.0, atl=0.0):
    """Performance Management Chart: CTL (42d), ATL (7d), TSB = CTL - ATL."""
    out, d = [], start
    while d <= end:
        t = daily.get(d, 0.0)
        ctl += (t - ctl) / 42
        atl += (t - atl) / 7
        out.append((d, ctl, atl, ctl - atl))
        d += ONE
    return out


SEED_TSS_H = 55  # an ordinary mixed training hour, for turning "I train 7 hours a week" into a load


def load_history(rows, p, today=None):
    """(first day on record, load a day before it, {day: TSS}). Nobody starts training the day they install an app.
    Without this, fitness climbs from zero for six weeks, and an athlete's ordinary first week reads as four times
    their usual load. The days before the log are taken to look like its first four weeks once there are that many,
    and until then like the weekly hours given at setup."""
    today, daily = today or dt.date.today(), {}
    for w in rows:
        d = dt.date.fromisoformat(w["date"])
        daily[d] = daily.get(d, 0.0) + (w["tss"] or 0)
    told = float(p.get("weekly_hours") or 0) * SEED_TSS_H / 7 if p.get("setup_done") else 0.0
    try:
        began = dt.date.fromisoformat(p.get("plan_start") or "")
    except ValueError:
        began = today
    first = min([*daily, min(began, today)])
    if not daily:
        return first, told, daily
    span = max(1, min(28, (today - first).days + 1))
    seen = sum(daily.get(first + ONE * i, 0.0) for i in range(span)) / span
    return first, seen * span / 28 + told * (1 - span / 28), daily


def load_series(rows, p, today=None):
    """pmc() over the whole log, starting from the load the athlete arrived with."""
    today = today or dt.date.today()
    first, seed, daily = load_history(rows, p, today)
    start = min(first, today - dt.timedelta(days=120))
    d = start
    while d < first:
        daily[d] = seed
        d += ONE
    return pmc(daily, start, today, seed, seed)


def form_label(tsb):
    if tsb > 25:
        return "Very fresh - fitness fading if this lasts"
    if tsb > 5:
        return "Fresh - race ready"
    if tsb > -10:
        return "Neutral - maintaining"
    if tsb > -30:
        return "Productive training load"
    return "Overreaching risk - back off"


def bike_speed(watts, mass, cda, crr=0.004, rho=1.2, eff=0.975):
    """Flat-road steady-state speed (m/s): eff*P = Crr*m*g*v + 0.5*rho*CdA*v^3."""
    lo, hi = 0.1, 30.0
    for _ in range(60):
        v = (lo + hi) / 2
        if crr * mass * 9.81 * v + 0.5 * rho * cda * v**3 > eff * watts:
            hi = v
        else:
            lo = v
    return lo


G = 9.80665
WIND_AT_RIDER = 0.6  # 10 m forecast wind -> ~1 m rider height: log wind profile over open country (z0 ~3 cm)


def air_density(alt_m=0.0, temp_c=15.0, dew_c=None):
    """kg/m^3 from altitude (standard-atmosphere pressure), temperature and humidity (dew point -> vapour
    pressure, Magnus). Humid air is lighter: water vapour (18 g/mol) displaces nitrogen and oxygen (~29)."""
    pres = 101325 * (1 - 2.25577e-5 * max(-400.0, alt_m)) ** 5.25588
    t = temp_c + 273.15
    pv = 0.0 if dew_c is None else 610.78 * 10 ** (7.5 * dew_c / (dew_c + 237.3))
    return (pres - pv) / (287.058 * t) + pv / (461.495 * t)


def ride_power(p, w, shape=False):
    """Estimated average power for an outdoor ride with no power meter, or None.

    Forward physics on every stretch of the stored GPS track: rolling resistance, gravity on the grade,
    aerodynamic drag and the change in kinetic energy, over drivetrain efficiency. A stretch whose sum goes
    negative is coasting or braking, so it counts as 0 W rather than paying back the climbs. Air density
    comes from the track's altitude and the temperature and dew point stamped on the ride. Wind speed is
    known but not its direction relative to each stretch, so drag uses the heading-averaged airspeed:
    the mean of (v + w cos phi)^2 over all headings is v^2 + w^2/2, which is what a loop ridden in every
    direction pays. Without a track, it falls back to steady speed on the flat, which misses the climbing.
    With one, every track point also gets its stretch's power in "w", the slot a power meter fills, returned
    as `track` so peaks and the power curve read it like any other ride. `shape` estimates a ride that has a
    metered average anyway, for the stream it is missing.
    """
    dur, dist = w["dur_s"] or 0, w["dist_km"] or 0
    if w["sport"] != "Bike" or w["indoor"] or (w["avg_w"] and not w["est_w"] and not shape) or dur <= 0 or dist <= 0:
        return None
    mass, cda, crr, eff = p["weight_kg"] + p["bike_kg"], p["cda"], p["crr"], 0.976
    wind = (w["wx_wind"] or 0) / 3.6 * WIND_AT_RIDER
    temp = w["wx_temp"] if w["wx_temp"] is not None else 15.0
    track = workout_track(w) or []
    every = [q for q in track if q.get("dist_m") is not None and q.get("t_s") is not None]
    pts = every[:1]
    for q in every[1:]:  # 1 s GPS speed jitter differentiates into phantom sprints: estimate over >= EST_STEP_S steps
        if q["t_s"] - pts[-1]["t_s"] >= EST_STEP_S or q is every[-1]:
            pts.append(q)
    eles = [q["ele_m"] for q in pts if q.get("ele_m") is not None]
    rho = air_density(sum(eles) / len(eles) if eles else 0.0, temp, w["wx_dew"])
    drag = lambda v: 0.5 * rho * cda * (v * v + wind * wind / 2) * v
    if len(pts) < 10:
        v = dist * 1000 / dur
        parts = dict(roll=crr * mass * G * v, aero=drag(v), climb=0.0, accel=0.0)
        basis, track = "average speed on the flat (no GPS track)", None
    else:
        if len(eles) == len(pts):  # a 3-point moving average: GPS altitude jitter otherwise reads as climbing
            sm = [sum(eles[max(0, i - 1) : i + 2]) / len(eles[max(0, i - 1) : i + 2]) for i in range(len(eles))]
        else:
            sm = [0.0] * len(pts)
        parts, moving, v0 = dict(roll=0.0, aero=0.0, climb=0.0, accel=0.0), 0.0, None
        for q in track:
            q.pop("w", None)
        pts[0]["w"] = 0
        for a, b, ea, eb in zip(pts, pts[1:], sm, sm[1:]):
            t, d = b["t_s"] - a["t_s"], b["dist_m"] - a["dist_m"]
            b["w"] = 0
            if t <= 0 or d / t < 1.0:  # stopped or auto-paused: not moving time
                v0 = None
                continue
            v = d / t
            th = math.atan(max(-0.25, min(0.25, (eb - ea) / d)))
            f = dict(
                roll=crr * mass * G * math.cos(th) * v,
                aero=drag(v),
                climb=mass * G * math.sin(th) * v,
                accel=0.5 * mass * (v * v - v0 * v0) / t if v0 is not None else 0.0,
            )
            if sum(f.values()) > 0:
                b["w"] = round(sum(f.values()) / eff)
                for k in parts:
                    parts[k] += f[k] * t
            moving, v0 = moving + t, v
        nxt = None
        for q in reversed(every):  # a skipped fix carries the mean of the step it falls in
            nxt = q["w"] if "w" in q else nxt
            q["w"] = nxt
        if moving < 60:
            return None
        parts = {k: x / moving for k, x in parts.items()}
        basis = "GPS track" + ("" if eles else " (no elevation, so no climbing)")
    watts = sum(parts.values()) / eff
    if watts <= 0:
        return None
    return dict(watts=round(watts), rho=round(rho, 3), wind_kmh=round((w["wx_wind"] or 0)), basis=basis,
                parts={k: round(x / eff) for k, x in parts.items()}, track=track)


def riegel(d1, t1, d2, k=1.06):
    t = t1 * (d2 / d1) ** k
    if d2 > 42.195:  # ponytail: Riegel is optimistic past the marathon; mild extra decay until an ultra model is needed
        t *= (d2 / 42.195) ** 0.08
    return t


_CURVE = [1.06]  # the athlete's own Riegel exponent: how fast their pace falls as races get longer
_RUN_WEEK = [0.0]  # recent weekly running (km, with some credit for riding), or 0 when the log is too young to say
_ANCHOR_WHEN = {}  # (km, secs) -> (date, what it was), for telling the athlete where a prediction comes from

# How much slower than Riegel a marathon comes out, by weekly running. Riegel holds up to the half, but is at least ten
# minutes too fast at the marathon for half of recreational runners, and weekly mileage is what separates them (Vickers
# & Vertosick 2016, BMC Sports Sci Med Rehabil 8:26; their median runner did 48 km a week).
# ponytail: the shape is calibrated to that finding by hand, it is not their published equation.
DURABILITY = [(0, 0.13), (20, 0.105), (35, 0.08), (50, 0.06), (70, 0.04), (90, 0.025), (120, 0.01), (160, 0.0)]


def durability(km, week_km):
    """The extra fade beyond Riegel at `km`: nothing up to a half marathon, all of it by the marathon."""
    if km <= 21.1:
        return 0.0
    full = interp(DURABILITY, max(0.0, min(160.0, week_km or 45.0)))
    return full * min(1.0, math.log(km / 21.1) / math.log(2))


def run_time(d1, t1, km):
    """What an effort of `t1` over `d1` is worth at `km` for this athlete: their own endurance curve, and beyond the
    half marathon the mileage they have behind them."""
    return riegel(d1, t1, km, _CURVE[0]) * (1 + durability(km, _RUN_WEEK[0])) / (1 + durability(d1, _RUN_WEEK[0]))


def endurance_curve(anchors):
    """The Riegel exponent an athlete's own efforts trace, pulled toward the usual 1.06 when there is little to go on.
    1.04 is a diesel, 1.10 is all speed. ponytail: efforts months apart in fitness are fitted as if from one day."""
    pts = [(math.log(d), math.log(t)) for d, t in anchors if d <= 21.2]
    if len(pts) < 2:
        return 1.06
    n, mx, my = len(pts), sum(x for x, _ in pts) / len(pts), sum(y for _, y in pts) / len(pts)
    sxx = sum((x - mx) ** 2 for x, _ in pts)
    k = sum((x - mx) * (y - my) for x, y in pts) / sxx if sxx > 0.1 else 1.06
    trust = min(0.75, sxx / (sxx + 1.2) * (1 if n > 2 else 0.8))  # a mile and a half say more than a 5K and a 10K
    return max(1.03, min(1.13, 1.06 + (k - 1.06) * trust))


def run_week_km(rows, today=None):
    """Average weekly running over the last eight weeks, with 4 km of credit per hour on the bike: riding builds the
    engine a long run needs, if not the legs. 0 until there are three weeks to average."""
    today = today or dt.date.today()
    ages = [((today - dt.date.fromisoformat(w["date"])).days, w) for w in rows]
    span = min(56, max((a for a, _ in ages), default=0) + 1)
    if span < 21:
        return 0.0
    km = sum(
        (w["dist_km"] or 0) if w["sport"] == "Run" else (w["dur_s"] or 0) / 900
        for a, w in ages if 0 <= a < 56 and w["sport"] in ("Run", "Bike", "Brick")
    )
    return km / span * 7


_RUN_ANCHORS = []  # (km, secs): the best logged run at each standard distance in the last year
_ANCHOR_CTL = {}  # (km, secs) -> CTL on the day that effort was run, so it can be rescaled to today's fitness
_ANCHOR_TSB = {}  # (km, secs) -> form (TSB) on the morning of that effort: a race run tired undersells the athlete
FORM_GAIN = 0.001  # ponytail: linear, 0.1% per point of form, capped at 30 points (~3%, about what a taper buys)
_FTP_FLOOR = [0.0]  # best FTP the last 8 weeks of rides prove, or 0: a ride average can only understate FTP


def best_run_anchors(found):
    """The fastest dated run effort per standard distance within a year. Older ones say little about today, and the
    profile's benchmark race (undated) is only a fallback for someone with nothing recent logged. Only real efforts
    count: with none at a distance, the other distances and threshold pace say more than an easy run does."""
    cutoff = (dt.date.today() - dt.timedelta(days=365)).isoformat()
    out = []
    for sport, key, _, km in RECORD_EVENTS:
        recent = [h[0] for h in real_efforts(found.get((sport, key), [])) if h[1] and h[1] >= cutoff]
        if sport == "Run" and recent:
            out.append((km, min(recent)))
    return out


def anchor_ctls(found, rows, p=None):
    """(CTL on the day, TSB that morning) of each run anchor, off the same fitness chart the athlete sees."""
    if not rows:
        return {}
    first = min(dt.date.fromisoformat(w["date"]) for w in rows)
    cutoff = (dt.date.today() - dt.timedelta(days=365)).isoformat()
    series = {d: (c, t) for d, c, _, t in load_series(rows, p or P)}
    out = {}
    for sport, key, _, km in RECORD_EVENTS:
        recent = [(h[0], h[1]) for h in real_efforts(found.get((sport, key), [])) if h[1] and h[1] >= cutoff]
        if sport == "Run" and recent:
            secs, date = min(recent)
            day = dt.date.fromisoformat(date)
            if (day - first).days >= 14 and day in series:
                out[(km, secs)] = (series[day][0], series.get(day - ONE, series[day])[1])
    return out


def real_efforts(hits):
    """The ones raced or run hard over that very distance. Nobody's 10K is the time they jogged one in."""
    return [h for h in hits if len(h) < 6 or h[4] and h[5]]


def recent_ftp_floor(rows):
    """FTP the recent rides prove: 95% of a 20-60 min ride's average (the 20-minute test rule), the average itself
    from an hour up. Only ever a floor, since a ride average sits below the best effort inside it."""
    cutoff = (dt.date.today() - dt.timedelta(days=56)).isoformat()
    best = 0.0
    for w in rows:
        if SPORT_FAMILY.get(w["sport"], w["sport"]) != "Bike" or w["date"] < cutoff:
            continue
        if "est_w" in w.keys() and w["est_w"] is not None:
            continue  # worked out from speed and hills: drafting or a tailwind would read as fitness
        if w["avg_w"] and w["dur_s"] >= 1200:
            # an hour's normalised power is about FTP; under an hour it flatters intervals, so the plain average stands
            long = w["dur_s"] >= 3600
            watts = (w["np_w"] if "np_w" in w.keys() and w["np_w"] else w["avg_w"]) if long else w["avg_w"]
            best = max(best, watts * (1.0 if long else 0.95))
    return best


def eff_ftp(p):
    """The FTP predictions use: the stored one, lifted to what recent rides prove. A profile whose FTP was changed
    (a what-if, a test preview) is taken at its word."""
    return max(p["ftp"], _FTP_FLOOR[0]) if p["ftp"] == P["ftp"] else p["ftp"]


def run_anchor(p, km=None):
    """The one (distance, time) that says most about a run of `km`: your best recent effort nearest that distance,
    else the profile's recent race, else threshold pace as a one-hour effort."""
    if _RUN_ANCHORS and not p.get("_no_anchor"):
        return min(_RUN_ANCHORS, key=lambda a: (abs(math.log((km or 10.0) / a[0])), a[1]))
    if p["recent_race_km"] > 0 and p["recent_race_s"] > 0:
        return p["recent_race_km"], p["recent_race_s"]
    return 3600 / p["run_thr_pace"], 3600.0  # threshold pace ~ 1 h race pace


def fitness_shift(anchor, ctl, tsb):
    """What an effort's time would be with today's (or race day's) legs, as a factor: fitter is faster, and fresher is
    faster too, which is what a taper is for. Freshness from stopping is not a taper, so its credit fades as fitness
    falls away from what it was."""
    c0, t0 = _ANCHOR_CTL.get(anchor), _ANCHOR_TSB.get(anchor)
    if c0 is None:
        return 1.0
    f = max(0.90, min(1.12, 1 - 0.12 * (ctl - c0) / max(c0, 20)))
    if tsb is not None and t0 is not None:
        up = max(-30, min(30, tsb - t0))
        f *= 1 - FORM_GAIN * (up * max(0.0, min(1.0, (ctl / max(c0, 5) - 0.6) / 0.35)) if up > 0 else up)
    return f


def run_estimate(p, km, ctl, tsb=None):
    """(seconds, [(weight, anchor)]) for a run of `km` on fresh legs. Every real effort of the last year has a say, each
    carried to this distance along the athlete's own endurance curve and to the fitness of the day. Nearer distances and
    newer efforts count for more, and so do better ones: a slow race can be a bad day, a fast one can't be a fluke of
    much. No single result decides, so one hot 10K or one fast mile can't run away with the prediction."""
    if not _RUN_ANCHORS or p.get("_no_anchor"):
        a = run_anchor(p, km)
        return run_time(*a, km), [(1.0, a)]
    got = [(run_time(*a, km) * fitness_shift(a, ctl, tsb), a) for a in _RUN_ANCHORS]
    best, votes = min(t for t, _ in got), []
    for t, a in got:
        when = _ANCHOR_WHEN.get(a)
        days = (dt.date.today() - dt.date.fromisoformat(when[0])).days if when else 60
        votes.append((math.exp(-abs(math.log(km / a[0])) / 0.5 - days / 240 - (t / best - 1) / 0.15), t, a))
    total = sum(w for w, *_ in votes)
    return sum(w * t for w, t, _ in votes) / total, sorted(((w / total, a) for w, _, a in votes), reverse=True)


def run_spread(p, km, anchor):
    """How far off a run prediction could be, as a share: a race at that distance last month pins it down, a mile
    from a year ago says little about a marathon."""
    d1, _ = anchor
    when = _ANCHOR_WHEN.get(anchor)
    known = bool(when) and not p.get("_no_anchor")
    months = (dt.date.today() - dt.date.fromisoformat(when[0])).days / 30 if known else 0
    blind = 0.015 if km > 30 and d1 < 20 else 0.0
    return min(0.12, 0.018 + 0.018 * abs(math.log(km / d1)) + 0.002 * min(8, months) + blind + (0 if known else 0.02))


YARD_KM = 6.7056  # a backyard-ultra yard: 4.1667 mi (100 mi / 24), started every hour on the hour
BYU_PRESET = "Backyard ultra"
BYU_WORDS = re.compile(r"backyard ultra|\bbyu\b|last (?:wo)?(?:man|person|one) standing", re.I)  # old races only
BYU_NIGHT = (19, 7)  # the night when there's no home location to work sunset out from


def sun_times(day, lat, lon):
    """Local sunrise and sunset on `day` in minutes after midnight (NOAA's solar equations), or None when the sun
    doesn't rise or set. Clock times are in this device's time zone, the one race start times are typed in."""
    g = 2 * math.pi / 365 * (day.timetuple().tm_yday - 1)
    eq = 229.18 * (0.000075 + 0.001868 * math.cos(g) - 0.032077 * math.sin(g) - 0.014615 * math.cos(2 * g)
                   - 0.040849 * math.sin(2 * g))
    de = (0.006918 - 0.399912 * math.cos(g) + 0.070257 * math.sin(g) - 0.006758 * math.cos(2 * g)
          + 0.000907 * math.sin(2 * g) - 0.002697 * math.cos(3 * g) + 0.00148 * math.sin(3 * g))
    la = math.radians(lat)
    x = math.cos(math.radians(90.833)) / (math.cos(la) * math.cos(de)) - math.tan(la) * math.tan(de)
    if abs(x) > 1:
        return None
    ha = math.degrees(math.acos(x))
    tz = dt.datetime.combine(day, dt.time(12)).astimezone().utcoffset().total_seconds() / 60
    return 720 - 4 * (lon + ha) - eq + tz, 720 - 4 * (lon - ha) - eq + tz


def byu_yards(race):
    """Yards targeted in a backyard ultra (a run-only race with the Backyard ultra preset), else None.
    The race's distance is the target: yards x 4.17 mi."""
    legs = race.get("legs") or []
    if race.get("preset") != BYU_PRESET or not legs or any(leg["sport"] != "Run" for leg in legs):
        return None
    return max(1, round(sum(leg["km"] for leg in legs) / YARD_KM))


def byu_plan(p, race, cont_s, yards):
    """A backyard ultra yard by yard. `cont_s` is one yard's share of running the whole distance steadily (the normal
    prediction); yards go a quarter slower than that, 45-54 min, so every hour leaves a real break, and 3 min slower
    in the dark. A yard is dark if any of it runs after sunset or before sunrise at home. Caffeine waits for the night
    and stays under caffeine_cap() per 24 yards: a dose every third night yard."""
    run = min(54 * 60, max(45 * 60, cont_s * 1.25))
    night_run = min(56 * 60, run + 180)
    try:
        h0, m0 = clock(race.get("start") or "07:00")
    except ValueError:
        h0, m0 = 7, 0
    try:
        day0 = dt.date.fromisoformat(race["date"])
    except (KeyError, TypeError, ValueError):
        day0 = None
    sun = {}

    def dark(k):
        mins = h0 * 60 + m0 + (k - 1) * 60
        m = mins % 1440
        if day0 and p.get("home_place"):  # ponytail: home's sun; a race far from home would need its own location
            day = day0 + dt.timedelta(days=mins // 1440)
            if day not in sun:
                sun[day] = sun_times(day, p["home_lat"], p["home_lon"])
            if sun[day]:
                return m < sun[day][0] or m + run / 60 > sun[day][1]
        return m // 60 >= BYU_NIGHT[0] or m // 60 < BYU_NIGHT[1]

    carbs = min(90, max(45, p["gut_carbs"]))
    fluid = min(p["sweat_rate"] * 0.6 * (1.25 if race.get("temp_c", 18) >= 24 else 1), 1.0)  # easy pace sweats less
    dose = max(25, min(100, round(1.5 * p["weight_kg"] / 25) * 25))
    cap = caffeine_cap(p)
    # The first dose comes 3 h into the dark. When the cap allows only a dose or two, they wait until they can cover
    # the pre-dawn low, which is where sleep loss bites hardest.
    first = max(3, sum(map(dark, range(1, 25))) - 6 - 3 * (int(cap // dose) - 1))
    rows, left, since, need, was_night, caf_total = [], cap, 0, first, None, 0
    for k in range(1, yards + 1):
        mins = h0 * 60 + m0 + (k - 1) * 60
        night = dark(k)
        if (k - 1) % 24 == 0:
            left = cap
        if night and was_night is False:
            since, need = 0, first
        r, cf = night_run if night else run, 0
        if night and since >= need and left >= dose:
            cf, left, since, need = dose, left - dose, 0, 3
            caf_total += cf
        since += night  # only night yards count towards the next dose
        note = []
        if k == 1:
            note.append(f"Easy from the bell: back in ~{hms(run)}, then sit, eat and drink.")
        if night and was_night is False:
            note.append("First night yard: headlamp, spare battery and a warm layer on before the bell.")
        if not night and was_night:
            note.append("Sunrise yard: breakfast in the corral. The low point usually comes just before this.")
        if k % 4 == 0:
            note.append("Feet: dry socks, lube, tape hot spots.")
        if k % 6 == 0:
            note.append("Real food: soup, potatoes, a sandwich.")
        if cf:
            note.append(f"Caffeine {cf} mg with this break.")
        was_night = night
        rows.append(dict(yard=k, clock="%02d:%02d" % (mins // 60 % 24, mins % 60), night=night, run=hms(r),
                         pace=fd("pace", r / YARD_KM), rest=hms(3600 - r), caffeine=cf, note=" ".join(note)))
    tight = cont_s * 1.25 > 54 * 60
    tips = [
        "The bell goes every hour on the hour. Be in the corral 2-3 min early, and never quit from the chair: start "
        "the next yard and decide out on the course.",
        f"Run each yard in about {hms(run)}" + (f" ({hms(night_run)} in the dark)" if night_run != run else "") +
        ". Finishing faster buys rest you won't use and costs legs you will.",
        f"Every break: ~{carbs:.0f} g carbs, {fd('vol', fluid)} fluid and ~{fluid * p['sweat_na']:.0f} mg sodium, "
        "then sit with your feet up.",
        "Lay out a corral box: mixed bottles, real food, headlamp and batteries, layers, foot kit, anti-chafe.",
        "No caffeine before the start, so it still works at 3 am.",
    ]
    if tight:
        tips.insert(0, f"At your current fitness a steady yard takes about {hms(cont_s)}, so breaks will be short. "
                       "Hike the climbs from yard 1 and build aerobic volume before race day.")
    return dict(
        yards=yards, dist=leg_label("Run", yards * YARD_KM), yard=leg_label("Run", YARD_KM), run_s=run,
        night_run_s=night_run, rest_s=3600 - run, run=hms(run), rest=hms(3600 - run), pace=fd("pace", run / YARD_KM),
        carbs=round(carbs), fluid=fd("vol", fluid), sodium=round(fluid * p["sweat_na"]), dose=dose,
        caffeine_mg=caf_total, tight=tight, tips=tips, rows=rows,
    )


def predict(p, race, ctl, tsb=None):
    """Leg-by-leg prediction for any race. Returns segments (legs + transitions) and a total, or total=None
    if a leg can't be modelled and the race has no goal time. `tsb` is form on the race morning: given, a run is
    also credited (or charged) for being fresher (or more tired) than when its benchmark effort was run.
    A backyard ultra has no finish time to predict: its total is the end of the last target yard, and `byu` the plan."""
    yards = byu_yards(race)
    if yards:
        cont = predict(p, dict(race, preset="Custom", name=""), ctl, tsb)
        plan = byu_plan(p, race, cont["total"] / yards, yards)
        total = yards * 3600 - plan["rest_s"]
        seg = dict(kind="leg", sport="Run", km=yards * YARD_KM, elev=sum(leg.get("elev", 0.0) for leg in race["legs"]),
                   secs=total, fresh=total, pace=plan["pace"], pace_s=plan["run_s"] / YARD_KM, detail="", IF=None)
        return dict(segs=[seg], total=total, modelled=True, lo=total, hi=total, byu=plan)
    legs = race["legs"]
    fit = max(-0.04, min(0.03, (ctl - 55) * 0.0012))  # fitter athletes hold a higher IF and fade less
    # ponytail: ~2% slower per 5°C above 15°C (half on the bike); swap for a WBGT model if racing in real heat
    heat = max(0.0, race.get("temp_c", 18) - 15) / 5 * 0.02
    if race.get("dew_c") is not None:  # forecast: humidity matters as much as temperature
        heat = heat_slowdown(race["temp_c"], race["dew_c"])[0] / 100
    mass = p["weight_kg"] + p["bike_kg"]
    segs, elapsed, modelled = [], 0.0, True
    for i, leg in enumerate(legs):
        sport, km, elev = leg["sport"], leg["km"], leg.get("elev", 0.0)
        seg = dict(kind="leg", sport=sport, km=km, elev=elev, secs=None, pace="", detail="", IF=None)
        if sport == "Swim":
            pace = p["css"] + (2 if km <= 1 else 4 if km <= 2.5 else 7)  # longer swims drift further off CSS
            seg.update(secs=km * 10 * pace, pace=fd("swim", pace), pace_s=pace)
        elif sport == "Bike":
            run_after = any(l["sport"] == "Run" for l in legs[i + 1 :])
            h = km / 30
            for _ in range(4):  # IF depends on duration, duration on IF
                IF = min(1.05, h**-0.16) * (0.92 if run_after else 1) + fit  # ~1.0 @1h, 0.84 @3h, 0.77 @5h
                watts = eff_ftp(p) * IF
                # ponytail: flat physics + ~15% of climbing potential energy lost (~1.3 min/100 m); GPX sim would be exact
                secs = (km * 1000 / bike_speed(watts, mass, p["cda"], p["crr"]) + mass * 9.81 * elev * 0.15 / watts) * (
                    1 + heat / 2
                )
                h = secs / 3600
            seg.update(secs=secs, IF=round(IF, 2), watts=watts, pace=f"{speed_ui(km / h)} · {watts:.0f} W")
        elif sport == "Run":
            fresh, votes = run_estimate(p, km, ctl, tsb)
            d1, t1 = votes[0][1]
            c0 = None if p.get("_no_anchor") else _ANCHOR_CTL.get((d1, t1))
            prior_h = elapsed / 3600
            fade = 1 + (0.03 + 0.018 * prior_h if i else 0) - (fit if i else 0 if c0 is not None else fit / 2)
            secs = fresh * fade * (1 + heat) + elev * 0.6  # ~1 min per 100 m of climbing
            seg.update(secs=secs, fresh=fresh, pace=fd("pace", secs / km), pace_s=secs / km,
                       spread=run_spread(p, km, (d1, t1)) + (0.015 if i else 0), basis=(votes, c0))
        else:
            modelled = False
        segs.append(seg)
        if seg["secs"]:
            elapsed += seg["secs"]
        if i < len(legs) - 1:
            t = race.get("t1", 180) if i == 0 else race.get("t2", 120)
            segs.append(dict(kind="trans", sport="T1" if i == 0 else f"T{i + 1}", secs=t))
            elapsed += t
    total = elapsed if modelled else (race.get("goal_s") or None)
    # each leg is as uncertain as what it was worked out from; slower is likelier than faster, so the range leans to it
    loose = lambda sg: sg.get("spread", 0.035 if sg["kind"] == "leg" else 0.15)
    off = sum((sg["secs"] or 0) * loose(sg) for sg in segs) if modelled else 0
    return dict(
        segs=segs,
        total=total,
        modelled=modelled,
        lo=total - 0.85 * off if total else None,
        hi=total + 1.25 * off if total else None,
    )


def hr_zones(p):
    m = p.get("hr_model", "lthr")
    if m == "lthr":
        z = [
            ("Z1 Recovery", 0, 0.85),
            ("Z2 Aerobic", 0.85, 0.89),
            ("Z3 Tempo", 0.90, 0.94),
            ("Z4 Sub-threshold", 0.95, 0.99),
            ("Z5a Threshold", 1.0, 1.02),
            ("Z5b VO2", 1.03, 1.06),
        ]
        return [(n, p["lthr"] * a, p["lthr"] * b) for n, a, b in z]
    z = [
        ("Z1 Recovery", 0.5, 0.6),
        ("Z2 Aerobic", 0.6, 0.7),
        ("Z3 Tempo", 0.7, 0.8),
        ("Z4 Threshold", 0.8, 0.9),
        ("Z5 VO2max", 0.9, 1.0),
    ]
    if m == "max":
        return [(n, p["max_hr"] * a, p["max_hr"] * b) for n, a, b in z]
    rr = p["max_hr"] - p["rest_hr"]  # Karvonen / heart-rate reserve
    return [(n, p["rest_hr"] + rr * a, p["rest_hr"] + rr * b) for n, a, b in z]


TESTED = ("ftp", "lthr", "max_hr", "css", "run_thr_pace")


def note_thresholds(p, today=None):
    """Keep when each threshold last changed, so the zones page can say how old it is. Putting the old value back (an
    undo) takes the entry out again."""
    log = p["thr_log"] = {k: [list(x) for x in v] for k, v in (p.get("thr_log") or {}).items()}
    for k in TESTED:
        seen = log.setdefault(k, [])
        if not seen:
            seen.append([p[k], today.isoformat() if today else ""])
        elif seen[-1][0] != p[k]:
            if len(seen) > 1 and seen[-2][0] == p[k]:
                seen.pop()
            else:
                seen.append([p[k], (today or dt.date.today()).isoformat()])
                del seen[:-8]


def follow_lthr(upd, asked=None):
    """A threshold heart rate that somebody sets is meant to move their zones. While those were a share of max HR it
    moved nothing, and nobody was told. `asked` is the model named in the same form: one picked there stands. Adds the
    model to `upd` and returns what to say about it."""
    model = P.get("hr_model", "lthr")
    if model == "lthr" or upd.get("lthr") in (None, P["lthr"]) or asked not in (None, model):
        return ""
    upd["hr_model"] = "lthr"
    was = "a percentage of your max HR" if model == "max" else "based on heart-rate reserve"
    return f"Your heart rate zones follow it now. They were {was}."


def zone_marks(rows, races, p, today):
    """What the athlete has really done, to lay over each set of zones: `best` is the longest or fastest they have held
    each height, `recent` the last four weeks' sessions, both as [seconds, value, label, date], in the units and per the
    distance the zones are written in."""
    since = (today - 28 * ONE).isoformat()
    fam = lambda w: SPORT_FAMILY.get(w["sport"], w["sport"])
    late = [w for w in rows if w["date"] >= since and w["dur_s"]]
    recent = lambda sport, value: [[round(w["dur_s"]), value(w), w["sport"], w["date"]] for w in late
                                   if fam(w) == sport and value(w)]
    out = {}
    power = [x for x in best_efforts_curve(rows, "Bike") if x["value"]]
    out["Bike power"] = dict(sport="Bike", at=p["ftp"], best=[
        [x["s"], round(x["value"]), x["label"], x["date"]] for x in power], recent=recent("Bike", lambda w: w["avg_w"]))
    events = [e for e in records(rows, races, p)["events"] if e.get("have") and e.get("km")]
    run_k, swim_k = KM_MI if imp() else 1, 0.09144 if imp() else 0.1
    for title, sport, at, per in (("Run pace", "Run", p["run_thr_pace"] * run_k, run_k),
                                  ("Swim pace", "Swim", p["css"] * swim_k * 10, swim_k)):
        out[title] = dict(sport=sport, at=at, best=[
            [round(e["secs"]), round(e["secs"] / e["km"] * per, 1), e["label"], e.get("date") or ""]
            for e in events if e["sport"] == sport],
            recent=recent(sport, lambda w: round(w["dur_s"] / w["dist_km"] * per, 1) if w["dist_km"] else None))
    for title, sport in (("Bike heart rate", "Bike"), ("Run heart rate", "Run"), ("Heart rate", ""),
                         ("Heart rate · all sports", "")):
        out[title] = dict(sport=sport, at=p["lthr"], best=[], recent=[
            [round(w["dur_s"]), round(w["avg_hr"]), w["sport"], w["date"]] for w in late
            if w["avg_hr"] and fam(w) in ((sport,) if sport else ("Run", "Bike", "Swim", "Row", "Ski"))])
    return out


def zones(p):
    ftp, lthr, tp, css = p["ftp"], p["lthr"], p["run_thr_pace"], p["css"]
    sports = set(p["sports"])
    r = lambda z, f: [dict(name=n, range=f(a, b)) for n, a, b in z]
    groups = []
    if "Bike" in sports:
        power = [
            ("Z1 Active recovery", 0, 0.55),
            ("Z2 Endurance", 0.56, 0.75),
            ("Z3 Tempo", 0.76, 0.90),
            ("Z4 Threshold", 0.91, 1.05),
            ("Z5 VO2max", 1.06, 1.20),
            ("Z6 Anaerobic", 1.21, 1.50),
        ]
        groups.append(
            dict(
                title="Bike power",
                sub=f"FTP {ftp:.0f} W · Coggan",
                zones=r(power, lambda a, b: f"{ftp * a:.0f} – {ftp * b:.0f} W"),
            )
        )
    hz = hr_zones(p)
    model = {
        "lthr": f"LTHR {lthr:.0f} bpm · Friel",
        "max": f"Max HR {p['max_hr']:.0f} · % of max",
        "hrr": f"HR reserve {p['rest_hr']:.0f}–{p['max_hr']:.0f} · Karvonen",
    }[p.get("hr_model", "lthr")]
    if p.get("hr_model", "lthr") == "lthr" and "Bike" in sports:
        hb = [
            ("Z1 Recovery", 0, 0.81),
            ("Z2 Aerobic", 0.81, 0.89),
            ("Z3 Tempo", 0.90, 0.93),
            ("Z4 Sub-threshold", 0.94, 0.99),
            ("Z5a Threshold", 1.0, 1.02),
            ("Z5b VO2", 1.03, 1.06),
        ]
        groups.append(
            dict(title="Bike heart rate", sub=model, zones=r(hb, lambda a, b: f"{lthr * a:.0f} – {lthr * b:.0f} bpm"))
        )
        title = "Run heart rate" if "Run" in sports else "Heart rate"
    else:
        title = "Heart rate · all sports"
    groups.append(dict(title=title, sub=model, zones=[dict(name=n, range=f"{a:.0f} – {b:.0f} bpm") for n, a, b in hz]))
    if "Run" in sports:
        pace = [
            ("Z1 Recovery", 1.29, 1.45),
            ("Z2 Aerobic", 1.14, 1.29),
            ("Z3 Tempo", 1.06, 1.13),
            ("Z4 Threshold", 0.99, 1.05),
            ("Z5 VO2", 0.90, 0.98),
        ]
        groups.append(
            dict(
                title="Run pace",
                sub=f"Threshold {fd('pace', tp)} · Friel",
                zones=r(pace, lambda a, b: f"{fd('pace', tp * b)} – {fd('pace', tp * a)}"),
            )
        )
    if "Swim" in sports:
        swim = [
            ("Easy / warm-up", 10, 20),
            ("Endurance (CSS+5-10s)", 5, 10),
            ("Threshold (CSS±2s)", -2, 2),
            ("Fast (CSS-3-6s)", -6, -3),
        ]
        groups.append(
            dict(
                title="Swim pace",
                sub=f"CSS {fd('swim', css)}",
                zones=r(swim, lambda a, b: f"{fd('swim', css + a)} – {fd('swim', css + b)}"),
            )
        )
    return groups


# ---------------------------------------------------------------- records & ranks
# Every best effort lands on one 0-100 score: the share of a world-class reference performance the athlete
# reached, after an age factor. For running that number *is* the standard WMA age-grade percentage, so the tier
# bands below are its published interpretation (90 = world class, 80 = national, 70 = regional, 60 = local) and
# bike and swim are mapped onto the same scale through their own reference ladders. One tier means one thing.


def interp(table, x):
    """Linear interpolation through (x, y) anchors, extrapolating along the end segments."""
    if x <= table[0][0]:
        (x1, y1), (x2, y2) = table[0], table[1]
    elif x >= table[-1][0]:
        (x1, y1), (x2, y2) = table[-2], table[-1]
    else:
        i = max(i for i, (a, _) in enumerate(table) if a <= x)
        (x1, y1), (x2, y2) = table[i], table[i + 1]
    return y1 + (y2 - y1) * (x - x1) / (x2 - x1)


def age_factor(age, female=False):
    return interp(AGE_CURVE["F" if female else "M"], max(8.0, min(90.0, float(age or 30))))


def ref_for(p, key):
    """The reference performance for this athlete's sex; `key` is a REF_TIMES / REF_THRESHOLD key."""
    pair = REF_TIMES.get(key) or REF_THRESHOLD[key]
    return pair[1] if str(p.get("sex", "M")).upper().startswith("F") else pair[0]


# score -> % of people who train and race that it beats. ponytail: a fixed curve read off age-grade spreads (a parkrun
# or road-race field centres near 50-55%, 70% is "regional class", 80% "national"); a no-server app has no field of
# its own to rank against. Bike power and the engine scores share the ladder, so they share the curve. From 75 up it
# follows the bell curve described at TIERS, which the counts of high school times bear out.
BETTER_THAN = ((0, 0), (30, 5), (40, 15), (50, 45), (55, 62), (60, 75), (65, 86), (70, 93), (75, 97.8), (80, 99.4),
               (85, 99.9), (90, 99.98), (100, 99.99))


def better_than(score):
    lo = BETTER_THAN[0]
    for hi in BETTER_THAN:
        if score <= hi[0]:
            x = lo[1] + (hi[1] - lo[1]) * ((score - lo[0]) / (hi[0] - lo[0]) if hi[0] > lo[0] else 1)
            return round(x, 2 if x >= 99.9 else 1 if x >= 99 else 0)
        lo = hi
    return BETTER_THAN[-1][1]


def tier_of(score):
    """Tier, division and progress to the next tier for a 0-100 score."""
    for i, (name, lo, hi, label, colour) in enumerate(TIERS):
        if hi is None or score < hi:
            frac = 1.0 if hi is None else max(0.0, min(1.0, (score - lo) / (hi - lo)))
            nxt = TIERS[i + 1] if i + 1 < len(TIERS) else None
            return dict(
                tier=name,
                div="" if hi is None else ["III", "II", "I"][min(2, int(frac * 3))],
                cls=label,
                colour=colour,
                score=round(score, 1),
                better=better_than(score),
                pct=round(frac * 100),
                next=nxt[0] if nxt else "",
                next_at=nxt[1] if nxt else None,
                next_colour=nxt[4] if nxt else "",
            )


def grade_time(p, key, secs):
    """Score a time against its reference, age-adjusted."""
    return ref_for(p, key) / max(1.0, secs * age_factor(p.get("age", 30), _female(p))) * 100


def time_for_score(p, key, score):
    """The inverse: what time scores exactly `score` for this athlete. Used for 'x to the next rank'."""
    return ref_for(p, key) / (score / 100) / age_factor(p.get("age", 30), _female(p))


def grade_wkg(p, wkg):
    """Score W/kg at FTP the way a run or swim threshold is scored: its share of the world-best hour, age-adjusted."""
    return max(0.0, wkg) / age_factor(p.get("age", 30), _female(p)) / ref_for(p, ("Bike", "thr")) * 100


def coggan_score(p, wkg):
    """Where W/kg falls on the Coggan power-profile table (age-adjusted); only used to name the row."""
    table = COGGAN["F" if str(p.get("sex", "M")).upper().startswith("F") else "M"]
    return interp(table, max(0.0, wkg) / age_factor(p.get("age", 30), _female(p)))


def coggan_label(score):
    """The Coggan power-profile row for a coggan_score (not the rank score: the two scales differ)."""
    return max((x for x in COGGAN_LABEL if x[0] <= score), default=COGGAN_LABEL[0])[1]


def ftp_equivalent(watts, dur_s):
    """An effort's power scaled to what it implies for a one-hour (FTP) effort, using the plan's own IF curve."""
    return watts / min(1.05, max(0.25, (max(dur_s, 300) / 3600) ** -0.16))


EST_STEP_S = 10  # shortest step the ride-power estimate differentiates GPS speed and elevation over
TRACK_POINTS = 6000  # stored resolution: 1 s fixes for 100 min, ~2 s for a 3 h ride. The FIT export and the short power
VIEW_POINTS = 400  # ranks need the detail; charts and decoupling read a thinned copy, where 1 s GPS noise averages out


def best_span(xs, ys, span, sign=1):
    """(rate, i, j) for the window xs[j] - xs[i] >= span with the best (ys[j] - ys[i]) / (xs[j] - xs[i]): highest
    when sign is 1, lowest when -1. xs must be ascending. On sparse samples the window overshoots `span`, which
    gives a floor - some `span`-long stretch inside it was at least that good - never an overstatement."""
    best, j = None, 0
    for i in range(len(xs)):
        j = max(j, i + 1)
        while j < len(xs) and xs[j] - xs[i] < span:
            j += 1
        if j >= len(xs):
            break
        dx = xs[j] - xs[i]
        if dx <= 0:
            continue
        r = (ys[j] - ys[i]) / dx
        if best is None or r * sign > best[0] * sign:
            best = (r, i, j)
    return best


def _work(pts):
    """Cumulative joules at each point, a point's "w" being the mean power over the stretch that ends at it."""
    e, out = 0.0, [0.0]
    for a, b in zip(pts, pts[1:]):
        e += (b.get("w") or 0) * (b["t_s"] - a["t_s"])
        out.append(e)
    return out


SPRINT_KM = [km for sp, _, _, km in RECORD_EVENTS if sp == "Bike" and km <= 10]


def _peak_windows(pts):
    """(power peaks {secs: W}, distance peaks {km: secs}, indices bounding each) for a track."""
    ts, ds, idx = [p["t_s"] for p in pts], [p["dist_m"] for p in pts], set()
    pw, pd = {}, {}
    if any(p.get("w") is not None for p in pts):
        work = _work(pts)
        for secs, _, _ in POWER_EVENTS:
            b = best_span(ts, work, secs)
            if b and b[0] > 0:
                pw[secs] = round(b[0])
                idx |= {b[1], b[2]}
    for km in SPRINT_KM:
        b = best_span(ds, ts, km * 1000, -1)
        if b and b[0] > 0:
            pd[km] = round(b[0] * km * 1000, 2)
            idx |= {b[1], b[2]}
    return pw, pd, idx


def downsample_track(points, target=TRACK_POINTS):
    """Thin a raw GPS track to ~`target` evenly-spaced points, keeping the first and last.

    Each point is {t_s, dist_m, ele_m} (ele_m optional). The raw stream from a GPS sensor is one fix per
    second or so - fine for live ticking, far more than a post-hoc profile chart needs, and this database
    syncs between devices and exports to a file, so it isn't stored as-is. The ends of the best sprint and
    power windows are kept too, and a kept point's power becomes the mean of the stretch it now ends, so
    track_peaks reads the same peaks off the stored track that the raw stream held.
    """
    pts = sorted((p for p in points if p.get("t_s") is not None), key=lambda p: p["t_s"])
    last = {}
    for p in pts:  # watches log HR every few seconds, not every fix: hold a reading up to 10 s so thinning keeps it
        for k in ("hr", "w"):
            if p.get(k) is not None:
                last[k] = (p["t_s"], p[k])
            elif k in last and p["t_s"] - last[k][0] <= 10:
                p[k] = last[k][1]
    pts = [p for p in pts if p.get("dist_m") is not None]
    if len(pts) <= target:
        return pts
    step = (len(pts) - 1) / (target - 1)
    idx = sorted({round(i * step) for i in range(target)} | _peak_windows(pts)[2])
    if any(p.get("w") is not None for p in pts):
        work = _work(pts)
        for a, b in zip(idx, idx[1:]):
            dt_ = pts[b]["t_s"] - pts[a]["t_s"]
            pts[b]["w"] = round((work[b] - work[a]) / dt_, 1) if dt_ > 0 else pts[b].get("w")
    return [pts[i] for i in idx]


@functools.lru_cache(maxsize=4096)
def track_peaks(raw):
    """({secs: best mean W}, {km: best secs}) from a stored track's JSON. Cached: ranks read it for every ride."""
    pts = [p for p in json.loads(raw or "[]") if p.get("t_s") is not None and p.get("dist_m") is not None]
    if len(pts) < 2:
        return {}, {}
    pw, pd, _ = _peak_windows(pts)
    return pw, pd


RUN_KM = [km for sp, _, _, km in RECORD_EVENTS if sp == "Run"]


def _fastest(ts, ds, span):
    """The least time any `span` metres took, to the split second between two fixes, or None."""
    best, j = None, 0
    for i in range(len(ds)):
        while j < len(ds) and ds[j] - ds[i] < span:
            j += 1
        if j == len(ds):
            break
        step = ds[j] - ds[j - 1]
        t = ts[j] - (ts[j] - ts[j - 1]) * ((ds[j] - ds[i] - span) / step if step > 0 else 0) - ts[i]
        best = t if best is None or t < best else best
    return best


@functools.lru_cache(maxsize=4096)
def run_stretches(raw, km, race_km=0.0, race_s=0.0):
    """{event km: secs}: the fastest stretch of a run's GPS track at every ranked distance shorter than the run. The
    track is stretched to the distance on record. Was the run a race, the official result decides instead: the most
    ground covered in that time was the course, whatever the watch made of it. Otherwise the fastest two miles of a 5K
    can come out slower than its average. A track that doesn't fit its run, or jumps, says nothing."""
    pts = [(p["t_s"], p["dist_m"]) for p in json.loads(raw or "[]")
           if p.get("t_s") is not None and p.get("dist_m") is not None]
    ts, ds = [t for t, _ in pts], [d for _, d in pts]
    far = (ds[-1] - ds[0]) / 1000 if len(pts) > 20 else 0
    if not far or not 0.94 <= km / far <= 1.06:
        return {}
    if any(b[1] - a[1] > 40 and b[1] - a[1] > 10 * (b[0] - a[0]) for a, b in zip(pts, pts[1:])):
        return {}
    fix = km / far
    if race_s:
        window = best_span(ts, ds, race_s)
        # a watch stopped on the line can be a second short of the official time: then all of it was the race
        ground = window[0] * race_s if window else (ds[-1] - ds[0]) * (ts[-1] - ts[0] > 0.95 * race_s)
        fits = ground and race_km * 1000 / ground
        fix = fits if 0.94 <= fits <= 1.08 else fix
    return {e: t for e in RUN_KM if e < (race_km or km) * 0.97 for t in (_fastest(ts, ds, e * 1000 / fix),) if t}


@functools.lru_cache(maxsize=1024)
def track_top_hr(raw):
    """The third highest heart rate on a stored track (one stray beat is a sensor, not a heart), or None."""
    hrs = sorted((x["hr"] for x in json.loads(raw or "[]") if x.get("hr")), reverse=True)
    return hrs[2] if len(hrs) > 20 else None


def workout_track(w):
    """Parsed GPS samples for a workout row, or None. The single seam later features (power/HR decoupling,
    a best-efforts curve) should read a workout's track through, rather than touching workouts.track directly.

    Each point is {t_s, dist_m, ele_m?} - a per-second GPS fix thinned down. Nothing today attaches a heart
    rate or power reading to an individual point, only a whole-session average (workouts.avg_hr/avg_w): no
    import path or live-tracking screen streams either one at that resolution, so a point's optional "hr"
    and "w" keys are read by decoupling below but are never populated yet. They are honoured, not invented,
    against the day a producer (a watch delivering per-lap HR, say) starts attaching them.
    """
    raw = w["track"] if w is not None else None
    return json.loads(raw) if raw else None


DECOUPLE_MIN_S = 1200  # under ~20 min a session rarely splits into two halves stable enough to say anything
DECOUPLE_CV_MAX = 0.18  # GPS noise alone rarely pushes segment-to-segment speed/power past this; intervals do


def workout_decoupling(w):
    """Aerobic decoupling (feature 43): how much output-per-heartbeat fell from the first half of a steady
    session to the second, as a percentage. Needs a heart-rate (and, for Bike, a power) reading alongside
    every track point - see the note on workout_track - so most sessions logged today simply don't have the
    resolution for this yet, and this says so rather than guessing from the single whole-session average.

    Even with that data present, the number is only meaningful for a steady aerobic effort: an interval
    session's second half is "harder" by design, not by cardiac drift, so a block whose pace or power swings
    too much between samples is refused rather than scored.
    """
    sport = w["sport"] if w is not None else None
    if sport not in ("Run", "Bike", "Walk", "Hike"):
        return dict(ok=False, reason="Only scored for steady runs, walks, hikes and rides")
    track = downsample_track(workout_track(w) or [], VIEW_POINTS)
    if len(track) < 8:
        return dict(ok=False, reason="No GPS track recorded for this session")
    dur = (track[-1].get("t_s") or 0) - (track[0].get("t_s") or 0)
    if dur < DECOUPLE_MIN_S:
        return dict(ok=False, reason="Too short for a reliable first-half/second-half split")
    want_power = sport == "Bike"
    have_hr = sum(1 for p in track if p.get("hr") is not None)
    if have_hr < len(track) * 0.9:
        return dict(ok=False, reason="No heart-rate reading stored with this track")
    if want_power and sum(1 for p in track if p.get("w") is not None) < len(track) * 0.9:
        return dict(ok=False, reason="No power reading stored with this track")
    mid_t = track[0]["t_s"] + dur / 2
    segs = []  # (dt, dd, hr_avg, out_avg, t_mid) per consecutive pair; out = speed (m/s) or watts
    for a, b in zip(track, track[1:]):
        dt_ = (b.get("t_s") or 0) - (a.get("t_s") or 0)
        dd = (b.get("dist_m") or 0) - (a.get("dist_m") or 0)
        hr_a, hr_b = a.get("hr"), b.get("hr")
        if dt_ <= 0 or dd < 0 or hr_a is None or hr_b is None:
            continue
        if want_power:
            w_a, w_b = a.get("w"), b.get("w")
            if w_a is None or w_b is None:
                continue
            out = (w_a + w_b) / 2
        else:
            if dd <= 0:
                continue
            out = dd / dt_
        segs.append((dt_, dd, (hr_a + hr_b) / 2, out, (a["t_s"] + b["t_s"]) / 2))
    if len(segs) < 6:
        return dict(ok=False, reason="Not enough continuous data to split in half")
    outs = [s[3] for s in segs]
    mean_out = sum(outs) / len(outs)
    if mean_out <= 0:
        return dict(ok=False, reason="No measurable output")
    cv = (sum((o - mean_out) ** 2 for o in outs) / len(outs)) ** 0.5 / mean_out
    if cv > DECOUPLE_CV_MAX:
        return dict(ok=False, reason="Pace/power swings too much - this reads as intervals, not a steady effort")

    def half(first):
        rel = [s for s in segs if (s[4] < mid_t) == first]
        tdt, tdd = sum(s[0] for s in rel), sum(s[1] for s in rel)
        if tdt <= 0:
            return None
        hr = sum(s[2] * s[0] for s in rel) / tdt
        out = sum(s[3] * s[0] for s in rel) / tdt if want_power else tdd / tdt
        return hr, out

    h1, h2 = half(True), half(False)
    if not h1 or not h2 or h1[0] <= 0 or h2[0] <= 0 or h1[1] <= 0:
        return dict(ok=False, reason="Not enough data in both halves")
    ratio1, ratio2 = h1[1] / h1[0], h2[1] / h2[0]
    pct = round((ratio1 - ratio2) / ratio1 * 100, 1)
    return dict(
        ok=True,
        pct=pct,
        well_adapted=pct < 5,
        metric="power" if want_power else "pace",
        h1=dict(hr=round(h1[0]), out=round(h1[1], 2)),
        h2=dict(hr=round(h2[0]), out=round(h2[1], 2)),
    )


def vdot(dist_m, secs):
    """Jack Daniels' VDOT for a race: the oxygen cost of the pace over the fraction of VO2max sustainable that long."""
    if not dist_m or not secs or secs <= 0:
        return None
    v, t = dist_m / (secs / 60), secs / 60
    vo2 = -4.60 + 0.182258 * v + 0.000104 * v * v
    frac = 0.8 + 0.1894393 * math.exp(-0.012778 * t) + 0.2989558 * math.exp(-0.1932605 * t)
    return vo2 / frac


def vdot_time(dist_m, score):
    """Inverse of vdot: the finish time a VDOT of `score` predicts at `dist_m` (bisection; vdot falls as time grows)."""
    lo, hi = dist_m / 10, dist_m / 0.5
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if vdot(dist_m, mid) > score else (lo, mid)
    return (lo + hi) / 2


RACE_WORDS = re.compile(
    r"\b(race|inv|invitational|meet|xc|relay|trot|wobble|parkrun|championships?|regionals?|sectionals?|state|"
    r"time trial|tt|pr attempt|official)\b",
    re.I,
)
MULTI_WORDS = re.compile(r"ironman|70\.3|tri(athlon)?\b|brick|duathlon|aquabike", re.I)
OFFICIAL_TIME = re.compile(
    r"(\d{1,2}:\d{2}(?::\d{2})?)\s*(?:official|chip|gun)|(?:official|chip|gun)\D{0,20}(\d{1,2}:\d{2}(?::\d{2})?)", re.I
)
DEBRIEF_STD = {1609.34: "mile", 3000: "3k", 5000: "5k", 8000: "8k", 10000: "10k", 15000: "15k", 21097.5: "half marathon",
               42195: "marathon"}


def _clock(s):
    parts = [int(x) for x in s.split(":")]
    return parts[0] * 60 + parts[1] if len(parts) == 2 else parts[0] * 3600 + parts[1] * 60 + parts[2]


def race_time(w):
    """The time a race should be judged on: an official time written in the notes, else wall-clock, else moving."""
    m = OFFICIAL_TIME.search(w["notes"] or "")
    if m:
        return float(_clock(m.group(1) or m.group(2)))
    return w["elapsed_s"] or w["dur_s"]


def looks_like_race(w, race_dates=()):
    """A run that was a race: a race word in its name (not its notes - "XC is mostly mental" on a training run is
    not a race), or a day the athlete has a run-only race in their calendar (see run_race_dates)."""
    notes = w["notes"] or ""
    return w["sport"] == "Run" and not MULTI_WORDS.search(notes) and (
        bool(RACE_WORDS.search(notes.split(" · ")[0])) or w["date"] in race_dates
    )


def run_race_dates(races):
    """{date: name} of days with a run-only race: a triathlon's run leg is not a standalone run race."""
    return {r["date"]: r["name"] for r in races if r["legs"] and all(leg["sport"] == "Run" for leg in r["legs"])}


def _at_dist(track, d):
    """Interpolated elapsed seconds at `d` metres along a track."""
    for a, b in zip(track, track[1:]):
        if b["dist_m"] >= d:
            span = b["dist_m"] - a["dist_m"]
            return a["t_s"] + (b["t_s"] - a["t_s"]) * ((d - a["dist_m"]) / span if span > 0 else 0)
    return track[-1]["t_s"]


def track_splits(track, every=1000.0):
    """Per-km (or `every`) splits off a stored track: dist, secs, pace (s/km) and mean HR where the track has it."""
    total, out, start = track[-1]["dist_m"] - track[0]["dist_m"], [], track[0]["dist_m"]
    k = 0
    while start + k * every < track[0]["dist_m"] + total - 1:
        a, b = start + k * every, min(start + (k + 1) * every, track[-1]["dist_m"])
        ta, tb = _at_dist(track, a), _at_dist(track, b)
        hrs = [p["hr"] for p in track if a <= p["dist_m"] <= b and p.get("hr")]
        if b - a > 0 and tb > ta:
            out.append(dict(dist=b - a, secs=tb - ta, pace=(tb - ta) / (b - a) * 1000, hr=sum(hrs) / len(hrs) if hrs else None))
        k += 1
    return out


def hr_dip(track):
    """The biggest fall in heart rate within 3 minutes, after the opening 20% of the distance: on a race effort HR
    should only climb, so a fall that comes with slower running is the athlete easing off, not running out of fuel."""
    pts = [p for p in track if p.get("hr")]
    if len(pts) < 10:
        return None
    d0 = track[0]["dist_m"] + 0.2 * (track[-1]["dist_m"] - track[0]["dist_m"])
    best = None
    for j, q in enumerate(pts):
        if q["dist_m"] < d0:
            continue
        peak = max((p for p in pts[:j] if q["t_s"] - p["t_s"] <= 180), key=lambda p: p["hr"], default=None)
        if peak and (best is None or peak["hr"] - q["hr"] > best["drop"]):
            best = dict(drop=peak["hr"] - q["hr"], at_m=q["dist_m"] - track[0]["dist_m"], start_m=peak["dist_m"] - track[0]["dist_m"])
    return best


def track_climb(track):
    ele = [p["ele_m"] for p in track if p.get("ele_m") is not None]
    return sum(max(0.0, b - a) for a, b in zip(ele, ele[1:])) if len(ele) > 5 else None


HILL_S_PER_M = 0.5  # ponytail: flat rule of thumb (~ what Strava's grade-adjusted pace charged a hilly 5k), not a grade model


def _effort_facts(w, p):
    """Everything the debrief compares between two efforts, computed once per workout."""
    track = workout_track(w) or []
    track = track if len(track) >= 8 and track[-1]["dist_m"] > 500 else []
    secs, dist = race_time(w), (w["dist_km"] or 0) * 1000
    hr_pts = sum(1 for x in track if x.get("hr"))
    f = dict(
        id=w["id"], date=w["date"], name=(w["notes"] or w["sport"]).split(" · ")[0][:60], secs=secs, dist=dist,
        vdot=vdot(dist, secs), track=track, pmax=w["avg_hr"] / p["max_hr"] * 100 if w["avg_hr"] and p["max_hr"] else None,
        hr_cov=hr_pts / len(track) if track else None, climb=track_climb(track) if track else None,
    )
    if track:
        f["splits"] = [s for s in track_splits(track) if s["dist"] > 500]
        f["dip"] = hr_dip(track)
    return f


def race_debrief(w, rows, p, series, wellness, vo2=(), race_dates=()):
    """Why a race went the way it did: pacing, effort, course, fatigue and the gap between fitness and result,
    each measured against the athlete's own best comparable effort - plus what to try next.
    rows: every workout; series: pmc() output; wellness: rows with date/rhr; vo2: [(date, value)] ascending."""
    if w["sport"] != "Run" or not w["dist_km"] or w["dist_km"] < 1:
        return None
    me = _effort_facts(w, p)
    hard = lambda r: looks_like_race(r, race_dates) or (r["avg_hr"] and p["max_hr"] and r["avg_hr"] / p["max_hr"] > 0.88)
    if not hard(w):
        return None
    peers = [
        _effort_facts(r, p)
        for r in rows
        if r["sport"] == "Run" and r["id"] != w["id"] and r["dist_km"] and hard(r)
        and abs(r["dist_km"] - w["dist_km"]) / w["dist_km"] < 0.12
    ]
    group = sorted([me] + [x for x in peers if x["vdot"]], key=lambda x: -(x["vdot"] or 0))
    best = group[0]
    is_best = best is me
    same_dist = abs(best["dist"] - me["dist"]) / me["dist"] < 0.03
    items = []

    def add(kind, title, detail, cost=0.0):
        items.append(dict(kind=kind, title=title, detail=detail, cost=round(cost) if cost and cost >= 3 else None))

    # course
    if me["climb"] is not None:
        hill, bhill = me["climb"] * HILL_S_PER_M, (best["climb"] or 0) * HILL_S_PER_M
        if not is_best and hill - bhill > 8:
            add("neg", "Hillier course", f"{me['climb']:.0f} m of climbing, about {hill:.0f} s of time vs {bhill:.0f} s in your best", hill - bhill)
        elif hill > 15:
            add("neu", "The hills cost time", f"{me['climb']:.0f} m of climbing is worth about {hill:.0f} s")
    # load and freshness on the day, from the app's own fitness/fatigue model
    day = dt.date.fromisoformat(w["date"])
    form = next((s for s in series if s[0] == day - ONE), None)  # the morning of the race: yesterday's closing balance
    before = [r for r in rows if r["id"] != w["id"] and day - dt.timedelta(days=21) <= dt.date.fromisoformat(r["date"]) < day]
    ago = lambda r: (day - dt.date.fromisoformat(r["date"])).days
    big = max(
        (r for r in before if (r["tss"] or 0) >= 250 or (looks_like_race(r, race_dates) and ago(r) <= 7)),
        key=lambda r: r["date"], default=None,
    )
    tired = []
    if form and form[3] < -10:
        tired.append(f"form {form[3]:+.0f} ({form_label(form[3]).split(' - ')[0].lower()})")
        add("neg", "Raced tired", f"Your form that morning was {form[3]:+.0f} (fitness {form[1]:.0f}, fatigue {form[2]:.0f}). Under that much "
            "fatigue heart rate stays low and the effort feels harder than it is")
    if big:
        gap = (day - dt.date.fromisoformat(big["date"])).days
        if gap <= 14:
            what = (big["notes"] or big["sport"]).split(" · ")[0][:50]
            tired.append(f"{gap} days after {what}")
            add("neg", "Not recovered from a big effort",
                f"Only {gap} day{'s' if gap != 1 else ''} after {what} (load {big['tss'] or 0:.0f})")
    rhr_day = next((x["rhr"] for x in wellness if x["date"] == w["date"] and x["rhr"]), None)
    base = sorted(x["rhr"] for x in wellness if x["rhr"] and day - dt.timedelta(days=30) <= dt.date.fromisoformat(x["date"]) < day)
    if rhr_day and len(base) >= 5 and rhr_day - base[len(base) // 2] >= 4:
        tired.append("resting HR up")
        add("neg", "Resting HR up that morning", f"{rhr_day:.0f} vs your usual {base[len(base) // 2]:.0f} - fatigue, illness or poor sleep")
    # effort
    if me["pmax"]:
        if not is_best and best["pmax"] and me["pmax"] - best["pmax"] < -1.5:
            add("neg", "Lower heart rate than your best",
                f"{me['pmax']:.0f}% of max vs {best['pmax']:.0f}%" + (" - and you were carrying fatigue, which holds heart rate down" if tired else
                                                                     ". Your body had more to give"),
                min(90, (best["pmax"] - me["pmax"]) * 0.008 * me["secs"]))
        elif me["pmax"] < 90 and me["dist"] <= 10500:
            add("neg" if not tired else "neu", f"Heart rate only {me['pmax']:.0f}% of max",
                "A 5-10k raced all-out usually averages 92-95% and finishes near max" + (", but fatigue holds it down" if tired else ""))
    # pacing, off the stored track
    sp = me.get("splits") or []
    if len(sp) >= 3:
        avg = me["secs"] / me["dist"] * 1000
        if sp[0]["pace"] < avg * 0.97:
            add("neg", "Fast start", f"km 1 in {hms(sp[0]['pace'])} vs {hms(avg)} average", (avg - sp[0]["pace"]) * 0.6)
        mid = max(range(1, len(sp) - 1), key=lambda i: sp[i]["pace"])
        dip = me.get("dip")
        if sp[mid]["pace"] > avg * 1.03:
            eased = dip and dip["drop"] >= 8 and abs(dip["at_m"] / 1000 - mid - 0.5) < 1
            add("neg", f"Slowest in km {mid + 1}",
                f"{hms(sp[mid]['pace'])} vs {hms(avg)} average" + (f"; heart rate fell {dip['drop']:.0f} bpm there while pace slowed - "
                                                                    "you eased off rather than ran out of fuel" if eased else ""),
                (sp[mid]["pace"] - avg) * sp[mid]["dist"] / 1000)
        kick = avg / sp[-1]["pace"]
        if kick > 1.04:
            add("neg" if not is_best else "neu", "Big finishing kick",
                f"last km {(kick - 1) * 100:.0f}% faster than average - reserve that could have gone in earlier", min(40, (kick - 1) * avg * 0.5))
        half = len(sp) // 2
        p1 = sum(s["secs"] for s in sp[:half]) / sum(s["dist"] for s in sp[:half]) * 1000
        p2 = sum(s["secs"] for s in sp[half:]) / sum(s["dist"] for s in sp[half:]) * 1000
        if p2 < p1 * 0.985:
            add("pos", "Negative split", f"second half {hms(p2)}/km vs first {hms(p1)}/km")
        elif p2 > p1 * 1.02:
            add("neg", "Faded in the second half", f"{hms(p1)} → {hms(p2)} per km", (p2 - p1) * me["dist"] / 2000)
    elif not me["track"]:
        add("neu", "No second-by-second data", "Import the Strava export or Apple Health export that has this run's file to get pacing and heart-rate checks")
    if me["hr_cov"] is not None and me["hr_cov"] < 0.7:
        add("neu", "Heart rate only partly recorded", f"{me['hr_cov'] * 100:.0f}% of this run has a reading - a wrist sensor dropping out, or no HR at all")
    # fitness vs result: what the engine says you could run
    v = next((val for d, val in reversed(vo2) if d <= w["date"] and (day - dt.date.fromisoformat(d)).days <= 120), None)
    std = min(DEBRIEF_STD, key=lambda s: abs(s - me["dist"]))
    can = vdot_time(std, v) if v and abs(std - me["dist"]) / std < 0.06 else None
    if v and me["vdot"]:
        gap_m = me["vdot"] - v
        add("neu" if gap_m < -2 else "pos", f"Result vs fitness: {gap_m:+.1f}",
            f"Race VDOT {me['vdot']:.1f} vs watch VO2max {v:.1f}" + (f" - your fitness says {hms(can)} for {DEBRIEF_STD[std]}" if can else ""))
    items.sort(key=lambda x: (x["kind"] != "neg", -(x["cost"] or 0)))
    # what to do next
    advice = []
    if tired:
        advice.append(("Retest fresh", "After an easy week (form above 0), run a flat time trial on a track or road with a chest strap. "
                       "If your heart rate climbs into the low-to-mid 90s % of max and the time drops, fatigue was the limiter."))
    elif me["pmax"] and me["pmax"] < 91:
        advice.append(("Train the speed, not the engine", "Heart rate stayed low without fatigue to blame, so your legs gave out before your "
                       "heart did. 6-8 weeks of 5 x 1 km or 6 x 800 m at goal pace, hill sprints and strides close that gap."))
    # the next realistic target: halfway from your best result to what your fitness says, not the whole gap at once
    fair = abs(std - me["dist"]) / std < 0.06 and best["vdot"]
    goal = vdot_time(std, (best["vdot"] + max(v or 0, best["vdot"] + 1)) / 2) if fair else None
    if goal:
        advice.append(("Pace it evenly", f"{hms(goal)} for {DEBRIEF_STD[std]} is {hms(goal / std * 1000)}/km. "
                       "Run km 1 at that, not faster" + (f", and plan a cue for km {mid + 1} - that's where this one slipped" if len(sp) >= 3 and
                                                        sp[mid]["pace"] > me["secs"] / me["dist"] * 1000 * 1.03 else "") + "."))
    # patterns across every comparable effort
    patterns, withsp = [], [x for x in group if len(x.get("splits") or []) >= 3]
    if len(withsp) >= 2:
        dips = [x for x in withsp if x.get("dip") and x["dip"]["drop"] >= 8]
        if len(dips) >= 2:
            patterns.append(f"Heart rate falls 8+ bpm mid-race in {len(dips)} of {len(withsp)} of these efforts - the limit there is how hard you choose to push.")
        kicks = [x for x in withsp if x["secs"] / x["dist"] * 1000 / x["splits"][-1]["pace"] > 1.04]
        if len(kicks) >= 2:
            patterns.append(f"You kick hard at the end of {len(kicks)} of {len(withsp)} - start it earlier or run the middle harder.")
    hrs = [x for x in group if x["pmax"]]
    if len(hrs) >= 3 and max(hrs, key=lambda x: x["pmax"]) is best:
        patterns.append(f"Your best one also had your highest heart rate ({best['pmax']:.0f}% of max): how hard you can push is the lever.")
    return dict(
        time=hms(me["secs"]), dist=leg_label("Run", me["dist"] / 1000), vdot=round(me["vdot"], 1) if me["vdot"] else None,
        best=None if is_best else dict(id=best["id"], date=best["date"], name=best["name"], time=hms(best["secs"]),
                                       slower=hms(me["secs"] - best["secs"]) if same_dist and me["secs"] > best["secs"] else None,
                                       vdot_gap=round(me["vdot"] - best["vdot"], 1) if me["vdot"] and best["vdot"] else None),
        is_best=is_best, compared=len(group) - 1, items=items, advice=[dict(title=a, text=b) for a, b in advice], patterns=patterns,
        max_hr=p["max_hr"],
    )


def mental_score(m):
    """M (race VDOT minus watch VO2max) on the 0-100 rank scale. M=0 - racing exactly to your engine - is Emerald;
    each point of M is 3.6 points of score, so -10 sits in Iron and +6 reaches Elite.
    ponytail: calibrated by hand against typical watch-vs-race gaps (watches read 3-8 high for most amateurs)."""
    return max(0.0, min(100.0, 68 + 3.6 * m))


def _vo2_on(vo2, day, fallback):
    """The watch VO2max that applied on `day`: the latest reading in the 120 days before, else the profile value."""
    v = next((val for d, val in reversed(vo2) if d <= day and (dt.date.fromisoformat(day) -
                                                                  dt.date.fromisoformat(d)).days <= 120), None)
    return v or (fallback or None)


def mental_profile(rows, p, vo2=(), race_dates=(), today=None):
    """The mental factor across the athlete's races: per race M = race VDOT - watch VO2max, the current value (mean
    of the last five within a year), its rank, trend, what closing it is worth, and the one habit to work on.
    None until there is a run race at a standard distance and a VO2max to compare it with."""
    today = today or dt.date.today()
    races = []
    for w in sorted(rows, key=lambda r: r["date"]):
        if not looks_like_race(w, race_dates) or not w["dist_km"]:
            continue
        std = min(DEBRIEF_STD, key=lambda s: abs(s - w["dist_km"] * 1000))
        if abs(std - w["dist_km"] * 1000) / std > 0.06:
            continue
        secs, v = race_time(w), _vo2_on(vo2, w["date"], p.get("vo2max"))
        rv = vdot(std, secs)
        if not v or not rv:
            continue
        name = (w["notes"] or "").split(" · ")[0] or (race_dates.get(w["date"]) if isinstance(race_dates, dict) else "") or "Race"
        races.append(dict(id=w["id"], date=w["date"], name=name[:50], dist=DEBRIEF_STD[std],
                          time=hms(secs), vdot=round(rv, 1), engine=round(v, 1), m=round(rv - v, 1)))
    if not races:
        return None
    cut = (today - dt.timedelta(days=365)).isoformat()
    recent = [r for r in races if r["date"] >= cut][-5:] or races[-1:]
    m = sum(r["m"] for r in recent) / len(recent)
    engine = _vo2_on(vo2, today.isoformat(), p.get("vo2max")) or recent[-1]["engine"]
    rank = tier_of(mental_score(m))
    rank["next_m"] = round((rank["next_at"] - 68) / 3.6, 1) if rank["next_at"] is not None else None
    half = len(races) // 2
    trend = None
    if len(races) >= 3:
        early, late = races[:half], races[half:]
        trend = round(sum(r["m"] for r in late) / len(late) - sum(r["m"] for r in early) / len(early), 1)
    # habits across every race with a track: the same facts the per-race debrief reads
    facts = [f for f in (_effort_facts(w, p) for w in rows if w["id"] in {r["id"] for r in races}) if len(f.get("splits") or []) >= 3]
    habits = []
    if facts:
        n = len(facts)
        avg = lambda f: f["secs"] / f["dist"] * 1000
        slow = [max(range(1, len(f["splits"]) - 1), key=lambda i: f["splits"][i]["pace"]) / len(f["splits"]) for f in facts]
        dips = sum(1 for f in facts if f.get("dip") and f["dip"]["drop"] >= 8)
        kicks = sum(1 for f in facts if avg(f) / f["splits"][-1]["pace"] > 1.04)
        fast = sum(1 for f in facts if f["splits"][0]["pace"] < avg(f) * 0.97)
        where = sum(slow) / len(slow)
        dipped = [f["dip"]["at_m"] / f["dist"] for f in facts if f.get("dip") and f["dip"]["drop"] >= 8]
        often = lambda k: k >= 2 and k * 2 >= n  # a habit needs at least two races behind it
        if often(dips):
            where_dip = sum(dipped) / len(dipped)
            habits.append(dict(key="dip", n=dips, of=n, at=where_dip,
                               text=f"Your heart rate drops mid-race in {dips} of {n} races, around {where_dip * 100:.0f}% of the "
                                    "way: that's easing off, not running out. Plan a cue for that point."))
        if often(kicks):
            habits.append(dict(key="kick", n=kicks, of=n, at=where,
                               text=f"You finish with a big kick in {kicks} of {n}: there was more in the tank. Start it earlier."))
        if often(fast):
            habits.append(dict(key="start", n=fast, of=n, at=0,
                               text=f"You go out too fast in {fast} of {n}: run the first {unit('dist')} at goal "
                                    "pace, not faster."))
        if not habits:
            habits.append(dict(key="slip", n=n, of=n, at=where,
                               text=f"Your slowest stretch is usually around {where * 100:.0f}% of the race - that's where to "
                                    "attack."))
    # what racing to your engine is worth, at 5k
    now_5k, can_5k = vdot_time(5000, engine + m), vdot_time(5000, engine)
    return dict(
        m=round(m, 1), engine=round(engine, 1), rank=rank, trend=trend, n=len(recent), races=races[-12:],
        worth_5k=round(now_5k - can_5k), can_5k=hms(can_5k), now_5k=hms(now_5k), habits=habits,
        limiter="mind" if m <= -4 else "balanced" if m < -1 else "engine",
    )


def mental_race_plan(mp, km, secs):
    """A race-morning mental plan for a run of `km` predicted at `secs`: even pacing, the km to brace for (where this
    athlete usually slips), and the habit to break. Built from mental_profile's habits."""
    u = unit("dist")
    dist = km / (KM_MI if imp() else 1)
    n = max(1, round(dist))
    lines = [f"Even pacing: {fd('pace', secs / km)}. The first {u} at that, never faster."]
    for h in (mp or {}).get("habits", []):
        k = min(n, max(1, round(h["at"] * dist + 0.5)))
        if h["key"] in ("dip", "slip"):
            lines.append(f"Brace for {u} {k}: it's where you usually ease off. Decide the cue now (a surge, the next "
                         "runner, 'push now') and use it the moment it gets hard.")
        elif h["key"] == "kick":
            lines.append(f"Start your kick at {u} {max(1, n - 1)}, not in the last few hundred metres.")
        elif h["key"] == "start":
            lines.append(f"The first {u} will feel too easy at goal pace. That's the point - you've gone out too fast "
                         "before.")
    return lines


def _best_window(splits, km):
    """Fastest contiguous block of splits covering `km`, scaled to exactly `km`. None if no block fits.

    Splits are one km or one mile each, so a block rarely lands on the target exactly; the leftover is removed at
    the block's own pace. That understates the athlete a little - a true max effort over the shorter distance
    would be faster - and blocks overshooting by more than WINDOW_SLACK are dropped rather than stretched, which
    is why mile splits never yield a 5K and km splits never yield a mile.
    """
    best = None
    for i in range(len(splits)):
        d = t = 0.0
        for j in range(i, len(splits)):
            d += (splits[j].get("dist_m") or 0) / 1000
            t += splits[j].get("dur_s") or 0
            if d >= km * 0.995:
                if t > 0 and d <= km * WINDOW_SLACK:
                    cand = t * km / d
                    best = cand if best is None or cand < best else best
                break
    return best


# Best-efforts curve (feature 46): the fastest pace or strongest power the athlete has ever held for roughly a
# given span. Running keeps real splits, so it reuses the exact distances the Records page already grades
# (RECORD_EVENTS) through _best_window, rather than a second, arbitrary scale - the app never shows two
# different "fastest 5K"s. Cycling reads the peaks of each ride's power stream (track_peaks), and a ride's own
# average stands in for any span up to its length, because some stretch of it must average at least that.
BEST_EFFORT_BIKE_S = [(s, lbl) for s, lbl, _ in POWER_EVENTS] + [(7200, "2 hr")]


AVG_FLOOR_S = 1200  # shortest span a ride's average may fill without a power stream (see ride_bests)


def ride_bests(w):
    """{secs: W} a ride proves it can hold, for each BEST_EFFORT_BIKE_S span: its power stream's peak, or its
    own average for a span up to its length, whichever is more. The average only stands in from AVG_FLOOR_S up: it
    is a true floor for a 5 s sprint too, but a 77 W ride graded as your sprint is a rank no one recognises."""
    peaks = track_peaks(w["track"])[0] if "track" in w.keys() and w["track"] else {}
    out = {}
    for s, _ in BEST_EFFORT_BIKE_S:
        v = max(peaks.get(s) or 0, (w["avg_w"] or 0) if AVG_FLOOR_S <= s <= (w["dur_s"] or 0) else 0)
        if v:
            out[s] = round(v)
    return out


def best_efforts_curve(rows, sport, highlight_id=None):
    """All-time best per ladder point for `sport`, plus - where highlight_id names a qualifying workout - that
    same session's own value at each point it reaches, so one recent effort can be read against its history."""
    if sport == "Bike":
        bests = {s: None for s, _ in BEST_EFFORT_BIKE_S}
        mine = {s: None for s, _ in BEST_EFFORT_BIKE_S}
        for w in rows:
            if SPORT_FAMILY.get(w["sport"], w["sport"]) != "Bike" or not w["avg_w"] or not w["dur_s"]:
                continue
            for s, v in ride_bests(w).items():
                if bests[s] is None or v > bests[s][0]:
                    bests[s] = (v, w["date"])
                if highlight_id and w["id"] == highlight_id:
                    mine[s] = v
        return [
            dict(label=lbl, s=s, km=None, value=bests[s][0] if bests[s] else None,
                 date=bests[s][1] if bests[s] else None, mine=mine[s])
            for s, lbl in BEST_EFFORT_BIKE_S
        ]

    events = [(label, km) for sp, _, label, km in RECORD_EVENTS if sp == sport]
    bests = {km: None for _, km in events}
    mine = {km: None for _, km in events}
    for w in rows:
        if SPORT_FAMILY.get(w["sport"], w["sport"]) != sport or not w["splits"] or not w["dist_km"]:
            continue
        splits = None
        for _, km in events:
            if w["dist_km"] < km:
                continue
            if splits is None:
                splits = json.loads(w["splits"])
            t = _best_window(splits, km)
            if not t:
                continue
            if bests[km] is None or t < bests[km][0]:
                bests[km] = (t, w["date"])
            if highlight_id and w["id"] == highlight_id:
                mine[km] = t
    return [
        dict(label=label, s=None, km=km, value=bests[km][0] if bests[km] else None,
             date=bests[km][1] if bests[km] else None, mine=mine[km])
        for label, km in events
    ]


def event_window(km, sport=None):
    """The range of logged distances that counts as a standard one, as (shortest, longest).

    A flat percentage gets this backwards. Three percent of a mile is 48 m, which no GPS watch holds - a mile
    that measured 1.04 silently stopped being a mile PR - while three percent of a marathon is 1.3 km, which is
    a different race. Measurement error is close to absolute, so the allowance is capped in metres rather than
    scaled, and it is deliberately asymmetric: running a little long and scaling the time back is conservative,
    because a true mile would have been faster still, whereas scaling a short effort up flatters it.
    """
    if sport == "Bike":  # courses are measured loosely: a "40 km" time trial is 38 to 43 on real roads
        return km * 0.95, km * 1.08
    return km * 0.98, km + min(km * 0.10, 0.6)


def counts_as(have_km, want_km, sport=None):
    lo, hi = event_window(want_km, sport)
    return lo <= have_km <= hi


def _scale(secs, have_km, want_km):
    """A time adjusted to the standard distance - left alone when the two are the same race in practice, so a
    result typed in as 21.1 km comes back as the time the athlete actually ran rather than a second under it."""
    return secs if abs(have_km - want_km) <= max(want_km * 0.005, 0.03) else secs * want_km / have_km


def proves_effort(p, sport, km, secs):
    """Whether a time speaks for itself: as fast as this athlete's own threshold says they could race the distance.
    Nobody jogs that, so it needs no rating to count."""
    if sport == "Run" and km >= 35:
        return True  # and nobody runs a marathon as a training run
    if sport == "Run" and km >= 1 and p.get("run_thr_pace"):
        return secs <= 1.01 * riegel(3600 / p["run_thr_pace"], 3600.0, km)
    if sport == "Swim" and km >= 0.35 and p.get("css"):
        return secs <= km * 10 * (p["css"] + (0 if km < 1 else 2))
    return False


def _efforts(rows, races, p):
    """Every qualifying effort as {(sport, key): [(secs, date, source, workout id, real, whole)]}, plus the sessions
    that came close enough to have been meant as that distance but fell outside the window, so the page can say why.
    Any recording counts as a best; one the athlete doesn't trust is kept out by hand (Api.exclude_pr), not by a rule.
    Predictions ask for more: `real` is a race, a hard session (rated 8+, or fast enough to prove it) or a measured
    block, since the time someone jogged a 10K in says nothing about the one they could race. `whole` is a hard effort
    over that very distance: a 5K race is a fair mile best, but no guide to how fast the mile could be."""
    found, near = {}, {}
    add = lambda k, secs, date, src, wid=0, real=True, whole=True: found.setdefault(k, []).append(
        (secs, date, src, wid, real, whole))
    rk, rs = p.get("recent_race_km") or 0, p.get("recent_race_s") or 0
    raced, inside = {}, {}  # workout id -> the race it was, and the fastest stretches of its track
    for r in races:
        if r["result_s"] and len(r["legs"]) == 1 and r["legs"][0]["sport"] == "Run":
            far = r["legs"][0]["km"]
            near_ = [(abs((w["dist_km"] or 0) - far), w["id"]) for w in rows
                     if w["sport"] == "Run" and w["date"] == r["date"] and "id" in w.keys()]
            if near_ and min(near_)[0] <= far * 0.06:
                raced[min(near_)[1]] = (far, float(r["result_s"]), r["name"])
    for w in rows:
        if w["sport"] == "Run" and w["dist_km"] and "track" in w.keys() and w["track"]:
            inside[w["id"]] = run_stretches(w["track"], round(w["dist_km"], 3), *raced.get(w["id"], (0.0, 0.0))[:2])
    for sport, key, label, km in RECORD_EVENTS:
        for w in rows:
            if SPORT_FAMILY.get(w["sport"], w["sport"]) != sport or not w["dur_s"] or w["sport"] == "Brick":
                continue
            d = w["dist_km"] or 0
            wid = w["id"] if "id" in w.keys() else 0
            hard = (w["rpe"] or 0) >= 8 or proves_effort(p, sport, d, w["dur_s"])
            splits = json.loads(w["splits"]) if w["splits"] else None
            t = None
            if sport == "Bike" and "track" in w.keys() and w["track"]:  # the fastest stretch of the GPS track
                peak = track_peaks(w["track"])[1].get(km)
                if peak:
                    add((sport, key), peak, w["date"], say("pr.source.block"), wid)
            if splits and d >= km:
                t = _best_window(splits, km)
                if t:
                    add((sport, key), t, w["date"], say("pr.source.block"), wid, True, hard)
            if t is None and sport == "Run" and inside.get(wid, {}).get(km):
                # measured by GPS. A race, or a time that proves itself, was gone for; in an easy run it was only passed
                t = inside[wid][km]
                race = raced.get(wid)
                tried = bool(race) or hard or proves_effort(p, sport, km, t)
                src = (say("pr.source.within", name=race[2]) if race else
                       say("pr.source.block" if tried else "pr.source.passing"))
                add((sport, key), t, w["date"], src, wid, tried, False)
            if t is None and d > event_window(km, sport)[1]:
                # a longer run at this average pace means some stretch of it was at least that fast, however much
                # shorter the distance: a safe floor, never an overstatement, so it counts until real splits show
                # something quicker. No upper cap - a 5K PR lifts the mile and 2 mile too, not just the next step
                src = say("pr.source.pace", dist=leg_label(sport, d))
                add((sport, key), w["dur_s"] * km / d, w["date"], src, wid, hard, False)
            if d and counts_as(d, km, sport):  # logged as that distance: the clean case
                adj = _scale(w["dur_s"], d, km)
                add(
                    (sport, key),
                    adj,
                    w["date"],
                    (
                        say("pr.source.logged")
                        if adj == w["dur_s"]
                        else say("pr.source.adjusted", logged=leg_label(sport, d))
                    ),
                    wid,
                    hard,
                    hard,
                )
            elif d and km * 0.8 <= d <= km * 1.35:
                near.setdefault((sport, key), []).append((w["date"], d, w["dur_s"]))
        for r in races:
            legs = r["legs"]
            if r["result_s"] and len(legs) == 1 and legs[0]["sport"] == sport and counts_as(legs[0]["km"], km, sport):
                add((sport, key), _scale(r["result_s"], legs[0]["km"], km), r["date"], r["name"])
            elif r["result_s"] and len(legs) == 1 and legs[0]["sport"] == sport and sport == "Run" and (
                    legs[0]["km"] > event_window(km, sport)[1]):  # a 5K result says something about the mile as well
                src = say("pr.source.pace", dist=leg_label(sport, legs[0]["km"]))
                add((sport, key), r["result_s"] * km / legs[0]["km"], r["date"], src, 0, True, False)
        # the profile's benchmark race is usually one of the sessions above under another name, so it only
        # fills a gap - it never adds a second entry for an event the log already covers
        if sport == "Run" and rk and rs and counts_as(rk, km) and not found.get((sport, key)):
            add((sport, key), _scale(rs, rk, km), "", say("pr.source.profile"))
    return found, {k: max(v) for k, v in near.items() if k not in found}


def _threshold_metrics(p):
    """(sport, score input, display value, detail) for each discipline's sustainable-output number."""
    out, sports = [], set(p.get("sports", []))
    if "Bike" in sports and p.get("ftp") and p.get("weight_kg"):
        wkg = p["ftp"] / p["weight_kg"]
        out.append(("Bike", wkg, f"{wkg:.2f} W/kg", f"{p['ftp']:.0f} W at {fd('weight', p['weight_kg'])}"))
    if "Run" in sports and p.get("run_thr_pace"):
        out.append(("Run", p["run_thr_pace"], fd("pace", p["run_thr_pace"]), "roughly your one-hour race pace"))
    if "Swim" in sports and p.get("css"):
        out.append(("Swim", p["css"], fd("swim", p["css"]), "the pace your CSS test puts you at"))
    return out


def milestones(rows):
    """Volume and consistency bests. Untiered on purpose: there is nothing to compare them against but yourself."""
    if not rows:
        return []
    longest = max(rows, key=lambda w: w["dur_s"] or 0)
    weeks, days = {}, set()
    for w in rows:
        d = dt.date.fromisoformat(w["date"])
        mon = d - ONE * d.weekday()
        weeks[mon] = weeks.get(mon, 0) + (w["dur_s"] or 0)
        days.add(d)
    big = max(weeks.items(), key=lambda kv: kv[1])
    streak = best = 0
    prev = None
    for d in sorted(days):
        streak = streak + 1 if prev and (d - prev).days == 1 else 1
        best, prev = max(best, streak), d
    far = max((w for w in rows if (w["dist_km"] or 0) > 0), key=lambda w: w["dist_km"], default=None)
    nice = lambda s: _nice_date(dt.date.fromisoformat(s))
    out = [
        dict(
            label="Longest session",
            value=hms(longest["dur_s"] or 0),
            sub=f"{longest['sport']} · {nice(longest['date'])}",
        ),
        dict(label="Biggest week", value=f"{big[1] / 3600:.1f} h", sub=f"week of {_nice_date(big[0])}"),
        dict(label="Longest streak", value=f"{best} day" + ("s" if best != 1 else ""), sub="consecutive days trained"),
        (
            dict(
                label="Furthest",
                value=leg_label(far["sport"], far["dist_km"]),
                sub=f"{far['sport']} · {nice(far['date'])}",
            )
            if far
            else None
        ),
        dict(label="Sessions logged", value=str(len(rows)), sub=f"since {_nice_date(min(days))}"),
    ]
    return [x for x in out if x]


def multi_key(race):
    """Which standard multisport distance a race is. Matched on its legs, not its preset name, so a race entered
    as Custom still counts and a renamed preset does not drift out of the rankings."""
    legs = [(l["sport"], l["km"]) for l in race["legs"]]
    if len(legs) < 2:
        return None
    for key, label, preset, ref in MULTI_EVENTS:
        std = PRESETS[preset][1]
        if len(std) == len(legs) and all(s == t and abs(a - b) <= b * 0.06 for (s, a), (t, b) in zip(legs, std)):
            return key
    return None


def leg_times(race):
    """Recorded leg times, when the athlete filled them in. Stored on the leg itself, so no schema change and
    they sync like the rest of the race."""
    return [l for l in race["legs"] if (l.get("secs") or 0) > 0]


def _multi_efforts(races):
    """{key: [(secs, date, name)]} for finished multisport races, plus every run recorded off a bike."""
    multi, off = {}, {}
    for r in races:
        key = multi_key(r)
        if key and r["result_s"]:
            multi.setdefault(key, []).append((r["result_s"], r["date"], r["name"]))
        biked = False
        for leg in r["legs"]:
            if leg["sport"] == "Run" and biked and (leg.get("secs") or 0) > 0:
                km = min(REF_OFF_BIKE, key=lambda d: abs(d - leg["km"]))
                if counts_as(leg["km"], km):
                    off.setdefault(km, []).append((_scale(leg["secs"], leg["km"], km), r["date"], r["name"]))
            biked = biked or leg["sport"] == "Bike"
    return multi, off


def _steps(ref, p, sport, km):
    """Every division's entry time, best first; Iron has no floor worth quoting."""
    af = age_factor(p.get("age", 30), _female(p))
    steps = []
    for name, lo, hi, _, colour in reversed(TIERS):
        if lo <= 0:
            continue
        for div, k in ([("", 0)] if hi is None else [("I", 2), ("II", 1), ("III", 0)]):
            at = lo if hi is None else lo + (hi - lo) * k / 3
            need = ref / (at / 100) / af
            steps.append(
                dict(
                    tier=name,
                    div=div,
                    colour=colour,
                    at=round(at, 1),
                    time=hms(need),
                    pace=event_pace(sport, need, km) if km else "",
                )
            )
    return steps


def watts_had(w):
    """Watts somebody held, and (watts_for) watts a rank asks for: the first rounded down, the second up. Rounded to the
    nearest, a best just under the line read "240 W now, 240 W gets it"."""
    return f"{math.floor(w + 1e-6)} W"


def watts_for(w):
    return f"{math.ceil(w - 1e-6)} W"


def _thr_steps(p, sport, ref=None):
    """Like _steps, for an Engine row: the FTP (W/kg and watts), threshold pace or swim speed each division needs.
    `ref` swaps the world-class W/kg for a peak-power duration's."""
    af = age_factor(p.get("age", 30), _female(p))
    steps = []
    for name, lo, hi, _, colour in reversed(TIERS):
        if lo <= 0:
            continue
        for div, k in ([("", 0)] if hi is None else [("I", 2), ("II", 1), ("III", 0)]):
            at = lo if hi is None else lo + (hi - lo) * k / 3
            if sport == "Bike":
                wkg = at / 100 * (ref or ref_for(p, ("Bike", "thr"))) * af
                time, pace = f"{wkg:.2f} W/kg", (watts_for(wkg * p["weight_kg"]) if p.get("weight_kg") else "")
            else:
                secs = ref_for(p, (sport, "thr")) / (at / 100) / af
                time, pace = fd("pace" if sport == "Run" else "swim", secs), ""
            steps.append(dict(tier=name, div=div, colour=colour, at=round(at, 1), time=time, pace=pace))
    return steps


def _rank_trend(hits, goal_secs, rank=""):
    """How this event's logged times are moving, in plain words, toward goal_secs - the next rank's time.

    Fit a line through dated efforts only (the undated profile benchmark can't anchor a rate), collapsing
    same-day entries to their best first so a single busy week doesn't out-vote months of real spread. Too
    few distinct dates, or a trend that is flat or going the wrong way, says so rather than printing a
    confident date built on noise - showing the reasoning is the point, not just the number.
    """
    if not goal_secs:
        return None
    by_date, since = {}, (dt.date.today() - ONE * 365).isoformat()
    for secs, date, *_ in hits:
        if date and date >= since:  # who they were as a runner three years ago says nothing about next spring
            by_date[date] = min(secs, by_date.get(date, secs))
    pts = sorted(by_date.items())
    if len(pts) < 3:
        return say("pr.trend.none")
    x0 = dt.date.fromisoformat(pts[0][0]).toordinal()
    xs = [dt.date.fromisoformat(d).toordinal() - x0 for d, _ in pts]
    ys = [s for _, s in pts]
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    varx = sum((x - mx) ** 2 for x in xs)
    if varx == 0:  # every dated effort fell on the same day - no spread to fit a rate to
        return say("pr.trend.none")
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / varx
    if slope >= 0:  # times holding flat or getting slower - no rate to project forward
        return say("pr.trend.flat")
    today_x = dt.date.today().toordinal() - x0
    pred_today = my + slope * (today_x - mx)
    if pred_today <= goal_secs:
        return say("pr.trend.arrived", rank=rank)
    days = (goal_secs - pred_today) / slope
    if days > 365:  # barely improving: a date that far out is noise, and centuries out it overflows date
        return say("pr.trend.flat")
    eta = dt.date.today() + dt.timedelta(days=days)
    year = f", {eta.year}" if (eta - dt.date.today()).days > 300 else ""  # a far-out date needs its year too
    return say("pr.trend.eta", rank=rank, date=f"{eta:%b} {eta.day}{year}")


def only_average(hit):
    """Whether a result is just the average pace of a longer session, or a stretch of an easy one: true as a lower
    bound, but nobody went for it."""
    return hit[2].startswith((say("pr.source.pace", dist="|").split("|")[0], say("pr.source.passing")))


def next_step(steps, score, now, power=False):
    """The next division up and what it takes: `gap` in time or watts, `pct` as a share of the result it starts from.
    The target is the one the ladder quotes, to the second, so no two places can disagree about it."""
    order, cur = list(reversed(steps)), rank_of(tier_of(score))
    at = next((i for i, x in enumerate(order) if rank_of(x) == cur), -1) + 1
    if at >= len(order):
        return None
    up = order[at]
    shown = up["pace"] if power else up["time"]
    need = float(shown.split()[0]) if power else to_secs(shown)
    gap = max(1, math.ceil(need - now if power else now - need))
    return dict(tier=up["tier"], div=up["div"], colour=up["colour"], need=shown, gap=f"{gap} W" if power else hms(gap),
                pct=gap / now, pace="" if power else up["pace"])


def rank_of(e):
    return e["tier"], e["div"]


def to_secs(t):
    """The seconds in a clock or a pace as shown ("18:21", "1:32:05", "4:14/km")."""
    return parse_clock(re.match(r"[\d:]+", t).group())


def beats(e, old):
    """Whether a best is better than the one before it: half a second, or a whole watt."""
    if e.get("secs"):
        return e["secs"] < old["secs"] - 0.5
    return float(e["time"].split()[0]) >= float(old["time"].split()[0]) + 1


def rungs(e):
    """Every division from the bottom up with the result it takes: what the rank-up climbs past. The engine's own
    tables start at Bronze, the first rank worth quoting a time for; someone still in Iron climbs too."""
    up = [dict(tier=s["tier"], div=s["div"], colour=s["colour"], at=s["at"],
               time=s["pace"] if s["pace"].endswith(" W") else s["time"]) for s in reversed(e["steps"])]
    lo, base = up[0]["at"], up[0]["time"]
    iron = []
    for div, k in (("III", 0), ("II", 1), ("I", 2)):
        at, need = lo * k / 3, ""
        if k and base.endswith(" W"):
            need = watts_for(float(base[:-2]) * k / 3)
        elif k:
            need = hms(to_secs(base) * 3 / k) + re.sub(r"^[\d:]+", "", base)
        iron.append(dict(tier=TIERS[0][0], div=div, colour=TIERS[0][4], at=round(at, 1), time=need))
    return iron + up


def climbed(key, old, e):
    """One new best the way the celebration tells it: from where to where, the lines crossed on the way (lowest first)
    with what each one takes, how far inside the last one it landed, and the next one up."""
    if old and old["floor"] and rank_of(old) == rank_of(e):
        old = None  # an average had already put them here: this is the first real result, not a faster one
    way = rungs(e)
    at = [rank_of(x) for x in way].index(rank_of(e))
    start = [rank_of(x) for x in way].index(rank_of(old)) if old else at
    watts, moved = e["time"].endswith(" W"), bool(old) and rank_of(old) != rank_of(e)
    worth = lambda t: float(t[:-2]) if watts else to_secs(t)
    spare = abs(worth(e["time"]) - worth(way[at]["time"])) if way[at]["time"] else 0
    gain = abs(worth(e["time"]) - worth(old["time"])) if old else 0
    amount = lambda x: f"{x:.0f} W" if watts else f"{x:.0f} s" if x < 60 else hms(x)
    day = dt.date.fromisoformat(e["date"]) if e.get("date") else None
    within, src = say("pr.source.within", name="|").split("|")[0], e.get("source", "")
    race = src[len(within):] if src.startswith(within) else "" if e.get("wid") or not day else src
    return dict(
        key=key, sport=e["sport"], label=e["label"], time=e["time"], prev=old["time"] if old else "",
        gain=(f"{gain:.0f} W" if watts else hms(gain)) if old else "", gain_s=round(gain),
        by=amount(gain) if old else "",
        unit="W" if watts else "",
        **{k: e[k] for k in ("tier", "div", "colour", "score", "floor")},
        old_tier=old["tier"] if old else "", old_div=old["div"] if old else "", old_colour=old["colour"] if old else "",
        old_score=old["score"] if old else None, promoted=moved and not e["floor"], first=not old,
        old_floor=bool(old and old["floor"]),
        at=way[at]["at"],  # where on the 0-100 scale the rank just reached begins
        lines=way[start + 1:at + 1], inside=amount(spare) if spare >= 1 and not e["key"] == "thr" else "",
        next=way[at + 1] if at + 1 < len(way) else None,
        on=f"{day.day} {day:%b %Y}" if day else "", race=race,
        wid=e.get("wid", 0))


def _ranked(hits, ref, p, label, **extra):
    """One ranked row from a list of (secs, date, source): the best, what it beat, and what the next tier costs.

    "Previous best" is the next best effort you have, not the one that happened to be most recent before it.
    Entering an old PR after the fact is a normal thing to do, and it should still tell you what it beat.
    """
    ranked = sorted(hits)
    secs, date, src, *rest = ranked[0]
    prev = next((h[0] for h in ranked[1:] if not only_average(h)), None)
    af = age_factor(p.get("age", 30), _female(p))
    t = tier_of(ref / max(1.0, secs * af) * 100)
    goal = ref / (t["next_at"] / 100) / af if t["next_at"] else None
    km = extra.get("km")
    steps = _steps(ref, p, extra["sport"], km)
    floor = only_average(ranked[0])
    if floor:  # an average that beat another average is not progress anyone made
        prev = None
    went = [h for h in ranked if not only_average(h)] if floor else []
    return dict(
        label=label,
        have=True,
        went=_ranked(went, ref, p, label, **extra) if went else None,  # the best real go, behind a better average
        steps=steps,
        floor=floor,
        step=next_step(steps, ref / max(1.0, secs * af) * 100, secs),
        secs=secs,
        time=hms(secs),
        date=date,
        source=src,
        wid=rest[0] if rest else 0,
        skip_id=pr_ident(ranked[0]),
        count=len(hits),
        prev=hms(prev) if prev else "",
        gain=hms(prev - secs) if prev and prev > secs else "",
        to_next=hms(secs - goal) if goal and goal < secs else "",
        next_time=hms(goal) if goal else "",
        # jogging the distance is not trying it: only hard efforts over it can say how fast someone is getting faster
        trend=_rank_trend([h for h in hits if not only_average(h) and (len(h) < 6 or h[5])], goal, t["next"]),
        age_graded=af != 1.0,
        open=tier_of(round(ref / max(1.0, secs) * 100, 1)),
        **extra,
        **t,
    )


def event_pace(sport, secs, km):
    if sport == "Bike":
        return speed_ui(km / (secs / 3600))
    return (
        fd("swim", secs / (km * 10))
        if sport == "Swim"
        else f"{hms(secs / (km * 2))}/500m" if sport == "Row" else fd("pace", secs / km)
    )


def ev_label(sport, label, km):
    """A standard event keeps its own name (a 400 m swim), but in imperial the athlete's unit sits beside it, so the
    distance and the pace on the same card read in one system."""
    if not imp() or sport not in ("Swim", "Bike"):
        return label
    return f"{label} · {round(km * 1093.613)} yd" if sport == "Swim" else f"{label} · {num(km * 0.621371)} mi"


def _near_hint(sport, label, km, miss):
    """A session that was probably meant as this distance but measured outside the window. Saying so beats
    leaving someone to wonder why the PR they just typed in did not count."""
    date, d, dur = miss
    return say(
        "pr.near", logged=leg_label(sport, d), date=_nice_date(dt.date.fromisoformat(date)), target=leg_label(sport, km)
    )


def event_ref(p, sport, key):
    """The world-class time an event is graded against: a distance's own, a multisport total, or a run off the bike."""
    i = 1 if _female(p) else 0
    if sport == "Brick":
        return REF_OFF_BIKE[float(key[2:])][i]
    whole = next((ref for k, _, _, ref in MULTI_EVENTS if k == key), None)
    return whole[i] if whole else ref_for(p, (sport, key))


def leg_rank(p, sport, km, secs):
    """The tier a single-leg time at any distance would earn, graded against the nearest standard event of that
    sport with its reference carried to this distance. Not meaningful for a multisport race.
    ponytail: Riegel's 1.06 carries the reference between distances; fine within a factor of a few, loose past that."""
    near = [(abs(math.log(km / ek)), sport_, key, ek) for sport_, key, _, ek in RECORD_EVENTS if sport_ == sport]
    if not near or km <= 0 or not secs:
        return None
    _, _, key, ek = min(near)
    ref = ref_for(p, (sport, key)) * (km / ek) ** 1.06
    return tier_of(ref / (secs * age_factor(p.get("age", 30), _female(p))) * 100)


def log_estimate(rows, sport, km):
    """A time for a sport the model has no physics for (rowing, skiing, hiking...), scaled from your own best
    comparable effort in the log. None when there is nothing near enough to scale from."""
    best = None
    for w in rows:
        d, t = w["dist_km"] or 0, w["dur_s"] or 0
        if w["sport"] == sport and d > 0 and t > 0 and km * 0.25 <= d <= km * 4:
            est = riegel(d, t, km)
            best = est if best is None else min(best, est)
    return best


def power_ranks(rows, p):
    """Peak power for each ranked POWER_EVENTS duration, from every ride's power stream (a meter's, or the GPS
    estimate's) or its average (ride_bests), graded as W/kg the way FTP is. Weight is today's: the log keeps no
    weight per ride."""
    hits, kg, af = {}, p.get("weight_kg") or 0, age_factor(p.get("age", 30), _female(p))
    skip = set(p.get("pr_skip") or [])
    for w in rows:
        if SPORT_FAMILY.get(w["sport"], w["sport"]) == "Bike":
            for secs, watts in ride_bests(w).items():
                if f"Bike:p{secs}@w{w['id']}" not in skip:
                    hits.setdefault(secs, []).append((watts, w["date"], w["id"], w["est_w"] is not None))
    out = []
    for secs, label, refs in POWER_EVENTS:
        if not refs:
            continue
        ref, key, h = refs[1] if _female(p) else refs[0], f"p{secs}", sorted(hits.get(secs, []), reverse=True)
        row = dict(sport="Bike", key=key, label=f"{label} power", steps=_thr_steps(p, "Bike", ref))
        if not h or not kg:
            out.append(dict(row, have=False, score=0, hint=say("pr.unclaimed.power", label=label)))
            continue
        watts, date, wid, est = h[0]
        t = tier_of(watts / kg / af / ref * 100)
        goal = t["next_at"] / 100 * ref * af * kg if t["next_at"] else None
        # the same watts from the same ride over a longer time: its average, not a peak
        floor = any(x[0] == watts and x[2] == wid for s2 in hits if s2 > secs for x in hits[s2])
        prev = next((x[0] for x in h[1:] if x[0] < watts), None) if not floor else None
        out.append(dict(
            row, floor=floor, step=next_step(row["steps"], watts / kg / af / ref * 100, watts, True), have=True,
            time=watts_had(watts), pace=f"{watts / kg:.2f} W/kg", date=date, wid=wid, count=len(h),
            skip_id=f"w{wid}",
            source=say("pr.source.est_power" if est else "pr.source.power"), prev=watts_had(prev) if prev else "",
            gain=f"{watts - prev:.0f} W" if prev else "", to_next=f"{goal - watts:.0f} W" if goal else "",
            next_time=watts_for(goal) if goal else "", trend=None, age_graded=af != 1.0,
            open=tier_of(round(watts / kg / ref * 100, 1)), **t,
        ))
    return out


def pr_ident(hit):
    """What names one result for an exclusion: its workout, or for a race or the profile benchmark, date and name."""
    secs, date, src, *rest = hit
    return f"w{rest[0]}" if rest and rest[0] else f"{date}|{src}"


def _kept(p, rk, hits):
    """`hits` for the event `rk` ("Sport:key") without the ones the athlete excluded."""
    skip = set(p.get("pr_skip") or [])
    return [h for h in hits or [] if f"{rk}@{pr_ident(h)}" not in skip]


def records(rows, races, p):
    """Ranked personal bests - single sport, multisport and off the bike - the threshold ranks and milestones."""
    found, near, out = *_efforts(rows, races, p), []
    for sport, key, label, km in RECORD_EVENTS:
        label = ev_label(sport, label, km)
        hits = _kept(p, f"{sport}:{key}", found.get((sport, key)))
        if not hits:
            if sport in p.get("sports", []):
                miss = near.get((sport, key))
                out.append(
                    dict(
                        sport=sport,
                        key=key,
                        label=label,
                        km=km,
                        have=False,
                        score=0,
                        steps=_steps(ref_for(p, (sport, key)), p, sport, km),
                        hint=_near_hint(sport, label, km, miss) if miss else say("pr.unclaimed", label=label),
                    )
                )
            continue
        out.append(
            _ranked(
                hits,
                ref_for(p, (sport, key)),
                p,
                label,
                sport=sport,
                key=key,
                km=km,
                pace=event_pace(sport, min(hits)[0], km),
            )
        )
    multi_hits, off_hits = _multi_efforts(races)
    multi, focus = [], _my_focus(p, races)
    for key, label, preset, ref in MULTI_EVENTS:
        kind = race_kind(dict(legs=[dict(sport=s, km=k) for s, k in PRESETS[preset][1]]))
        hits = _kept(p, f"{kind}:{key}", multi_hits.get(key))
        if hits:
            multi.append(_ranked(hits, ref[1] if _female(p) else ref[0], p, label, sport=kind, key=key, course=True))
        elif race_focus([s for s, _ in PRESETS[preset][1]]) in focus:
            multi.append(
                dict(
                    sport=kind,
                    key=key,
                    label=label,
                    have=False,
                    score=0,
                    steps=_steps(ref[1] if _female(p) else ref[0], p, kind, None),
                    hint=say("pr.unclaimed.multi", label=label),
                )
            )
    off = [
        _ranked(
            hits,
            REF_OFF_BIKE[km][1 if _female(p) else 0],
            p,
            OFF_BIKE_LABEL[km],
            sport="Brick",
            key=f"ob{km}",
            km=km,
            pace=fd("pace", min(hits)[0] / km),
        )
        for km, hits in sorted((km, _kept(p, f"Brick:ob{km}", h)) for km, h in off_hits.items())
        if hits
    ]
    thr = []
    for sport, val, shown, detail in _threshold_metrics(p):
        t = tier_of(grade_wkg(p, val) if sport == "Bike" else grade_time(p, (sport, "thr"), val))
        thr.append(
            dict(
                sport=sport,
                value=shown,
                detail=detail,
                coggan=coggan_label(coggan_score(p, val)) if sport == "Bike" else "",
                have=True,
                key="thr",
                steps=_thr_steps(p, sport),
                **t,
            )
        )
    best = {}
    for r in out + thr:
        if r.get("have", True):  # threshold rows carry no `have`: they always count
            best[r["sport"]] = max(best.get(r["sport"], 0.0), r["score"])
    mine = [s for s in ("Swim", "Bike", "Run", "Row") if s in best]
    # a discipline the athlete no longer lists keeps its own rank, but is not held against them in the overall one
    counted = [s for s in mine if s in p.get("sports", [])] or mine
    done = [m for m in multi if m.get("have")]
    return dict(
        events=out,
        multi=multi,
        off_bike=off,
        power=power_ranks(rows, p),
        thresholds=thr,
        milestones=milestones(rows),
        by_sport=[dict(sport=s, counts=s in counted, **tier_of(best[s])) for s in mine],
        overall=tier_of(sum(best[s] for s in counted) / len(counted)) if mine else None,
        # a multisport result measures all three at once, so it is its own headline rather than a
        # fourth discipline averaged into the overall rank
        race_rank=(
            dict(label=max(done, key=lambda m: m["score"])["label"], **tier_of(max(m["score"] for m in done)))
            if done
            else None
        ),
        bricks=brick_summary(rows),
        excluded=len(p.get("pr_skip") or []),
        sex="F" if _female(p) else "M",
        age=int(p.get("age", 30) or 30),
        age_factor=round(age_factor(p.get("age", 30), _female(p)), 3),
        tiers=TIER_LIST,
    )


def rank_guess(p, r, e, ctl):
    """(result, score) the athlete's other results say they could get at `e` today, or None where nothing honest does:
    runs from other runs, twenty and sixty minute power from FTP."""
    if e["sport"] == "Run" and e.get("km"):
        if any(x.get("have") and not x["floor"] for x in r["events"] if x["sport"] == "Run"):
            secs = run_estimate(p, e["km"], ctl)[0]
            return secs, grade_time(p, ("Run", e["key"]), secs)
    elif e["key"] in ("p1200", "p3600") and p.get("ftp") and p.get("weight_kg"):
        watts = p["ftp"] / (0.95 if e["key"] == "p1200" else 1)
        ref = next(x[2] for x in POWER_EVENTS if x[0] == int(e["key"][1:]))[1 if _female(p) else 0]
        return watts, watts / p["weight_kg"] / age_factor(p.get("age", 30), _female(p)) / ref * 100
    return None


def rank_reach(r, p, ctl, n=3):
    """The few results worth going after. `close`: a real result a small step from its next division, nearest first and a
    new tier before a new division. `untested`: a distance only ever covered inside something longer, where the athlete's
    other results say a real go would rank higher than what stands there."""
    close, untested, aside = [], [], {s["sport"] for s in r["by_sport"] if not s["counts"]}
    for e in r["events"] + r["power"]:
        if e["sport"] in aside:
            continue
        base = dict(sport=e["sport"], key=e["key"], label=e["label"], km=e.get("km"))
        if e.get("have") and not e["floor"]:
            st = e["step"]
            if st:
                new = st["tier"] != e["tier"]
                close.append((st["pct"] * (0.6 if new else 1), dict(
                    base, kind="close", now=e["time"], tier=st["tier"], div=st["div"], colour=st["colour"],
                    need=st["need"], gap=st["gap"], pace=st["pace"], new=new)))
            continue
        if not e.get("have"):
            continue  # a distance never covered at all is a project, not something within reach
        guess, score = rank_guess(p, r, e, ctl) or (None, 0)
        if guess and score > e["score"] + 2.3:  # a division or so better than what is on record
            t = tier_of(score)
            untested.append((e["score"] - score, dict(
                base, kind="untested", now=e.get("time") or "", tier=t["tier"], div=t["div"], colour=t["colour"],
                need=f"{guess:.0f} W" if e["key"][0] == "p" else hms(guess), gap="", pace="", new=True)))
    close.sort(key=lambda c: c[0])
    close = [x for i, (far, x) in enumerate(close) if far <= 0.05 or i == 0]  # and the nearest one, however far
    seen, first, more = set(), [], []  # the nearest of each discipline, before a second one from the same
    for x in close:
        (more if x["sport"] in seen else first).append(x)
        seen.add(x["sport"])
    rest = [min(untested, key=lambda c: c[0])[1]] if untested else []
    return ((first + more)[:n - len(rest)] + rest)[:n]


def rank_climbed(rows, races, p, today, weeks=52):
    """How each discipline's rank was climbed by results: [[date, score, event], ...] with an entry each time the best
    score rose, the first being where it stood when the year began."""
    since = (today - dt.timedelta(weeks=weeks)).isoformat()
    names = {(sp, k): ev_label(sp, lab, km) for sp, k, lab, km in RECORD_EVENTS}
    af, by = age_factor(p.get("age", 30), _female(p)), {}
    for key, hits in _efforts(rows, races, p)[0].items():
        ref = ref_for(p, key)
        for h in _kept(p, f"{key[0]}:{key[1]}", hits):
            if h[1]:
                by.setdefault(key[0], []).append((h[1], ref / max(1.0, h[0] * af) * 100, names[key]))
    out = []
    for sport in ("Swim", "Bike", "Run", "Row"):
        best, pts = 0.0, []
        for date, score, name in sorted(by.get(sport, []), key=lambda x: (x[0], -x[1])):
            if score > best + 0.05:
                best = score
                row = [max(date, since), round(score, 1), name]
                if pts and pts[-1][0] == row[0]:
                    pts[-1] = row
                else:
                    pts.append(row)
        if pts:
            out.append(dict(sport=sport, pts=pts))
    return out


def _female(p):
    return str(p.get("sex", "M")).upper().startswith("F")


def _my_focus(p, races=()):
    """The multisport formats worth an empty rank: the one this athlete's disciplines add up to, and any they have
    entered. A triathlete is not asked about aquabike just because they swim and ride."""
    return {race_focus(p.get("sports", []))} | {race_focus([l["sport"] for l in r["legs"]]) for r in races}


def brick_summary(rows):
    """Bricks get no rank: a bike-then-run session has no standard to measure against, and its combined distance
    is not a distance anyone races. What it does have is volume, and it is the session triathlon form comes from."""
    bricks = [w for w in rows if w["sport"] == "Brick"]
    if not bricks:
        return None
    longest = max(bricks, key=lambda w: w["dur_s"] or 0)
    recent = sum(1 for w in bricks if (dt.date.today() - dt.date.fromisoformat(w["date"])).days <= 56)
    return dict(
        count=len(bricks),
        recent=recent,
        longest=hms(longest["dur_s"] or 0),
        last=_nice_date(dt.date.fromisoformat(max(w["date"] for w in bricks))),
    )


# ---------------------------------------------------------------- races


def race_from_row(r):
    return dict(
        id=r["id"],
        uid=r["uid"],
        name=r["name"],
        date=r["date"],
        preset=r["preset"],
        legs=json.loads(r["legs"]),
        priority=r["priority"],
        temp_c=r["temp_c"],
        t1=r["t1"],
        t2=r["t2"],
        goal_s=r["goal_s"],
        result_s=r["result_s"],
        notes=r["notes"] or "",
        start=r["start"] or "08:00",
        checklist=json.loads(r["checklist"] or "{}"),
        self_supported=bool(r["self_supported"]),
    )


def race_kind(race):
    s = {l["sport"] for l in race["legs"]}
    if len(race["legs"]) == 1:
        return race["legs"][0]["sport"]
    return (
        "Triathlon"
        if {"Swim", "Bike", "Run"} <= s
        else "Duathlon" if s == {"Run", "Bike"} else "Aquabike" if s == {"Swim", "Bike"} else "Multisport"
    )


def race_focus(sports):
    """Which plan template fits a set of disciplines."""
    s = set(sports) & set(LEG_SPORTS)
    if {"Swim", "Bike", "Run"} <= s:
        return "tri"
    if {"Bike", "Run"} <= s:
        return "du"
    if {"Swim", "Bike"} <= s:
        return "aquabike"
    for k in ("Run", "Bike", "Swim"):
        if k in s:
            return k.lower()
    return next(iter(s), "Other")


# ---------------------------------------------------------------- plan


def team_desc(p):
    label = p.get("team_label") or TEAM_TAG
    lead = TEAM_TAG if label == TEAM_TAG else f"{TEAM_TAG} ({label})"
    return (
        f"{lead}: do your coach's session, then log what it was (easy, workout, long, recovery) with how hard it felt."
    )


def is_team(sess):
    return sess[4].startswith(TEAM_TAG)


def sched_from_row(r):
    return dict(
        uid=r["uid"],
        date=r["date"],
        time=r["time"] or "07:00",
        sport=r["sport"],
        kind=r["kind"] or "Easy",
        dur_s=r["dur_s"] or 0.0,
        dist_km=r["dist_km"] or 0.0,
        notes=r["notes"] or "",
    )


def sched_pace(p, sc):
    """Target pace range (s/km, slow, fast) for a paced sport, or None."""
    if sc["sport"] not in PACED:
        return None
    slow, fast = SCHED_KINDS[sc["kind"]][1]
    m = PACED[sc["sport"]]
    return p["run_thr_pace"] * slow * m, p["run_thr_pace"] * fast * m


def sched_duration(p, sc):
    """What the athlete entered, else an estimate from the distance."""
    if sc["dur_s"]:
        return sc["dur_s"]
    km, IF = sc["dist_km"], SCHED_KINDS[sc["kind"]][0]
    if not km:
        return 0.0
    pace = sched_pace(p, sc)
    if pace:
        return km * (pace[0] + pace[1]) / 2
    if sc["sport"] == "Bike":
        return km * 1000 / bike_speed(p["ftp"] * IF, p["weight_kg"] + p["bike_kg"], p["cda"], p["crr"])
    if sc["sport"] == "Swim":
        return km * 10 * (p["css"] + 8)
    return 0.0


def sched_desc(p, sc):
    dur, km = sched_duration(p, sc), sc["dist_km"]
    size = " · ".join(x for x in (leg_label(sc["sport"], km) if km else "", hms(dur) if dur else "") if x)
    pace = sched_pace(p, sc)
    tgt = f" @ {fd('pace', pace[1]).split('/')[0]}-{fd('pace', pace[0])}" if pace else ""
    note = f" {sc['notes']}" if sc["notes"] else ""
    return (
        f"{sc['kind']} {sc['sport'].lower()} you scheduled for {fmt12(at(dt.date.fromisoformat(sc['date']), sc['time']))}"
        f"{': ' + size if size else ''}{tgt}. {SCHED_DETAIL[sc['kind']].capitalize()}.{note}"
    )


def wx_during(wx, start, end):
    """Summarise an Open-Meteo hourly forecast (local times) over a session. None if it doesn't cover it."""
    h = (wx or {}).get("hourly") or {}
    times = h.get("time") or []
    first = start.replace(minute=0, second=0, microsecond=0)
    idx = [i for i, t in enumerate(times) if first <= dt.datetime.fromisoformat(t) <= max(end, first)]
    if not idx:
        return None
    col = lambda k: [h[k][i] for i in idx if h.get(k) and h[k][i] is not None]
    val = lambda k, f, d=None: f(col(k)) if col(k) else d
    code = val("weather_code", max, 0)
    return dict(
        temp=val("temperature_2m", lambda v: v[0]),
        temp_max=val("temperature_2m", max),
        feels=val("apparent_temperature", min),
        feels_max=val("apparent_temperature", max),
        dew=val("dew_point_2m", max),
        rh=val("relative_humidity_2m", max),
        rain=val("precipitation_probability", max, 0),
        mm=val("precipitation", sum, 0),
        wind=val("wind_speed_10m", max, 0),
        wind_avg=val("wind_speed_10m", lambda v: sum(v) / len(v)),
        gust=val("wind_gusts_10m", max, 0),
        uv=val("uv_index", max, 0),
        dark=0 in col("is_day"),
        code=code,
        sky=next(t for c, t in WMO if code <= c) if code <= 99 else "",
    )


def heat_slowdown(temp_c, dew_c):
    """Runner's rule of thumb: air temp + dew point (°F) -> % slower pace. Returns (pct, too_hot)."""
    tot = temp_c * 9 / 5 + 32 + dew_c * 9 / 5 + 32
    pts = [(100, 0), (110, 0.5), (120, 1.5), (130, 2.5), (140, 3.75), (150, 5.25), (160, 7), (170, 9), (180, 11)]
    if tot <= 100:
        return 0.0, False
    for (a, pa), (b, pb) in zip(pts, pts[1:]):
        if tot <= b:
            return pa + (pb - pa) * (tot - a) / (b - a), False
    return 11.0, True


def what_to_wear(sport, kind, w):
    """Clothing for the conditions. Effort warms you up, so runners dress for ~8°C warmer than it feels."""
    if sport == "Swim":
        return ["Swimsuit, cap and goggles (a spare pair)", "A warm layer for afterwards"]
    warm = {"Run": 8, "Hike": 4, "Walk": 3, "Bike": -3}.get(sport, 5) - (2 if kind == "Recovery" else 0)
    f = (w["feels"] + warm) * 9 / 5 + 32  # dress-for temperature, °F bands
    tiers = [
        (80, ["Singlet or your lightest tee", "Shorts", "Cap or visor, sunglasses"]),
        (65, ["Light tee", "Shorts"]),
        (55, ["Tee, or a light long sleeve if it's windy", "Shorts"]),
        (45, ["Long-sleeve tech top", "Shorts or light tights", "Light gloves"]),
        (35, ["Long sleeve + a light jacket or vest", "Tights", "Gloves", "Headband or beanie"]),
        (25, ["Thermal base layer + wind jacket", "Tights (thermal if windy)", "Warm gloves", "Beanie", "Neck gaiter"]),
        (-99, ["Thermal base + insulated windproof jacket", "Thermal tights", "Mittens", "Beanie and face cover"]),
    ]
    out = list(next(items for lim, items in tiers if f >= lim))
    if sport == "Bike":
        out = ["Helmet"] + out + (["Arm and knee warmers you can take off"] if 45 <= f < 65 else [])
    if WET(w["code"]) or w["rain"] >= 50:
        out.append("Cap with a brim for the rain" + (", plus a light waterproof shell" if f < 60 else ""))
        out.append("Anti-chafe: wet kit rubs")
    if w["wind"] >= 25:
        out.append("Something windproof; start into the wind so it's behind you on the way home")
    if ICY(w["code"]) or (w["temp"] <= 0 and w["mm"] > 0):
        out.append("Trail shoes or traction for ice; shorten your stride")
    if w["dark"]:
        out.append("Reflective vest and a headlamp or clip light" if sport != "Bike" else "Front and rear lights")
    elif w["uv"] >= 6:
        out.append("Sunscreen")
    if w["temp_max"] - w["temp"] >= 5:
        out.append(
            f"It warms up {fd('temp', w['temp_max']).split()[0]}° by the end: a layer you can tie around your waist"
        )
    if f < 25:
        out.append("Consider going shorter, or indoors")
    return out


def kind_of(sess):
    """Classify a plan session for the briefing, from its description and intensity."""
    h = sess[2] / 3600 if sess[2] else 0
    IF = math.sqrt(sess[3] / h / 100) if h else 0.7
    d = sess[4].lower()
    return (
        "Long"
        if d.startswith("long") or "race simulation" in d
        else (
            "Intervals"
            if IF >= 0.87
            else "Tempo" if IF >= 0.8 else "Recovery" if IF < 0.66 or d.startswith(("recovery", "easy 20")) else "Easy"
        )
    )


def session_time(p, sess):
    return p.get("team_time", "15:30") if is_team(sess) else p.get("train_time", "07:00")


def wx_score(w):
    """How unpleasant a session window is: heat, rain, wind, storms, cold. Lower is better."""
    return (
        (heat_slowdown(w["temp_max"], w["dew"])[0] if w["dew"] is not None else 0)
        + w["rain"] / 15
        + max(0, w["wind"] - 25) / 10
        + (10 if w["code"] >= 95 else 0)
        + max(0, 5 - w["feels"]) / 3
    )


def best_window(wx, day, dur_s):
    """The most comfortable daylight start (6 AM to 8 PM) for a session: cool, dry, calm, no storms."""
    best = None
    for hr in range(6, 21):
        start = dt.datetime.combine(day, dt.time(hr))
        w = wx_during(wx, start, start + dt.timedelta(seconds=max(dur_s, 1800)))
        if not w or w["dark"]:
            continue
        score = wx_score(w)
        if not best or score < best[0]:
            best = (score, start, w)
    return best


def wx_short(w):
    return f"{fd('temp', w['temp'])}, {w['sky'].lower()}" + (f", {w['rain']:.0f}% rain" if w["rain"] >= 30 else "")


def session_brief(p, sc, wx, tsb, ready, issues):
    day = dt.date.fromisoformat(sc["date"])
    start = at(day, sc["time"])
    dur = sched_duration(p, sc)
    IF, _, zi = SCHED_KINDS[sc["kind"]]
    w = wx_during(wx, start, start + dt.timedelta(seconds=dur or 3600))
    pace, hz = sched_pace(p, sc), hr_zones(p)
    adv, pct, too_hot = [], 0.0, False
    if w and w["dew"] is not None and sc["sport"] in ("Run", "Walk", "Hike", "Bike"):
        pct, too_hot = heat_slowdown(w["temp_max"], w["dew"])
    if pace and pct:
        pace = (pace[0] * (1 + pct / 100), pace[1] * (1 + pct / 100))
        dur = dur * (1 + pct / 100) if not sc["dur_s"] else dur
    if too_hot:
        adv.append("Heat and humidity are dangerous today: go very early or indoors, easy effort only.")
    elif pct >= 3:
        adv.append(f"Heat and humidity cost about {pct:.0f}% of pace: run by heart rate, not the watch.")
    if sc["kind"] in ("Tempo", "Intervals", "Race pace", "Long") and (tsb < -25 or (ready is not None and ready < 60)):
        adv.append(
            "You're carrying a lot of fatigue: "
            + (
                "cut it about 20% short and keep it Z2."
                if sc["kind"] == "Long"
                else "consider making this an easy run instead."
            )
        )
    for i in issues:
        if sc["sport"] in i["sports"] and i["kind"] in ("Injury", "Other"):
            adv.append(
                f"{i['name']} ({SEVERITY[i['severity']].lower()}): only if it's pain-free, and stop if pain goes above 3/10."
            )
        elif i["kind"] in ("Illness", "Fatigue"):
            adv.append(f"{i['name']}: keep it easy and short.")
    if w and w["gust"] >= 50:
        adv.append("Strong gusts: pick a sheltered route.")
    if w and w["code"] >= 95:
        adv.append("Thunderstorms forecast: don't be out in the open when there's lightning.")
    kg, gel = p["weight_kg"], p.get("gel_carbs") or 25
    h = dur / 3600
    hot = w and w["temp_max"] >= 24
    fluid = min(p["sweat_rate"] * (1.25 if hot else 1) * 0.75, 1.2) * h
    if w and sc["sport"] in OUTDOOR:  # a better time of day, or indoors
        b = best_window(wx, day, dur)
        mine_score = (
            pct
            + w["rain"] / 15
            + max(0, w["wind"] - 25) / 10
            + (10 if w["code"] >= 95 else 0)
            + max(0, 5 - w["feels"]) / 3
        )
        if w["code"] >= 95 or (w["rain"] >= 70 and w["mm"] >= 2):
            alt = {"Run": "treadmill", "Bike": "indoor trainer"}.get(sc["sport"], "indoor option")
            adv.append(
                f"{w['sky']} around {fmt12(start)}: take it to the {alt}"
                + (
                    f", or go at {fmt12(b[1])} ({wx_short(b[2])})."
                    if b and b[1] != start and b[0] < mine_score - 2
                    else "."
                )
            )
        elif b and b[1] != start and b[0] < mine_score - 2:
            adv.append(f"Better window: {fmt12(b[1])} ({wx_short(b[2])}) instead of {fmt12(start)} ({wx_short(w)}).")
    carbs = carbs_per_hour(p, h, sc["sport"]) * h
    bring = []
    if carbs >= 15:
        bring.append(
            f"{max(1, round(carbs / gel))} gel{'s' if round(carbs / gel) > 1 else ''} (~{carbs:.0f} g carbs, from ~30 min in)"
        )
    if h >= 1 or (hot and h >= 0.6):
        bring.append(
            f"About {fd('vol', fluid)} to drink"
            + (" (handheld or vest, or a loop past water)" if sc["sport"] in PACED else "")
        )
    if h >= 1.5 or (hot and h >= 1):
        bring.append(f"Electrolytes: ~{min(p['sweat_rate'] * 0.75, 1.0) * p['sweat_na']:.0f} mg sodium an hour")
    if sc["sport"] not in ("Swim", "Strength", "Mobility"):
        bring.append("Phone and ID")
    ready_txt = f"{form_label(tsb).split(' - ')[0]} (form {tsb:+.0f})" + (
        f", readiness {ready}/100" if ready is not None else ""
    )
    weather = None
    if w:
        weather = dict(
            sky=w["sky"],
            temp=fd("temp", w["temp"]),
            feels=fd("temp", w["feels"]),
            temp_max=fd("temp", w["temp_max"]),
            dew=fd("temp", w["dew"]) if w["dew"] is not None else "",
            rh=f"{w['rh']:.0f}%" if w["rh"] is not None else "",
            rain=f"{w['rain']:.0f}%",
            wind=(f"{w['wind'] / 1.609:.0f} mph" if imp() else f"{w['wind']:.0f} km/h"),
            uv=f"{w['uv']:.0f}",
            dark=w["dark"],
        )
    return dict(
        uid=sc["uid"],
        sport=sc["sport"],
        kind=sc["kind"],
        date=sc["date"],
        time=sc["time"],
        notes=sc["notes"],
        when=f"{day:%a, %b} {day.day} · {fmt12(start)}",
        title=f"{sc['kind']} {sc['sport'].lower()}",
        dist=leg_label(sc["sport"], sc["dist_km"]) if sc["dist_km"] else "",
        dur=hms(dur) if dur else "",
        back=fmt12(start + dt.timedelta(seconds=dur)) if dur else "",
        pace=f"{fd('pace', pace[1]).split('/')[0]}-{fd('pace', pace[0])}" if pace else "",
        heat=round(pct, 1),
        hr=f"{hz[zi][1]:.0f}-{hz[zi][2]:.0f} bpm" if zi < len(hz) else "",
        detail=SCHED_DETAIL[sc["kind"]],
        tss=round(h * IF * IF * 100),
        kcal=round(estimate_kcal(p, sc["sport"], dur, sc["dist_km"])) if dur else 0,
        ready=ready_txt,
        weather=weather,
        wear=what_to_wear(sc["sport"], sc["kind"], w) if w else [],
        bring=bring,
        fuel=fuel_session(p, sc["sport"], dur, IF, bool(hot)),
        advice=adv,
    )


def targets(p, race=None, pred=None):
    ftp, tp, css = p["ftp"], p["run_thr_pace"], p["css"]
    w = lambda a, b: f"{ftp * a:.0f}-{ftp * b:.0f} W"
    racew, race_run, has_brick, race_swim = w(0.75, 0.82), fd("pace", tp * 1.1), False, css + 4
    ratios = dict(css=css)  # race effort as a share of threshold, and the paces reps by distance are timed with
    for s in (pred or {}).get("segs", []):
        if s["kind"] == "leg" and s["sport"] == "Bike" and s.get("watts"):
            racew = f"{s['watts'] - ftp * .03:.0f}-{s['watts']:.0f} W"
            ratios["Bike"] = dict(race=max(0.68, min(1.05, s["watts"] / ftp)))
        if s["kind"] == "leg" and s["sport"] == "Run" and s.get("pace_s"):
            race_run = fd("pace", s["pace_s"])
            ratios.update(Run=dict(race=max(0.8, min(1.12, tp / s["pace_s"]))), race_pace=s["pace_s"])
        if s["kind"] == "leg" and s["sport"] == "Swim" and s.get("pace_s"):
            race_swim = s["pace_s"]
    if race:
        sp = [l["sport"] for l in race["legs"]]
        has_brick = any(a == "Bike" and b == "Run" for a, b in zip(sp, sp[1:]))
    hz = hr_zones(p)
    t = dict(
        z1w=f"{ftp * .55:.0f} W",
        z2w=w(0.56, 0.75),
        tempow=w(0.76, 0.90),
        ssw=w(0.88, 0.94),
        thrw=w(0.95, 1.05),
        racew=racew,
        vo2w=w(1.06, 1.2),
        easy=f"{fd('pace', tp * 1.14)}-{fd('pace', tp * 1.29)}",
        steady=fd("pace", tp * 1.1),
        thr=fd("pace", tp),
        vo2p=fd("pace", tp * 0.94),
        race_run=race_run,
        cssp=fd("swim", css),
        css_easy=fd("swim", css + 8),
        css_end=fd("swim", css + 5),
        race_swim=fd("swim", race_swim),
        ratios=ratios,
        carbs=f"{p['gut_carbs']:.0f}",
        hr2=f"{hz[1][1]:.0f}-{hz[1][2]:.0f} bpm",
        hr4=f"{hz[3][1]:.0f}-{hz[3][2]:.0f} bpm",
    )
    t["brick"] = f" Then a 15-30 min brick run @ {race_run}." if has_brick else ""
    return t


def race_tss(total_s):
    h = (total_s or 3600) / 3600
    IF = 0.95 if h < 1 else 0.85 if h < 2.5 else 0.78 if h < 5 else 0.68
    return h * IF * IF * 100


def goal_uids(p):
    """The goals the plan builds toward: plan_goal holds one uid, or several joined by commas."""
    return [u for u in str(p.get("plan_goal") or "").split(",") if u]


def pick_target(p, races, today):
    if p.get("plan_goal"):  # the plan is building toward goals, not a race
        return None
    upcoming = [r for r in races if dt.date.fromisoformat(r["date"]) >= today]
    chosen = next((r for r in upcoming if p.get("plan_race") and r.get("uid") == p.get("plan_race")), None)
    return chosen or next((r for r in upcoming if r["priority"] == "A"), None) or (upcoming[0] if upcoming else None)


def taper_weeks(p, total_s):
    if p.get("taper_weeks"):
        return int(p["taper_weeks"])
    h = (total_s or 3600) / 3600
    return 1 if h < 1.5 else 2 if h < 5 else 3


LOCK_KINDS = {"off": "Day off", "travel": "Travelling", "busy": "Busy", "event": "Life event"}


def sched_uid(ref):
    """Uid of the athlete-scheduled session a plan ref points at ("s:uid"), else None."""
    return ref[2:] if isinstance(ref, str) and ref.startswith("s:") else None


def is_theirs(ref):
    """Scheduled ("s:") and edited ("e:") sessions are the athlete's own: trims and day locks leave them alone."""
    return isinstance(ref, str) and ref[:2] in ("s:", "e:")


WEEK_MODES = ("Normal", "Busy", "Holiday", "Illness")
ASKS = ("say", "say_hints", "explain", "settings_index", "setup_from_log", "watch_plan")  # reads newer than some phones' bridge


def apply_weeks(weeks, cfgs, today):
    """Per-week modes and hour budgets over the generated sessions. Busy trims the week, Holiday keeps only the easy
    sessions at reduced length, and a budget drops the least intense sessions (never the longest) then scales to fit.
    (Illness is handled as a health issue in build_plan, so the return to training is graded.)"""
    by = {c["start"]: c for c in cfgs}
    for w in weeks:
        c = by.get(w["start"].isoformat())
        if not c or c["mode"] == "Illness":
            continue
        live = [s for s in w["sessions"] if s[1] != "Race" and not is_team(s) and not is_theirs(s[5]) and s[0] >= today]
        mode, f = c["mode"], {"Busy": 0.7, "Holiday": 0.6}.get(c["mode"], 1.0)
        if mode == "Holiday":
            for s in [s for s in live if s[2] and s[3] / (s[2] / 3600) > 55]:
                live.remove(s)
                w["sessions"].remove(s)
        for s in live if f < 1 else []:
            s[2], s[3], s[4] = s[2] * f, s[3] * f, s[4] + f" {mode} week: trimmed."
        w["target_s"] *= f
        budget = c["budget_h"]
        if not budget:
            continue
        hours = lambda: sum(s[2] for s in live) / 3600
        longest = max(live, key=lambda s: s[2], default=None)
        while hours() > budget * 1.25 and len(live) > 1:
            gone = min((s for s in live if s is not longest), key=lambda s: s[3] / ((s[2] or 1) / 3600))
            live.remove(gone)
            w["sessions"].remove(gone)
        if hours() > budget:
            k = budget / hours()
            for s in live:
                s[2], s[3], s[4] = s[2] * k, s[3] * k, s[4] + " Trimmed to your hours budget."
        w["target_s"] = min(w["target_s"], budget * 3600)


def ics_text(t):
    return str(t).replace("\\", "\\\\").replace(";", "\\;").replace(",", "\\,").replace("\n", "\\n")


def ics_fold(line):
    """RFC 5545 line folding: 75 octets a line, continuations start with a space, never inside a character."""
    out, cur, size = [], "", 0
    for ch in line:
        n = len(ch.encode())
        if size + n > (75 if not out else 74):
            out.append(cur)
            cur, size = "", 0
        cur, size = cur + ch, size + n
    return "\r\n ".join(out + [cur])


def build_ics(events, name=APP):
    """events: dicts with uid, summary, day (date) and either time (datetime) + dur_s or neither (all-day)."""
    stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    lines = ["BEGIN:VCALENDAR", "VERSION:2.0", f"PRODID:-//{APP}//Plan//EN", "CALSCALE:GREGORIAN"]
    lines.append("X-WR-CALNAME:" + ics_text(name))
    for e in events:
        lines += ["BEGIN:VEVENT", f"UID:{e['uid']}@endurancecoach", f"DTSTAMP:{stamp}", f"LAST-MODIFIED:{stamp}"]
        if e.get("time"):
            lines.append(f"DTSTART:{e['time']:%Y%m%dT%H%M%S}")  # floating: it is your clock time wherever you are
            m = max(1, round((e["dur_s"] or 1800) / 60))
            lines.append(f"DURATION:PT{m // 60}H{m % 60}M")
        else:
            lines += [f"DTSTART;VALUE=DATE:{e['day']:%Y%m%d}", f"DTEND;VALUE=DATE:{e['day'] + ONE:%Y%m%d}"]
        lines.append("SUMMARY:" + ics_text(e["summary"]))
        for key, field in (("desc", "DESCRIPTION"), ("where", "LOCATION")):
            if e.get(key):
                lines.append(f"{field}:" + ics_text(e[key]))
        lines.append("END:VEVENT")
    lines.append("END:VCALENDAR")
    return "\r\n".join(ics_fold(x) for x in lines) + "\r\n"


GOAL_KINDS = ("ftp", "run_thr_pace", "css", "time", "volume")
GOAL_SPORT = dict(ftp="Bike", run_thr_pace="Run", css="Swim")


def goal_title(g):
    if g["kind"] == "time":
        return f"{g['sport']} {leg_dist_ui(g['sport'], g['dist_km'])} {'km' if not imp() else 'mi'} in"
    names = {"ftp": "Raise FTP to", "run_thr_pace": "Run threshold pace of", "css": "Swim CSS of", "volume": "Train"}
    return names[g["kind"]]


def goal_fmt(g, v):
    k = g["kind"]
    if v is None:
        return "–"
    return {
        "ftp": f"{v:.0f} W",
        "run_thr_pace": fd("pace", v),
        "css": fd("swim", v),
        "volume": f"{v:.1f} h/week",
    }.get(k) or hms(v)


def goal_progress(g, cur, today):
    """Where a goal stands and, only when there is a rate worth reading, when it lands. Same rule as the rank
    projection: too little history or no movement toward it says so instead of guessing a date."""
    start, tgt = g["start_val"], g["target"]
    if cur is None:
        return dict(pct=0, reached=False, note="There isn't enough data to model this yet.")
    span = tgt - start
    reached = cur >= tgt if span > 0 else cur <= tgt
    pct = 100 if reached else 0 if not span else max(0, min(100, (cur - start) / span * 100))
    days = (today - dt.date.fromisoformat(g["start_date"])).days
    if reached:
        note = "Reached."
    elif days < 14:
        note = "Too early to project: it takes two weeks of change to read a rate."
    elif (cur - start) * span <= 0:
        note = "Not moving toward it yet, so there's no date to give."
    else:
        eta = today + dt.timedelta(days=(tgt - cur) / ((cur - start) / days))
        if (eta - today).days > 1825:
            note = "At this pace it is more than five years out, too far to call."
        else:
            late = g["by_date"] and eta.isoformat() > g["by_date"]
            note = f"At this pace: {eta:%b} {eta.day}, {eta.year}" + (
                "" if not g["by_date"] else ", after your date." if late else ", in time for your date."
            )
    return dict(pct=round(pct), reached=reached, note=note)


EDIT_FIELDS = ("date", "sport", "dur_s", "tss", "desc", "pinned", "group_info")
TUNING_KEYS = (
    "availability",
    "build_frac",
    "peak_weeks",
    "week_shape",
    "recovery_every",
    "recovery_cut",
    "ramp_style",
    "taper_weeks",
    "taper_floor",
    "race_week_pct",
    "strength_min",
    "plan_weeks",
    "weekly_hours",
    "peak_hours",
    "strength",
    "auto_adapt",
    *(TUNING_FIELDS := ("plan_start", "train_time", "team_on", "team_days", "team_min", "team_label", "team_sport",
                        "team_time")),
)
TUNING_RANGES = dict(
    weekly_hours=(1, 40, "your weekly hours"),
    peak_hours=(1, 40, "your peak hours"),
    build_frac=(0.2, 0.8, "the build point"),
    peak_weeks=(0, 8, "the peak weeks"),
    recovery_every=(0, 12, "the recovery week"),
    recovery_cut=(0, 60, "the recovery week drop"),
    taper_weeks=(0, 6, "the taper length"),
    taper_floor=(20, 100, "the week before the race"),
    race_week_pct=(10, 100, "race week volume"),
    strength_min=(10, 120, "the strength session length"),
    plan_weeks=(4, 52, "the plan length"),
    team_min=(10, 600, "the practice length"),
)


def clean_tuning(f):
    """The plan-shaping values in `f`, checked and typed, as (values, error). Unknown keys are dropped."""
    out = {}
    try:
        for k, v in f.items():
            if k not in TUNING_KEYS:
                continue
            if k == "availability":
                out[k] = {}
                for d, m in (v or {}).items():
                    if str(m).strip() != "":
                        m = float(m)
                        if not 0 <= m <= 600 or int(d) not in range(7):
                            raise ValueError("Check the minutes (0-600)")
                        out[k][str(int(d))] = m
            elif k == "week_shape":
                if v and not valid_shape(v):
                    raise ValueError("Pick a role for every day, and leave at least one to train")
                out[k] = {str(int(d)): r for d, r in v.items()} if v else {}
            elif k in ("strength", "auto_adapt", "team_on"):
                out[k] = bool(v)
            elif k == "team_days":
                out[k] = sorted({int(x) for x in (v or []) if 0 <= int(x) <= 6})
            elif k in ("train_time", "team_time"):
                out[k] = "%02d:%02d" % clock(v)
            elif k == "plan_start":
                out[k] = dt.date.fromisoformat(str(v)).isoformat()
            elif k == "team_label":
                out[k] = str(v or "").strip()[:40]
            elif k == "team_sport":
                if v not in LEG_SPORTS:
                    raise ValueError("Pick the practice sport")
                out[k] = v
            elif k == "ramp_style":
                if v not in ("linear", "stepped", "late"):
                    raise ValueError("Pick how the hours climb")
                out[k] = v
            else:
                lo, hi, what = TUNING_RANGES[k]
                x = float(v)
                if not lo <= x <= hi:
                    raise ValueError(f"Check {what} ({lo:g}-{hi:g})")
                out[k] = int(x) if k in ("peak_weeks", "recovery_every", "taper_weeks", "plan_weeks") else x
    except ValueError as e:
        return None, str(e) if str(e).startswith(("Check", "Pick")) else "Check the plan settings"
    except (TypeError, AttributeError):
        return None, "Check the plan settings"
    return out, None


def clean_change(c):
    """A what-if change cut down to the parts a scenario may hold, or None when it isn't one."""
    if not isinstance(c, dict):
        return None
    try:
        out = {}
        for e in (c.get("edits") or [])[:200]:
            row = {k: e[k] for k in EDIT_FIELDS if k in e}
            if row.get("date"):
                dt.date.fromisoformat(row["date"])
            out.setdefault("edits", []).append(dict(row, ref=str(e.get("ref") or "")))
        for l in (c.get("locks") or [])[:120]:
            dt.date.fromisoformat(l["date"])
            if l.get("kind") not in LOCK_KINDS:
                return None
            out.setdefault("locks", []).append(dict(date=l["date"], kind=l["kind"]))
        for d in (c.get("unlock") or [])[:120]:
            out.setdefault("unlock", []).append(dt.date.fromisoformat(d).isoformat())
        for w in (c.get("weeks") or [])[:60]:
            if dt.date.fromisoformat(w["start"]).weekday() != 0 or w.get("mode", "Normal") not in WEEK_MODES:
                return None
            b = float(w["budget_h"]) if w.get("budget_h") not in (None, "") else None
            out.setdefault("weeks", []).append(dict(start=w["start"], mode=w.get("mode", "Normal"), budget_h=b))
        prof, bad = clean_tuning(c.get("profile") or {})
        if bad:
            return None
        if prof:
            out["profile"] = prof
        if c.get("race_date"):
            out["race_date"] = dt.date.fromisoformat(c["race_date"]).isoformat()
    except (ValueError, TypeError, KeyError, AttributeError):
        return None
    return out or None


def change_summary(c):
    n = lambda k, one, many: f"{len(c[k])} {one if len(c[k]) == 1 else many}" if c.get(k) else None
    bits = [
        n("edits", "session change", "session changes"),
        n("locks", "blocked day", "blocked days"),
        n("unlock", "day freed", "days freed"),
        n("weeks", "week setting", "week settings"),
        "plan tuning" if c.get("profile") else None,
        f"race on {c['race_date']}" if c.get("race_date") else None,
    ]
    return " · ".join(b for b in bits if b)


def apply_locks(weeks, locks, today):
    """A locked day can't hold the plan's own sessions: each moves to the emptiest open day that week, else goes.
    Days already gone are left alone, and nothing moves onto one."""
    locked = {l["date"] for l in locks}
    for w in weeks:
        days = [w["start"] + ONE * k for k in range(7)]
        for d in [d for d in days if d.isoformat() in locked and d >= today]:
            for s in [s for s in w["sessions"] if s[0] == d and s[1] != "Race" and not is_theirs(s[5])]:
                w["sessions"].remove(s)
                if is_team(s):
                    continue
                load = lambda x: sum(1 for y in w["sessions"] if y[0] == x)
                free = sorted(  # an empty day first, else the least loaded: the week keeps its training
                    (x for x in days if x >= today and x.isoformat() not in locked),
                    key=lambda x: (load(x), abs((x - d).days), x),
                )
                if free:
                    s[0], s[4] = free[0], s[4] + f" Moved off {d:%A}, which you've blocked."
                    w["sessions"].append(s)


def apply_edits(weeks, edits, last_day, alias=None, orphans=None, today=None, shelved=None):
    """Athlete edits over the generated plan. `src` names the generated session an edit replaces (a missing one is
    reported in `orphans`, not applied: the plan moved on); no `src` adds a session. Blank fields inherit from the
    session being replaced. `alias` maps the older date-based refs onto today's."""
    for e in edits:
        src = e["src"]
        old = next((s for w in weeks for s in w["sessions"] if src and s[5] == src), None)
        if src and not old and alias and src in alias:
            src = alias[src]
            old = next((s for w in weeks for s in w["sessions"] if s[5] == src), None)
        if e["src"] and not old:
            if orphans is not None and e["date"] and e["date"] >= (today or dt.date.today()).isoformat():
                orphans.append(e)
            continue
        if old:
            next(w for w in weeks if old in w["sessions"])["sessions"].remove(old)
        if not e["date"]:
            if shelved is not None:  # skipped, not gone: the shelf shows it and a drop on a day brings it back
                shelved.append((e, old))
            continue
        d = dt.date.fromisoformat(e["date"])
        wk = next((w for w in weeks if w["start"] <= d < w["start"] + 7 * ONE), None)
        if not wk or d > last_day or any(s[1] == "Race" and s[0] == d for w in weeks for s in w["sessions"]):
            continue
        sport = e["sport"] or (old[1] if old else "Run")
        dur = e["dur_s"] if e["dur_s"] is not None else (old[2] if old else 3600.0)
        if e["tss"] is not None:
            tss = e["tss"]
        elif old:
            tss = old[3] * dur / old[2] if old[2] else old[3]
        else:
            tss = dur / 3600 * 0.65**2 * 100  # an added session with no stated load counts as easy aerobic
        desc = e["desc"] or (old[4] if old else f"{sport} (added)")
        wk["sessions"].append([d, sport, dur, tss, desc, "e:" + e["uid"]])


def shelf_rows(shelved, today):
    """Sessions the athlete set aside, newest first: what they were, and whether the plan or they made them."""
    out = []
    for e, old in reversed(shelved):
        if e["group_info"] == "copy":  # stepped aside by Copy week: the copy replaced it, so nothing to restore
            continue
        if old and old[0] < today - dt.timedelta(days=14):
            continue  # an old skip is history, not something to put back
        sport = old[1] if old else e["sport"] or "Run"
        dur = old[2] if old else e["dur_s"] or 3600.0
        tss = old[3] if old else e["tss"] if e["tss"] is not None else dur / 3600 * 0.65**2 * 100
        out.append(
            dict(
                uid=e["uid"],
                ref="e:" + e["uid"],
                sport=sport,
                dur=hms(dur),
                dur_s=dur,
                tss=round(tss),
                desc=old[4] if old else e["desc"] or f"{sport} (added)",
                was=old[0].isoformat() if old else None,
            )
        )
    return out[:12]


def orphan_row(e):
    """An edit whose generated session is gone, as a line the athlete can read."""
    bits = (e["src"] or "").split("|")
    sport = bits[-2] if len(bits) >= 3 else "Session"
    return dict(uid=e["uid"], date=e["date"], sport=sport)


def fmt_dur(sec):
    m = round(sec / 300) * 5  # to the nearest five minutes: these are targets, not measurements
    return f"{m // 60}h{m % 60:02d}" if m >= 60 else f"{m} min"


SET_RE = re.compile(
    r"(\d+)(?:-(\d+))? ?x ?(\d+)(?:-\d+)?(?: ?(min|s|m)\b)?"
    r"(?: ?@ ?(\d+:\d\d/(?:mi|km|100m|100yd)|\d+(?:-\d+)? W))?"
)
REST_RE = re.compile(r"(\d+(?:\.\d+)?) ?(s|min) (?:jog|rest|easy|recover)")
PACE_M = {"mi": 1609.344, "km": 1000.0, "100m": 100.0, "100yd": 91.44}
WARM = dict(Run=900, Bike=900, Swim=600)
COOL = dict(Run=600, Bike=600, Swim=300)


def parse_sets(desc, sport):
    """The reps in an interval session's text, timed: how long each lasts (from the pace when it is set by distance),
    the rest, and the warm-up and cool-down around them. None when the text has no reps it can time."""
    if re.search(r"inside an|rest Z2|otherwise|^(Long|Endurance|Easy|Shorter long)", desc):
        return None  # the reps sit inside a longer session whose length is not theirs
    ms = list(SET_RE.finditer(desc))
    sets = []
    for k, m in enumerate(ms):
        n, n_hi, d, u, tgt = m.group(1), m.group(2), int(m.group(3)), m.group(4), m.group(5)
        pace = tgt if tgt and ":" in tgt else None
        pm = None
        if pace:
            clock, per = pace.split("/")
            pm = parse_clock(clock) / PACE_M[per]
        u = u or ("m" if sport == "Swim" else None)
        if u is None or (u == "m" and pm is None) or int(n) < 1:
            continue
        work = d * pm if u == "m" else d * (60 if u == "min" else 1)
        dist = d if u == "m" else (work / pm if pm else None)
        win = desc[m.end() : ms[k + 1].start() if k + 1 < len(ms) else len(desc)].split(". ")[0]
        r = REST_RE.search(re.sub(r"then \d+ min easy", "", win))
        rest = float(r.group(1)) * (60 if r.group(2) == "min" else 1) if r else min(max(work, 60), 180)
        sets.append(
            dict(
                n=int(n), n_hi=int(n_hi) if n_hi else None, d=d, unit=u, work_s=round(work), dist_m=dist, target=tgt,
                pace=pace, rest_s=round(rest), rest_stated=bool(r),
            )
        )
    if not sets:
        return None
    w = re.search(r"(\d+) min warm-up", desc)
    e = re.search(r"then (\d+) min easy", desc)
    warm, cool = int(w.group(1)) * 60 if w else WARM.get(sport, 900), COOL.get(sport, 600)
    extra = int(e.group(1)) * 60 if e else 0
    main = sum(s["n"] * (s["work_s"] + s["rest_s"]) for s in sets) - sets[-1]["rest_s"]
    return dict(sets=sets, warm_s=warm, cool_s=cool, extra_s=extra, main_s=main, total_s=warm + main + cool + extra)


def set_rows(desc, sport):
    """parse_sets as lines a person can follow: what to do, rep by rep, and how long each part takes."""
    ps = parse_sets(desc, sport)
    if not ps:
        return None
    rows = [dict(label="Warm-up", text=f"{round(ps['warm_s'] / 60)} min easy, with a few strides or pick-ups")]
    for k, s in enumerate(ps["sets"], 1):
        n = f"{s['n']}-{s['n_hi']}" if s["n_hi"] else str(s["n"])
        yd = bool(s["pace"]) and s["pace"].endswith("yd")
        one = f"{s['d']} {'yd' if yd else 'm'}" if s["unit"] == "m" else hms(s["work_s"])
        each = [f"{hms(s['work_s'])} each"] if s["unit"] == "m" else []
        if s["unit"] != "m" and s["dist_m"] and s["pace"] and s["pace"].endswith(("mi", "km")):
            mi = s["pace"].endswith("mi")
            each = [f"about {s['dist_m'] / (1609.344 if mi else 1000):.2f} {'mi' if mi else 'km'} each"]
        rest = f"{hms(s['rest_s'])} {'rest' if s['rest_stated'] else 'easy'} between"
        whole = hms(s["n"] * (s["work_s"] + s["rest_s"]) - s["rest_s"])
        head = f"{n} x {one}" + (f" @ {s['target']}" if s["target"] else "")
        rows.append(
            dict(
                label=f"Set {k}" if len(ps["sets"]) > 1 else "Main set",
                text=" · ".join([head, *each, rest, f"set {whole}"]),
            )
        )
    if ps["extra_s"]:
        rows.append(dict(label="Finish", text=f"{round(ps['extra_s'] / 60)} min easy"))
    rows.append(dict(label="Cool-down", text=f"{round(ps['cool_s'] / 60)} min easy"))
    return dict(rows=rows, total_s=ps["total_s"])


def session_timer(desc, sport):
    """The interval timer's setup for a planned session with one set of reps, so Start runs exactly what the plan
    says. None for anything else. ponytail: one set only; several sets would need the timer to chain them."""
    ps = parse_sets(desc, sport)
    if not ps or len(ps["sets"]) != 1:
        return None
    s = ps["sets"][0]
    clock = lambda x: f"{int(x) // 60}:{int(x) % 60:02d}"
    out = dict(sport=sport, by="time", reps=s["n"], work=clock(s["work_s"]), rest=s["rest_s"],
               warm=round(ps["warm_s"] / 60), cool=round((ps["cool_s"] + ps["extra_s"]) / 60))
    if s["unit"] == "m":  # reps by distance: the lap ends each one, the pace gives the time to aim for
        yd = (s["pace"] or "").endswith("yd")
        out.update(by="dist", dist=s["d"], unit="yd" if yd else "m", target=clock(s["work_s"]) if s["pace"] else "")
    return out


# ---- a session as steps, for something else to run: the Workout app on a watch, a widget, the Lock Screen
_TGT = (r"(?:(?P<p1>\d+:\d\d)/(?P<per>km|mi|100m|100yd)(?:-(?P<p2>\d+:\d\d)/(?:km|mi|100m|100yd))?"
        r"|(?P<w1>\d+)(?:-(?P<w2>\d+))? W)")
_SPAN = r"(?P<d>\d+(?:\.\d+)?)(?:-\d+)? ?(?P<u>min|s|m)\b"


def step_target(text, sport):
    """dict(pace=[quick, slow] in s/km, watts=[low, high]) from the first target in a piece of session text. A single
    pace gets the couple of percent either side that a GPS watch wobbles by anyway."""
    m = re.search(_TGT, text or "")
    if not m:
        return {}
    if m["w1"] and re.search(r"under \d+ W", text):
        return dict(watts=[0, int(m["w1"])])
    if m["w1"]:
        lo = int(m["w1"])
        return dict(watts=[lo, int(m["w2"])] if m["w2"] else [round(lo * 0.95), round(lo * 1.05)])
    per = 1000 / PACE_M[m["per"]]
    a = parse_clock(m["p1"]) * per
    b = parse_clock(m["p2"]) * per if m["p2"] else a
    return dict(pace=[round(min(a, b) * (1 if m["p2"] else 0.975), 1), round(max(a, b) * (1 if m["p2"] else 1.025), 1)])


def session_steps(desc, sport, dur_s):
    """A planned session as blocks of steps: [{n, steps: [{kind, secs or m, pace?, watts?}]}], in order. Kinds are warm,
    work, rest, easy and cool. Every session has at least one step, and the easy parts are sized so that the whole is as
    long as the plan says: the work is what the text spells out, the rest of the time goes around it."""
    text = re.split(r"\s(?:Length: |Fuel |Then a \d|Carb load)", planned_text(desc or ""))[0]
    dur = max(300.0, float(dur_s or 0))
    yards = 0.9144 if "/100yd" in text else 1
    span = lambda m: dict(m=float(m["d"]) * yards) if m["u"] in ("m", "") else dict(
        secs=float(m["d"]) * (60 if m["u"] == "min" else 1))
    work = lambda what, **k: dict(kind="work", **what, **k)
    secs_in = lambda s: s.get("secs") or s["m"] / 1000 * (sum(s["pace"]) / 2 if s.get("pace") else {
        "Swim": 1250, "Bike": 130}.get(sport, 330))
    length = lambda bs: sum(b["n"] * sum(secs_in(s) for s in b["steps"]) for b in bs)

    def repeat(n, hard, rest):  # the last rep runs into the easy part, so it has no rest of its own
        if n < 2 or not rest:
            return [dict(n=max(1, n), steps=[hard])]
        return [dict(n=n - 1, steps=[hard, dict(kind="rest", secs=float(rest))]), dict(n=1, steps=[hard])]

    core, tail = [], None  # tail: easy seconds the text itself puts at the end
    ps = parse_sets(text, sport)
    alt = re.search(rf"(\d+) x \({_SPAN}[^,]*,\s*(\d+) (min|s)([^)]*)\)", text)
    stride = re.search(r"(\d+) x (\d+) s (?:strides|high-cadence|hill)", text)
    inner = re.search(rf"(\d+) ?x ?{_SPAN}", text)
    if sport == "Swim" and not inner:  # swim sets leave the metres unsaid: "3 x 400 steady @ 2:13/100m"
        inner = re.search(r"(\d+) ?x ?(?P<d>\d{2,4})(?P<u>)\b", text)
    last = re.search(rf"last {_SPAN}([^.]*)", text)
    mid = re.search(rf"middle {_SPAN}([^.]*)|then {_SPAN.replace('?P<d>', '').replace('?P<u>', '')} (@[^.]*)", text)
    block = re.search(rf"^(?:[^:.]*: )?{_SPAN}(?P<rest>[^.]*)", text)
    if ps:
        for k, s in enumerate(ps["sets"]):
            what = dict(m=float(s["d"]) * yards) if s["unit"] == "m" else dict(secs=float(s["work_s"]))
            core += repeat(s["n"], work(what, **step_target(s["target"], sport)), s["rest_s"])
            if k + 1 < len(ps["sets"]):
                core.append(dict(n=1, steps=[dict(kind="easy", secs=float(ps["extra_s"] or 300))]))
        tail = ps["extra_s"] if len(ps["sets"]) == 1 and ps["extra_s"] else None
    elif alt:
        second = float(alt[4]) * (60 if alt[5] == "min" else 1)
        two = step_target(alt[6], sport)
        core = [dict(n=int(alt[1]), steps=[work(span(alt), **step_target(alt[0].split(",")[0], sport)), dict(
            kind="work" if two else "rest", secs=second, **two)])]
    elif stride:
        core = repeat(int(stride[1]), work(dict(secs=float(stride[2]))), 60)
        tail = 0 if re.search(r"at the end|finishing with", text) else 300
    elif inner:
        after = text[inner.end():]
        rest = REST_RE.search(after)
        long_rep = secs_in(span(inner)) >= 240
        rest = float(rest[1]) * (60 if rest[2] == "min" else 1) if rest else 30 if sport == "Swim" else (
            180 if long_rep else 90)
        core = repeat(int(inner[1]), work(span(inner), **step_target(after[:40], sport)), rest)
        if sport == "Swim":
            tail = 300
    elif last:
        whole = re.search(rf"^(?:[^:.]*: ){_SPAN} @", text)
        end = work(span(last), **step_target(last[0], sport))
        if whole:  # "Tempo: 45 min @ 5:30/km, the last 5 building to 5:00/km"
            first = dict(span(whole), secs=max(60.0, span(whole)["secs"] - secs_in(end)))
            core = [dict(n=1, steps=[work(first, **step_target(text, sport))]), dict(n=1, steps=[end])]
        else:
            core, tail = [dict(n=1, steps=[end])], 0
    elif re.search(r"the last (\d+) building", text) and block:
        fin = float(re.search(r"the last (\d+) building", text)[1]) * 60
        lead, close = text.split("the last", 1)
        core = [dict(n=1, steps=[work(dict(secs=max(60.0, span(block)["secs"] - fin)), **step_target(lead, sport))]),
                dict(n=1, steps=[work(dict(secs=fin), **step_target(close, sport))])]
    elif mid:
        m = re.search(rf"(?:middle|then) {_SPAN}([^.]*)", text)
        core = [dict(n=1, steps=[work(span(m), **step_target(m[0], sport))])]
        if "first hour easy" in text:
            tail = max(0.0, dur - 3600 - length(core))
    elif block and re.search(r"building from", block["rest"]):
        a, b = re.findall(r"\d+:\d\d/(?:km|mi)", block["rest"])[:2]
        core = [dict(n=1, steps=[work(span(block), **step_target(f"{b}-{a}", sport))])]
        fin = re.search(r"then (\d+) min easy", text)
        tail = float(fin[1]) * 60 if fin else None
    elif block and re.search(r"inside an|continuous", text) and re.search(_TGT, block["rest"]):
        core = [dict(n=1, steps=[work(span(block), **step_target(block["rest"], sport))])]
    elif re.search(r"with \d+ min @", text):
        m = re.search(rf"with {_SPAN}([^.]*)", text)
        core = [dict(n=1, steps=[work(span(m), **step_target(m[0], sport))])]
    # the pace of the easy part is only known when the text opens with it: "Long run Z2 @ 5:42/km-6:27/km, last ..."
    opening = re.split(r" with |, (?:last|middle|first|then)|: ", text)[0]
    easy = step_target(opening, sport) if re.match(r"Easy|Long|Endurance|Recovery|Shorter|Shakeout", text) else {}
    if not core:
        return [dict(n=1, steps=[dict(kind="easy", secs=float(round(dur / 60) * 60), **easy)])]
    left = max(0.0, dur - length(core))
    if tail is None:
        tail = min(left * 0.4, 600.0 if sport != "Swim" else 300.0) if left < 2700 else left * 0.35
    tail = min(float(tail), left)
    lead = left - tail
    out = list(core)
    soft = lambda kind, s: dict(kind=kind if s <= 1500 else "easy", secs=float(max(60, round(s / 60) * 60)), **easy)
    if lead >= 60:
        out.insert(0, dict(n=1, steps=[soft("warm", lead)]))
    if tail >= 60:
        out.append(dict(n=1, steps=[soft("cool", tail)]))
    return out


WATCH_SPORTS = ("Run", "Bike", "Swim", "Walk", "Hike", "Row")


def step_shape(blocks, sport="Run"):
    """session_steps flattened to [seconds, 0-3 how hard], for drawing it small."""
    lvl = dict(warm=0, cool=0, rest=0, easy=1, work=3)
    per_m = {"Swim": 1.25, "Bike": 0.13}.get(sport, 0.33)
    secs = lambda s: s.get("secs") or s["m"] * (sum(s["pace"]) / 2000 if s.get("pace") else per_m)
    return [[round(secs(s)), lvl[s["kind"]]] for b in blocks for _ in range(b["n"]) for s in b["steps"]]


def watch_alert(p, sport, step, mode):
    """The one thing a watch should buzz about in a step: its pace, its power or a heart rate range, never two."""
    if step["kind"] != "work":
        return {}  # easy running drifts and coasting reads as zero watts: a buzz there would only be switched off
    if mode == "none":
        return {}
    tgt = {k: step[k] for k in ("pace", "watts") if step.get(k)}
    if mode == "target" and tgt:
        return tgt
    thr = p["run_thr_pace"] / (sum(step["pace"]) / 2) if step.get("pace") and sport == "Run" else (
        sum(step["watts"]) / 2 / p["ftp"] if step.get("watts") and p["ftp"] else None)
    # heart rate lags by a minute or more, so it says nothing useful about short or very hard reps
    if thr is None or thr > 1.03 or (step.get("secs") or 999) < 240:
        return {}
    lo, hi = (0.95, 1.03) if thr >= 0.93 else (0.87, 0.96)
    return dict(hr=[round(p["lthr"] * lo), round(p["lthr"] * hi)])


# ---- key sessions: how much work, then how it is cut up
# The most work at an intensity worth doing in one session, as (share of the week's minutes in that sport, least, most).
# The running shares are the usual coaching limits: about a tenth of the week at threshold, less at VO2max pace.
# Sizing from the athlete's own week is what makes a three-hour runner's threshold day 3 x 4 min and a ten-hour
# runner's 3 x 15, where a fixed list gave both the same session.
DOSE = {
    "threshold": {"Run": (0.10, 10, 45), "Bike": (0.13, 15, 60), "*": (0.13, 12, 45)},
    "vo2": {"Run": (0.07, 6, 24), "Bike": (0.065, 9, 25), "*": (0.08, 9, 24)},
    "steady": {"Run": (0.16, 12, 60), "*": (0.2, 15, 60)},
    "sweet spot": {"Bike": (0.20, 20, 75)},
    "tempo": {"Bike": (0.28, 20, 90)},
    "hills": {"Run": (0.045, 4, 11)},
    "race": {"Run": (0.14, 12, 55), "Bike": (0.26, 20, 100), "*": (0.18, 15, 60)},
}
WORK_RATIO = {  # what each kind of work is done at, on the scale a logged session is scored on
    "Run": {"threshold": 1.0, "vo2": 1.06, "steady": 0.91, "hills": 1.02, "race": 0.93},
    "Bike": {"threshold": 1.0, "vo2": 1.13, "sweet spot": 0.91, "tempo": 0.83, "race": 0.79},
    "Swim": {"threshold": 1.0, "steady": 0.96, "race": 0.97},
    "*": {"threshold": 0.98, "vo2": 1.08, "steady": 0.84, "race": 0.92},
}
PLAN_EASY = {  # the easy part of each session, same scale; anything else is its sport's EASY_RATIO
    "bike_easy": 0.58, "bike_end": 0.68, "bike_mid": 0.69, "long_bike": 0.69, "swim_easy": 0.86, "swim_q": 0.87,
    "swim_end": 0.91, "swim_long": 0.91, "run_strides": 0.82,
}
# The most of a week's endurance time that is not easy. Four fifths easy is the shape the coach asks for, so the plan
# has to keep to it: a race block may lean a little harder, never so far that doing the plan earns a warning.
WORK_BUDGET = {"Base": 0.19, "Build": 0.23, "Peak": 0.25}
REP_MIN = (3, 4, 5, 6, 8, 10, 12, 15, 20, 25, 30)


def dose(zone, sport, week_min, q):
    """Minutes of work: 72% of what the week can carry in a block's first session, all of it by the last."""
    share, lo, hi = DOSE[zone].get(sport) or DOSE[zone]["*"]
    return min(hi, max(lo, week_min * share)) * (0.72 + 0.28 * q)


def cut(minutes, q, longest=30, reps=None):
    """Work cut into reps: about five shorter ones early in a block, two or three long ones by its end. Never more
    than a tenth over the minutes asked for: rounding up is how a safe dose stops being one."""
    want = reps or 5 - 2.4 * q
    best = min(
        ((n, x) for x in REP_MIN if x <= longest for n in range(2, 9) if n * x <= minutes * 1.1),
        key=lambda c: abs(c[0] * c[1] - minutes) / minutes * 4 + abs(c[0] - want) / want,
        default=(2, REP_MIN[0]),
    )
    return best


def rest_for(size):
    return "90 s" if size <= 6 else f"{min(5, max(2, round(size / 5)))} min"


def swim_reps(metres, size):
    return max(3, round(metres / size))


def plan_load(sport, dur_s, work_s=0, ratio=0.0, easy=None):
    """TSS a planned session will log if it is done as written: the easy part and the work part combined the way
    estimate_tss scores them. One scale for planned and done is what makes "under plan" mean something."""
    if dur_s <= 0:
        return 0.0
    easy = easy or EASY_RATIO.get(sport, 0.68)
    work = min(work_s, dur_s * 0.95)
    r = (((dur_s - work) * easy**4 + work * (ratio or easy) ** 4) / dur_s) ** 0.25
    return dur_s / 3600 * r ** (3 if sport == "Swim" else 2) * 100


def key_session(key, sport, phase, idx, q, dur, week_min, cls, race_s, ratios, scale=1.0):
    """The work in one session: dict(text, work_s, r, zone), or None when it is an easy one the catalog describes.
    `idx` counts the block's sessions of this kind (it picks the format), `q` is how far through the block it is
    (0 to 1, it sets the size), `cls` the length of the race's run leg ("short", "mid" or ""), and `scale` trims it to
    the week's budget for hard work (WORK_BUDGET)."""
    if phase not in ("Base", "Build", "Peak"):
        return None
    R = {**WORK_RATIO["*"], **WORK_RATIO.get(sport, {}), **ratios.get(sport, {})}
    room = dur / 60  # minutes the week gave this session; the work never fills more than about half of it
    amount = lambda zone, most=0.55: max(4.0, min(dose(zone, sport, week_min, q), max(room, 30) * most) * scale)
    make = lambda text, zone, mins, r=None: dict(text=text, zone=zone, work_s=mins * 60, r=r or R[zone])
    whole = lambda m, to=5: max(to, round(m / to) * to)
    fuel = " Practise fueling." if room >= 75 else ""

    if key == "run_q" and phase == "Base":
        k = idx % 4
        if k == 1:
            n = max(6, min(16, round(amount("vo2"))))
            return make(f"Fartlek: {n} x (1 min @ {{thr}}, 1 min easy) after a 15 min warm-up.", "threshold", n)
        if k == 3:
            n = 6 + round(4 * q)
            return make(f"Hill sprints: {n} x 12 s all-out uphill with full recovery, then 20 min easy.",
                        "hills", n * 0.2)
        secs = 60 if k == 0 else 45
        n = max(4, round(amount("hills") * 60 / secs))
        end = "Builds strength and economy." if k == 0 else "Drive the knees, stay tall."
        steep = "uphill" if k == 0 else "steep uphill"
        return make(f"Hills: {n} x {secs} s {steep} hard, jog down. {end}", "hills", n * secs / 60)
    if key == "run_q" and phase == "Build":
        w = amount("threshold")
        if idx % 3 == 2:
            m = whole(w * 1.35)
            return make(f"Progression: {m} min building from {{steady}} to {{thr}}, then 10 min easy.",
                        "threshold", m, 0.955)
        n, L = cut(w, q, 20)
        name = "Cruise intervals" if L <= 6 else "Threshold"
        return make(f"{name}: {n} x {L} min @ {{thr}}, {rest_for(L)} jog.", "threshold", n * L)
    if key in ("run_q", "run_tempo") and phase == "Peak":
        k, share = idx % 4 if key == "run_q" else 1 + 2 * (idx % 2), {"short": 0.45, "mid": 0.75}.get(cls, 1.0)
        w, v = amount("race") * share, amount("vo2")
        if k == 0:
            L = 2 if v < 8 else 3 if q < 0.7 else 4
            n = max(3, round(v / L))
            return make(f"VO2 sharpening: {n} x {L} min @ {{vo2p}}, {max(1, L - 1)} min jog.", "vo2", n * L)
        name = "Race-pace blocks" if key == "run_q" else "Race-pace run"
        if cls == "short":  # reps by distance, 1.6 to 3.6 km of them
            size = 400 if k == 1 else 800 if key == "run_q" else 300
            n = max(3, round((1600 + 2000 * q) * (0.8 if key == "run_tempo" else 1) / size))
            work, rest = n * size / 1000 * ratios.get("race_pace", 240) / 60, "90 s" if size <= 400 else "2 min"
            if k == 2:
                return make(f"Mixed: 3 x 2 min @ {{vo2p}}, {n} x {size} m @ {{race_run}}, easy jog between.",
                            "race", 6 + work)
            return make(f"Race-pace reps: {n} x {size} m @ {{race_run}}, {rest} jog.", "race", work)
        if k == 2:
            n, L = max(3, round(w * 0.55 / (4 if cls else 5))), 4 if cls else 5
            return make(f"Mixed: 3 x 2 min @ {{vo2p}}, {n} x {L} min @ {{race_run}}, easy jog between.",
                        "race", 6 + n * L)
        if cls == "mid" and k == 1 and key == "run_q":
            n = max(3, round(w * 60 / ratios.get("race_pace", 300)))
            return make(f"Race-pace blocks: {n} x 1000 m @ {{race_run}}, 90 s jog.",
                        "race", n * ratios.get("race_pace", 300) / 60)
        n, L = cut(w, q, 12 if cls else 20, None if k == 1 else 2.2)
        return make(f"{name}: {n} x {L} min @ {{race_run}}, {rest_for(L)} jog.", "race", n * L)
    if key == "run_tempo":
        w = amount("steady", 0.6)
        if phase == "Base":
            m, half = whole(w), max(5, round(w / 2))
            return [
                make(f"Steady: {m} min @ {{steady}} inside an easy run.", "steady", m),
                make(f"Steady: 2 x {half} min @ {{steady}}, 3 min easy between, inside an easy run.",
                     "steady", 2 * half),
                make(f"Long steady: {m} min @ {{steady}} inside an easy run, nothing harder.", "steady", m),
            ][idx % 3]
        n, L = cut(w, q, 20)
        k, m = max(3, round(w / 5)), whole(w)
        return [
            make(f"Tempo: {m} min @ {{steady}}, the last 5 building to {{thr}}, inside an easy run.",
                 "steady", m, 0.925),
            make(f"Tempo intervals: {n} x {L} min @ {{steady}}, {rest_for(L)} jog.", "steady", n * L),
            make(f"Alternating: {k} x (3 min @ {{thr}}, 2 min @ {{steady}}) inside an easy run.",
                 "threshold", 5 * k, 0.965),
            make(f"Tempo: {m} min @ {{steady}} on a flat or rolling route, inside an easy run.", "steady", m),
        ][idx % 4]
    if key == "long_run" and phase != "Base":
        if phase == "Build" or cls == "short":
            m = whole(room * (0.14 + 0.14 * q) * scale)
            n, L = cut(m, q, 15, 3)
            return [
                make(f"Long run Z2 @ {{easy}}, last {m} min @ {{steady}}.{fuel}", "steady", m),
                make(f"Long run Z2 @ {{easy}}, with {n} x {L} min @ {{steady}} in the middle, easy between.",
                     "steady", n * L),
                make(f"Long run Z2 @ {{easy}}, last {m} min building to {{steady}}.{fuel}", "steady", m, 0.88),
            ][idx % 3]
        m = min(room * (0.12 + 0.10 * q if cls else 0.20 + 0.17 * q), (race_s or 1e9) / 60 * 0.45) * scale
        kit = " Rehearse race shoes, kit and gels." if room >= 75 else " Rehearse race shoes and kit."
        n, L = cut(m, q, 10 if cls else 25, 3)
        if idx % 3 == 2:
            return make(f"Long run Z2 @ {{easy}}, last {whole(m)} min @ {{race_run}}.{kit}", "race", whole(m))
        return make(f"Long run with {n} x {L} min @ {{race_run}}, easy between.{kit}", "race", n * L)

    if key == "bike_q" and phase == "Base":
        n, L = cut(amount("sweet spot"), q, 30)
        if idx % 4 == 3:
            k = max(3, round(n * L * 0.8 / 5))
            return make(f"Cadence work: {k} x 5 min @ {{ssw}} alternating 80 and 100+ rpm, 3 min easy.",
                        "sweet spot", 5 * k)
        return make(f"Sweet spot: {n} x {L} min @ {{ssw}}, {max(3, round(L / 3))} min easy between.",
                    "sweet spot", n * L)
    if key == "bike_q" and phase == "Build":
        if idx % 4 == 3:
            v = amount("vo2")
            L = 3 if q < 0.5 else 4
            n = max(3, round(v / L))
            return make(f"VO2: {n} x {L} min @ {{vo2w}}, {L} min easy.", "vo2", n * L)
        w = amount("threshold")
        if idx % 4 == 2:
            n = max(2, round(w * 1.15 / 12))
            return make(f"Over-unders: {n} x 12 min alternating 2 min @ {{ssw}} and 1 min just over FTP, 5 min easy.",
                        "threshold", 12 * n, 0.96)
        n, L = cut(w, q, 20)
        return make(f"Threshold: {n} x {L} min @ {{thrw}}, {max(3, round(L / 2.5))} min easy.", "threshold", n * L)
    if key == "bike_q":
        n, L = cut(amount("race", 0.5), q, 30, 3 - q)
        top = [f"then 5 min easy and {2 + round(2 * q)} x 3 min @ {{vo2w}}", "then 3 x 1 min hard"][idx % 2]
        return make(f"Race-specific: {n} x {L} min @ {{racew}}, 5 min easy, {top}.",
                    "race", n * L + 8, R["race"] + 0.05)
    if key == "bike_mid" and phase != "Base":
        n, L = cut(amount("tempo" if phase == "Build" else "race", 0.5), q, 45, 3 - q)
        if phase == "Peak":
            end = ["Rehearse race fueling.", "Race position the whole time."][idx % 2]
            return make(f"Endurance with {n} x {L} min @ {{racew}}. {end}", "race", n * L)
        return make(f"Tempo: {n} x {L} min @ {{tempow}}, 5 min easy.{[' Race position.', ''][idx % 2]}", "tempo", n * L)
    if key == "bike_end" and phase != "Base":
        n, L = cut(amount("tempo", 0.4) * 0.7, q, 20, 3)
        what = "tempo {tempow}" if phase == "Build" else "{racew}"
        return make(f"Endurance ride with {n} x {L} min @ {what}, 5 min easy.",
                    "tempo" if phase == "Build" else "race", n * L)
    if key == "long_bike" and phase != "Base":
        carbs = "{brick} Fuel {carbs} g carbs/h."
        m = room * (0.16 + 0.14 * q if phase == "Build" else 0.30 + 0.16 * q) * scale
        n, L = max(2, round(m / whole(m / (3 - q)))), whole(m / (3 - q))
        if phase == "Peak":
            split = idx % 2 == 0
            how = f"with {n} x {L} min @ {{racew}}" if split else f"middle {whole(m)} min @ {{racew}}"
            text = f"Race simulation: long ride{' ' if split else ', '}{how}.{{brick}} Full race kit + nutrition."
            return make(text, "race", n * L if split else whole(m))
        return [
            make(f"Long ride Z2, last {whole(m)} min @ {{racew}}." + carbs, "race", whole(m)),
            make(f"Long ride Z2 with {n} x {L} min @ {{racew}}, 10 min easy between." + carbs, "race", n * L),
            make(f"Long ride Z2, first hour easy, then {whole(m)} min @ {{tempow}}." + carbs, "tempo", whole(m)),
        ][idx % 3]

    if key in ("swim_q", "swim_end", "swim_long"):
        css = ratios.get("css", 110)
        pace, frac = {"swim_q": (css, 0.40 + 0.14 * q), "swim_end": (css + 5, 0.66), "swim_long": (css + 6, 0.80)}[key]
        metres = dur * frac / pace * 100 * (scale if key == "swim_q" else 1)
        done = lambda n, size: n * size * pace / 6000
        if key == "swim_q" and phase == "Peak":
            size, rest = [(400, 45), (200, 30), (300, 40)][idx % 3]
            n = swim_reps(metres, size)
            return make(f"Race-pace set: {n} x {size} @ {{race_swim}}, {rest} s rest. Sight every 6-8 strokes.",
                        "race", done(n, size))
        if key == "swim_q":
            sets = [(100, 15), (150, 20), (200, 20)] if phase == "Base" else [
                (200, 20), (300, 25), (100, 10), (400, 30)]
            size, rest = sets[idx % len(sets)]
            n = swim_reps(metres, size)
            hold = " Hold the stroke count." if idx % 2 else ""
            return make(f"CSS set: {n} x {size} @ {{cssp}}, {rest} s rest.{hold}", "threshold", done(n, size))
        size = [400, 500, 300][idx % 3] if key == "swim_end" else [800, 500, 1000][idx % 3]
        n = max(2, round(metres / size))
        at = "{css_easy}" if phase == "Base" else "{css_end}"
        name = "Endurance" if key == "swim_end" else "Long swim"
        end = [" Pull buoy on the last one.", ""][idx % 2] if phase != "Peak" else " Practise starts and sighting."
        ratio = css / (pace + (3 if phase == "Base" else 0))
        return make(f"{name}: {n} x {size} steady @ {at}, 30 s rest.{end}", "steady", done(n, size), ratio)

    if key == "gen_q":
        w = amount("vo2" if phase == "Base" else "threshold" if phase == "Build" else "race")
        if phase == "Base":
            n = max(4, round(w / 3))
            return make(f"{{sport}}: {n} x 3 min hard (Z4, {{hr4}}), 2 min easy.", "vo2", n * 3, 1.0)
        n, L = cut(w, q, 15)
        if phase == "Peak":
            return make(f"{{sport}}: race-pace blocks, {n} x {L} min at goal effort, 3 min easy.", "race", n * L)
        return make(f"{{sport}}: {n} x {L} min at threshold (Z4, {{hr4}}), 3 min easy.", "threshold", n * L)
    if key == "gen_tempo":
        n, L = cut(amount("steady"), q, 30, 2)
        return make(f"{{sport}}: {n} x {L} min tempo (Z3), rest aerobic Z2 ({{hr2}}).", "steady", n * L)
    if key == "gen_long" and phase != "Base":
        m = whole(room * (0.18 + 0.15 * q) * scale)
        return make(f"{{sport}}: long session Z2 with the last {m} min at race effort.", "race", m)
    return None


def fit_reps(desc, sport, secs):
    """Drop reps from an interval session that something later made shorter, so the text still fits the time."""
    if "lanned: " in desc:  # it quotes the session it replaced, which should stay as it was
        return desc
    least = {}
    for _ in range(12):
        ps = parse_sets(desc, sport)
        if not ps or ps["total_s"] <= secs * 1.08:
            return desc
        big = max(ps["sets"], key=lambda x: x["n"] * x["work_s"])
        if big["n"] <= max(2, least.setdefault(big["d"], math.ceil(big["n"] / 2))):
            return desc
        new = re.sub(rf"(?<![\d.]){big['n']} ?x ?(?={big['d']}\b)", f"{big['n'] - 1} x ", desc, count=1)
        if new == desc:
            return desc
        desc = new
    return desc


LONG_FLOOR = dict(Run=3600, Bike=5400, Swim=2400)  # the long session's least useful length, per sport
LONG_CEIL = dict(Run=10800, Bike=18000, Swim=6300)  # and the most it is ever worth
EASY_CEIL = dict(Run=5400, Bike=10800, Swim=4200)  # the most an ordinary session absorbs from a trimmed long one
QUALITY_CEIL = dict(Run=4200, Bike=7200, Swim=4500)  # warm-up, the reps and a cool-down fit in this
LONG_GROWTH = 1.08 # a long session builds about this much a week from the longest you have done lately


def long_want(sport, race_s, goal):
    """The length a sport's long session builds toward: most of the race's own time in that sport when there is a
    race, else a solid training long one, never beyond what is worth the recovery."""
    fl, ceil = LONG_FLOOR.get(sport, 3600), LONG_CEIL.get(sport, 7200)
    return min(ceil, max(fl, 0.9 * race_s)) if race_s else min(ceil, fl * 1.6 if goal else fl * 1.4)


def size_long(sessions, meta, weeks_out, phase, hist, legsecs, goal, av):
    """Long sessions are capped by what the athlete has recently done, grown weekly toward what the race needs; the
    time that frees goes to the week's other sessions, so the week keeps its hours where it can."""
    freed, room, longest = 0.0, [], {}
    for x in sessions:
        sport, m = x[1], meta[id(x)]
        if x[2] and m["key"].startswith(LONG_KEYS):
            want = long_want(sport, legsecs.get(sport, 0), goal)
            cap = min(want, hist[sport] * LONG_GROWTH ** max(0, weeks_out)) if hist.get(sport) else want
            cap *= 0.8 if phase == "Recovery" else 1
            sib = max((y[2] for y in sessions if y[1] == sport and y is not x), default=0)
            cap = max(cap, min(x[2], sib * 1.15))  # a long session stays longer than the week's ordinary ones
            longest[sport] = max(longest.get(sport, 0), min(x[2], cap))
            if x[2] > cap:
                freed += x[2] - cap
                have = f" (your longest lately is {fmt_dur(hist[sport])})" if hist.get(sport) else ""
                m["tail"] = f" Length: {fmt_dur(cap)}{have}, building about 8% a week toward {fmt_dur(want)}."
                x[2] = cap
        elif x[2] and m["quality"]:  # intervals are fixed work; time past the cool-down is filler
            ps = parse_sets(x[4], sport)
            q = min(QUALITY_CEIL.get(sport, 5400), av[x[0].weekday()] * 60 if av.get(x[0].weekday()) else 1e9)
            new = min(max(ps["total_s"], 1800), q) if ps else min(x[2], q)
            freed += x[2] - new
            x[2] = new
        else:
            room.append(x)
    freed = max(freed, 0.0)
    top = lambda x: min(
        EASY_CEIL.get(x[1], 5400),
        0.9 * longest.get(x[1], 1e9),
        av[x[0].weekday()] * 60 if av.get(x[0].weekday()) else 1e9,
    )
    room = [x for x in room if x[2] and x[2] < top(x)]
    ask = sum(min(x[2] * 0.3, top(x) - x[2]) for x in room)
    for x in room:
        x[2] += min(x[2] * 0.3, top(x) - x[2]) * (min(1.0, freed / ask) if ask else 0)


def week_why(w):
    """What a week is for: the phase's aim, then the key work in it by name."""
    names = []
    for s in w["sessions"]:
        # a named session reads "Sweet spot: 3 x 12 min"; the ":" inside a pace ("@ 8:11/mi") is not a name
        m = re.match(r"([^:.@]{3,24}?)\s*:\s", s[4])
        head = m and m.group(1).strip()
        if is_hard(s) and head and head not in names:
            names.append(head)
    return PHASE_FOCUS[w["phase"]] + (f" Key work: {', '.join(names)}." if names else "")


def adapt_for(weeks, rows, today, issues, wcfg):
    """When the last few finished weeks ran well under plan, how far under (0.6-0.85), else None. Weeks with an
    injury, illness or a week mode are left out: the plan already bends for those."""
    cur = today - ONE * today.weekday()
    past = [w for w in weeks if w["start"] < cur][-3:]
    if len(past) < 2 or any(w["phase"] in ("Race week", "Checkpoint") for w in past):
        return None
    lo, hi = past[0]["start"], past[-1]["start"] + 6 * ONE
    if any(c["start"] >= lo.isoformat() and c["start"] <= hi.isoformat() and c["mode"] != "Normal" for c in wcfg):
        return None
    if any(i["start"] <= hi.isoformat() and (not i["end"] or i["end"] >= lo.isoformat()) for i in issues):
        return None
    planned = sum(w["hours"] for w in past)
    actual = sum(r["dur_s"] or 0 for r in rows if lo.isoformat() <= r["date"] <= hi.isoformat()) / 3600
    if planned < 4 or actual / planned >= 0.85:
        return None
    return dict(
        factor=max(0.6, actual / planned),
        actual_h=round(actual / len(past), 1),
        planned_h=round(planned / len(past), 1),
        weeks=len(past),
    )


def held_steps(weeks, rows, today, began):
    """{session key: steps to wait} for the block in progress. A key session that was missed, swapped for another sport
    by an injury, or had to be fought for (rated 9 or 10) is not a foundation to build on, so the next one repeats its
    size instead of growing. Days before the plan `began` owe nothing."""
    now = next((w for w in weeks if w["start"] <= today < w["start"] + 7 * ONE), None)
    if not now:
        return {}
    by_day = {}
    for r in rows:
        by_day.setdefault(r["date"], []).append(r)
    out = {}
    for w in weeks:
        if w["phase"] != now["phase"] or not today - 42 * ONE <= w["start"] <= today:
            continue
        for s in w["sessions"]:
            k = w["work"].get(s[5])
            if not k or not began <= s[0] < today:
                continue
            own = next((v for n, v in (("run", "Run"), ("bike", "Bike"), ("swim", "Swim")) if n in k["key"]), s[1])
            near = [r for n in (0, 1, -1) for r in by_day.get((s[0] + ONE * n).isoformat(), [])]
            same = lambda r: SPORT_FAMILY.get(r["sport"], r["sport"]) == s[1]
            did = [r for r in near if own == s[1] and same(r) and (r["dur_s"] or 0) >= 0.6 * s[2]]
            if not did or min((r["rpe"] or 0) for r in did) >= 9:
                out[k["key"]] = min(3, out.get(k["key"], 0) + 1)
    return out


def work_info(weeks):
    """A function from a planned session to what its work is: the zone, the minutes, and every week's size of the same
    session, so it can be shown as one step of a climb. None for an easy session, or one rewritten since."""
    of, steps = {}, {}
    for i, w in enumerate(weeks):
        for ref, k in w["work"].items():
            of[ref] = (i, k)
            steps.setdefault(k["key"], []).append(
                dict(i=i, label=f"{w['start']:%b} {w['start'].day}", zone=k["zone"], min=k["min"]))

    def info(s):
        i, k = of.get(s[5] if isinstance(s[5], str) else None, (0, None))
        if not k or not s[4].startswith(k["text"]):
            return None
        return dict(zone=k["zone"], min=k["min"], r=round(k["r"], 3), held=k["held"],
                    steps=[dict(x, now=x["i"] == i) for x in steps[k["key"]]])

    return info


def planned_text(desc):
    """A session's own description, without the 'Planned:' preamble earlier swaps put in front of it."""
    return desc.split("Planned: ")[-1]


def reshape(s, dur_s, cap=0.85):
    """The same session in dur_s. Intensity moves to hold the load, but squeezing never goes harder than `cap` (or than
    the session already was) and stretching never goes softer than easy aerobic (or than it already was)."""
    hours = s[2] / 3600
    IF = (s[3] / hours / 100) ** 0.5
    want = IF * (s[2] / dur_s) ** 0.5
    IF2 = min(want, max(IF, cap)) if want > IF else max(want, min(IF, 0.55))
    return dur_s, dur_s / 3600 * IF2 * IF2 * 100


def variants_of(s):
    """Alternatives to a planned session that carry about the same load."""
    if s[1] in ("Race", "Rest", "Mobility", "Strength") or s[2] <= 0:
        return []
    base, out = planned_text(s[4]), []
    where = {"Bike": "on the trainer", "Run": "on the treadmill"}.get(s[1])
    if where:
        out.append(dict(key="indoor", label="Indoors", dur_s=s[2], tss=s[3], desc=f"Indoors, {where}. Planned: {base}"))
    for key, label, k, word in (
        ("short", "Shorter and harder", 0.7, "harder"),
        ("long", "Longer and easier", 1.3, "easier"),
    ):
        dur = round(s[2] * k / 300) * 300
        if dur < 600:
            continue
        dur, tss = reshape(s, dur)
        if abs(tss - s[3]) <= 0.25 * s[3]:  # a session already at its limit can't hold the load this way
            text = f"{label}: {dur / 60:.0f} min, {word}. Planned: {base}"
            out.append(dict(key=key, label=label, dur_s=dur, tss=tss, desc=text))
    return out


IV_UNITS = {"m": 1, "yd": 0.9144, "km": 1000, "mi": 1609.344}


def secs_of(v):
    """Seconds from 90, "90" or "1:30"; ValueError for anything else."""
    try:
        return float(v)
    except (TypeError, ValueError):
        parts = [float(x) for x in str(v or "0").split(":")]
        return sum(x * 60**i for i, x in enumerate(reversed(parts)))


def template_load(cfg, p):
    """(seconds, TSS) of a saved interval session: warm-up, reps with rests between, cool-down."""
    reps = max(1, int(cfg.get("reps") or 1))
    if cfg.get("by") == "dist":
        # ponytail: a rep's time comes from threshold pace, so a distance rep is assumed to be run at threshold
        per_km = {"Run": (p["run_thr_pace"] or 300) * 0.97, "Swim": (p["css"] or 100) * 10, "Row": 240.0}.get(
            cfg.get("sport"), 100.0
        )
        work = float(cfg.get("dist") or 0) * IV_UNITS.get(cfg.get("unit"), 1) / 1000 * per_km
    else:
        work = secs_of(cfg.get("work"))
    rest, edge = secs_of(cfg.get("rest")), (float(cfg.get("warm") or 0) + float(cfg.get("cool") or 0)) * 60
    total = edge + reps * work + (reps - 1) * rest
    return total, (edge / 3600 * 0.6**2 + reps * work / 3600 + (reps - 1) * rest / 3600 * 0.5**2) * 100


def template_desc(cfg):
    reps = int(cfg.get("reps") or 1)
    what = f"{float(cfg.get('dist') or 0):g} {cfg.get('unit')}" if cfg.get("by") == "dist" else cfg.get("work")
    rest = secs_of(cfg.get("rest"))
    text = f"{reps} × {what}" + (f", {int(rest // 60)}:{int(rest % 60):02d} rest" if rest and reps > 1 else "")
    warm, cool = float(cfg.get("warm") or 0), float(cfg.get("cool") or 0)
    return text + (f", {warm:g} min warm-up" if warm else "") + (f", {cool:g} min cool-down" if cool else "")


HARD_NAMES = re.compile(
    r"^(threshold|vo2|hills?\b|hill sprints|fartlek|cruise|sweet spot|over-unders|race-|race simulation|tempo|steady:|"
    r"long steady|progression|mixed|alternating|css set|cadence work|ftp test|css test|lthr test|max heart rate test|"
    r"time trial|(?!endurance)\w+: (\d+ x|race-pace))",
    re.I,
)


def is_hard(s):
    """Whether a planned session is one of the week's hard ones: by what it is, or by carrying clearly more load an
    hour than easy work in its sport does."""
    if s[1] in ("Race", "Rest", "Mobility", "Strength") or not s[2]:
        return False
    text = planned_text(s[4]).split("Originally planned")[0].strip()
    if text.startswith("Openers"):  # a few fast minutes the day before a race: quick, but it costs nothing
        return False
    return bool(HARD_NAMES.match(text)) or effort_of(s[1], s[2], s[3]) >= 0.86


def spacing_fixes(weeks, locks, edits, today, limit=2):
    """Ways to un-bunch hard sessions on back-to-back days: the later one swaps with an easy session (or moves to an
    empty day) elsewhere in its week, keeping it off a hard day's neighbour. Each fix is a change for apply_change."""
    locked = {l["date"] for l in locks}
    pinned = {"e:" + e["uid"] for e in edits if e["pinned"]}
    out = []
    for w in weeks:
        days = [w["start"] + k * ONE for k in range(7)]
        on = lambda d: [s for s in w["sessions"] if s[0] == d]
        hard = {d for d in days if any(is_hard(s) for s in on(d))}
        for d in sorted(hard):
            if d - ONE not in hard or d < today:
                continue
            mover = next((s for s in on(d) if is_hard(s) and isinstance(s[5], str) and s[5] not in pinned), None)
            if not mover:
                continue
            rest_hard = hard - {d}
            for c in sorted(days, key=lambda x: (abs((x - d).days), x)):
                if c == d or c < today or c.isoformat() in locked or any(s[1] == "Race" for s in on(c)):
                    continue
                if c - ONE in rest_hard or c + ONE in rest_hard or c in rest_hard:
                    continue
                swap = next((s for s in on(c) if isinstance(s[5], str) and not is_hard(s) and s[1] != "Race"), None)
                if on(c) and not swap:
                    continue
                edits_ = [dict(ref=mover[5], date=c.isoformat())]
                if swap:
                    edits_.append(dict(ref=swap[5], date=d.isoformat()))
                out.append(
                    dict(
                        text=f"{mover[1]} from {d:%a} to {c:%a}" + (f", swapping places with the {swap[1].lower()} session on {c:%a}" if swap else ""),
                        change=dict(edits=edits_),
                    )
                )
                break
            if len(out) >= limit:
                return out
    return out


def plan_warnings(weeks, locks):
    """{key: text} of things worth a second look in a plan. The key lets the caller report only what a change added."""
    out, kinds = {}, {l["date"]: LOCK_KINDS.get(l["kind"], "blocked").lower() for l in locks}
    hard = {s[0] for w in weeks for s in w["sessions"] if is_hard(s)}
    for d in sorted(hard):
        if d - ONE in hard:
            out[f"hard:{d}"] = f"Hard sessions back to back on {d - ONE:%a} and {d:%a}"
    prev = None
    for w in weeks:
        load = sum(s[3] for s in w["sessions"] if s[1] != "Race")
        if prev and load > prev * 1.1:
            wk = f"{w['start']:%b} {w['start'].day}"
            out[f"ramp:{w['start']}"] = f"Week of {wk}: load jumps {load / prev - 1:.0%} on the week before"
        prev = load
        for s in w["sessions"]:
            if s[1] not in ("Race", "Rest") and s[0].isoformat() in kinds:
                why = kinds[s[0].isoformat()]
                out[f"lock:{s[0]}:{s[1]}"] = f"{s[1]} on {s[0]:%a} {s[0].day}, a day you marked as {why}"
    return out


SHAPE_ROLES = ("rest", "easy", "key", "long", "any")
LONG_KEYS = ("long", "gen_long", "swim_long")


def valid_shape(shape):
    """A week shape as {weekday: role} for all seven days, or None when it isn't one (or leaves no day to train)."""
    try:
        roles = {int(k): v for k, v in (shape or {}).items()}
    except (ValueError, TypeError, AttributeError):
        return None
    if set(roles) != set(range(7)) or any(v not in SHAPE_ROLES for v in roles.values()):
        return None
    return roles if any(v != "rest" for v in roles.values()) else None


def shape_template(tmpl, roles):
    """Re-lay the week's sessions onto the days the athlete said: each day-bundle of the template goes to a day with
    the same role (long, key, easy), spill goes to the emptiest day that will take it (surplus easy sessions are dropped), and a day with nothing
    gets an easy session. The sessions themselves, and their shares of the week, are unchanged."""
    rest = {wd for wd in range(7) if roles[wd] == "rest"}
    free = [wd for wd in range(7) if wd not in rest]
    by_day = {}
    for t in tmpl:
        by_day.setdefault(t[0], []).append(t)
    kind = lambda b: (
        "long" if any(t[1].startswith(LONG_KEYS) for t in b) else "key" if any(t[4] >= 0.8 for t in b) else "easy"
    )
    todo = {k: [by_day[w] for w in sorted(by_day) if kind(by_day[w]) == k] for k in ("long", "key", "easy")}
    out, used = [], {}

    def put(b, wd):
        out.extend((wd, *t[1:]) for t in b)
        used[wd] = used.get(wd, 0) + 1

    spill = []
    for k in ("long", "key", "easy"):
        days = [wd for wd in free if roles[wd] == k]
        for b in todo[k]:
            if days:
                put(b, days.pop(0))
            else:
                spill.append((k, b))
    for k, b in spill:
        if k == "easy":  # fewer days than sessions: the extra easy ones go, and the week's hours spread over the rest
            continue
        order = ("any", "easy", "long", "key") if k == "long" else ("any", "key", "easy", "long")
        put(b, min(free, key=lambda x: (used.get(x, 0), order.index(roles[x]), x)))
    easy = sorted((t for t in tmpl if kind([t]) == "easy"), key=lambda t: t[3])
    for wd in free:
        if not used.get(wd) and easy:
            out.append((wd, *easy[0][1:]))
    return out


def plan_template(p, sports):
    """The week's sessions as (weekday, key, sport, share, IF, priority), the days they fall on, the days you can't
    train, and the long-session day. With no week shape set it is the focus's own rhythm, rotated to your long day."""
    focus = race_focus(sports)
    main = focus if focus in TEMPLATES else "generic"
    tmpl = [(wd, k, focus if sp == "*" else sp, sh, IF, pr) for wd, k, sp, sh, IF, pr in TEMPLATES[main]]
    av = {int(k): float(v) for k, v in (p.get("availability") or {}).items() if str(k).isdigit()}
    noway = {wd for wd, mins in av.items() if mins <= 0}
    roles = valid_shape(p.get("week_shape"))
    if roles:
        roles = {wd: "rest" if wd in noway and len(noway) < 7 else r for wd, r in roles.items()}
        if any(r != "rest" for r in roles.values()):
            rest = {wd for wd, r in roles.items() if r == "rest"}
            longs = [wd for wd, r in roles.items() if r == "long"]
            return shape_template(tmpl, roles), rest, longs[0] if longs else int(p.get("long_day", 6))
    # rotate so the longest session lands on the athlete's chosen day
    anchor = max(wd for wd, k, *_ in tmpl if k.startswith(LONG_KEYS))
    rot = (int(p.get("long_day", 6)) - anchor) % 7
    tmpl = [((wd + rot) % 7, *rest) for wd, *rest in tmpl]
    days = sorted(
        {t[0] for t in tmpl},
        key=lambda d: (min(t[5] for t in tmpl if t[0] == d), -sum(t[3] for t in tmpl if t[0] == d)),
    )
    keep = set(days[: max(1, int(p.get("days_per_week", 6)))])
    tmpl = [t for t in tmpl if t[0] in keep]
    off = noway
    if off and len(off) < 7:  # sessions on a day you can't train go to the emptiest day you can
        used = lambda wd: sum(1 for t in tmpl if t[0] == wd)
        near = lambda a, b: min((a - b) % 7, (b - a) % 7)
        tmpl = [
            (min((x for x in range(7) if x not in off), key=lambda x: (used(x), near(x, t[0]))), *t[1:])
            if t[0] in off
            else t
            for t in tmpl
        ]
    return tmpl, noway, int(p.get("long_day", 6))


def derive_shape(p, sports):
    """The week as roles per weekday, whether or not the athlete has set one: what the plan does now."""
    tmpl, noway, _ = plan_template(p, sports)
    roles = {wd: "rest" for wd in range(7)}
    for wd in sorted({t[0] for t in tmpl}):
        day = [t for t in tmpl if t[0] == wd]
        roles[wd] = (
            "long"
            if any(t[1].startswith(LONG_KEYS) for t in day)
            else "key"
            if any(t[4] >= 0.8 for t in day)
            else "easy"
        )
    return roles


def goal_checkpoint(gt):
    """The test that closes a goal block: (sport, seconds, intensity factor, text), or None when the goal is a
    weekly-hours one and the week itself is the check."""
    kind, sport = gt["kind"], gt.get("sport")
    if kind == "ftp":
        return (
            "Bike",
            4200,
            0.95,
            "FTP test: 20 min warm-up with 3 x 1 min fast, 5 min easy, then 20 min all-out and even; your FTP is about "
            "95% of that average power. Cool down 10 min. Enter the result under Zones & tests.",
        )
    if kind == "css":
        return (
            "Swim",
            2700,
            0.9,
            "CSS test: long warm-up, then 400 and 200 all-out with 10 min easy between. CSS is the 200 m difference "
            "over the time difference. Enter the result under Zones & tests.",
        )
    if kind == "run_thr_pace":
        return (
            "Run",
            3000,
            0.95,
            "Threshold test: 15 min warm-up, then 30 min as hard as you can hold evenly. Your average pace over the "
            "last 20 min is your threshold pace. Enter the result under Zones & tests.",
        )
    if kind == "time" and sport:
        secs = max(900, min(float(gt.get("target") or 3600) + 1200, 14400))
        return (
            sport,
            secs,
            0.95,
            f"Time trial for your goal: {gt['fmt_dist']} all-out and evenly paced after a proper warm-up, "
            "with your race-day fuelling.",
        )
    return None


_LEN = re.compile(r"^((?:[A-Za-z-]+[: ]+){0,3}?)(\d+)(?:-(\d+))? min\b")
# what has to follow a length for it to be the length of the whole session
_WHOLE = re.compile(r" (?:very )?(?:easy|jog|spin|recovery|shakeout|Z1)\b")


def sync_minutes(desc, secs):
    """A session's text names its own length ("Easy 20-30 min jog", "Shakeout: 20 min easy"); once the plan has
    scaled the duration, say the length it actually is. Only a length that describes the whole session counts: the
    minutes of "Steady: 25 min @ 4:50/km" or "Tempo: 30 min continuous" are the work inside a longer one, and
    stretching those to fit once asked for an hour at threshold pace."""
    m = _LEN.match(desc or "")
    if not m or " x " in m.group(1) or "last" in m.group(1).lower() or not secs or not _WHOLE.match(desc[m.end():]):
        return desc
    lo, hi = int(m.group(2)), int(m.group(3) or m.group(2))
    mins = round(secs / 60)
    if lo * 0.9 <= mins <= hi * 1.1:
        return desc
    return desc[: m.start(2)] + f"{mins}" + desc[m.end(3) if m.group(3) else m.end(2):]


def build_plan(
    p, races, today=None, ctl=50, issues=None, scheduled=None, edits=None, locks=None, weeks_cfg=None, orphans=None,
    shelved=None,
):
    """Monday-Sunday weeks from plan start through the target race week (or 12 rolling weeks with no race).
    Returns (target, [{start, phase, hours, sessions:[(date, sport, dur_s, tss, desc, ref)]}]).
    ref: None for a Rest/Mobility the health rules added, a race id (int), "p:..." for a generated session
    (stable while the plan's shape is), "s:uid" for one the athlete scheduled, "e:uid" for an edit."""
    today = today or dt.date.today()
    for c in weeks_cfg or []:  # an illness week is a real illness to the health rules, so the return is graded
        if c["mode"] == "Illness":
            end = (dt.date.fromisoformat(c["start"]) + 6 * ONE).isoformat()
            sick = dict(id=0, kind="Illness", name="Illness week", area="", side="", severity=3, sports=[])
            issues = (issues or []) + [dict(sick, start=c["start"], end=end, ramp_days=7, notes="")]
    target = pick_target(p, races, today)
    start = dt.date.fromisoformat(p["plan_start"])
    tpred = predict(p, target, ctl) if target else None
    tgt = targets(p, target, tpred)
    av = {int(k): float(v) for k, v in (p.get("availability") or {}).items() if str(k).isdigit()}
    gt, gend = p.get("goal_target"), None
    extras = p.get("goal_extra") or []  # the other goals being built toward; `gt` is the one that closes the block
    mix = [l["sport"] for l in target["legs"]] if target else p["sports"]
    gsp = list(dict.fromkeys(x["sport"] for x in [gt, *extras] if x and x.get("sport")))
    if gt and not target and gsp:  # train the goals' sports and your next race's
        nxt = min((r for r in races if r["date"] >= today.isoformat()), key=lambda r: r["date"], default=None)
        mix = gsp + [l["sport"] for l in (nxt["legs"] if nxt else []) if l["sport"] not in gsp]
    tmpl, noway, lday = plan_template(p, mix)
    gs = set(p.get("goal_sports") or ())
    if gs:  # goals tilt the week toward their sports; the shares are renormalised, so the shift is modest
        boost = float(p.get("goal_boost") or 1.25)  # more when the plan is built toward one of them
        tmpl = [(*t[:3], t[3] * (boost if t[2] in gs else 1), *t[4:]) for t in tmpl]
    tot = sum(t[3] for t in tmpl)
    if target:
        race_day = dt.date.fromisoformat(target["date"])
        s0 = min(start, race_day)
        week0 = s0 - ONE * s0.weekday()  # calendar weeks, Monday-Sunday; the race week is the one holding race day
        n = ((race_day - ONE * race_day.weekday()) - week0).days // 7 + 1
        T = min(taper_weeks(p, tpred["total"]), n)
    else:
        race_day, n, T = None, max(4, min(52, int(p.get("plan_weeks") or 12))), 0
        week0 = start - ONE * start.weekday()
        if gt:  # building toward a goal: it ends on its date, or after the athlete's chosen number of weeks
            gend = dt.date.fromisoformat(gt["end"]) if gt.get("end") else week0 + dt.timedelta(weeks=n - 1, days=5)
            gend = max(gend, week0 + dt.timedelta(weeks=2, days=5))
            n = ((gend - ONE * gend.weekday()) - week0).days // 7 + 1
            T = 1
    # The plan peaks for the target, then keeps going: each later A/B race gets a short recovery, a rebuild from a
    # held base, its own taper and race week. Earlier or minor races only dip the volume around them (below).
    segs, end_day, anchor_ids = [], race_day, set()
    if target:
        later = [
            r for r in races
            if r["priority"] in ("A", "B") and r["id"] != target["id"] and r["date"] > target["date"]
            and dt.date.fromisoformat(r["date"]) <= week0 + dt.timedelta(weeks=52)
        ]
        later.sort(key=lambda r: r["date"])
        wk_of = lambda d: (d - ONE * d.weekday() - week0).days // 7
        prev, ptot = n - 1, tpred["total"]
        segs.append((n - 1, 0, T))
        for r in later[:3]:
            a = wk_of(dt.date.fromisoformat(r["date"]))
            rec = 2 if (ptot or 0) > 10800 else 1
            if a <= prev + rec + 1:  # too close to the last block to rebuild: it is a dip, not a block
                continue
            segs.append((a, prev + 1 + rec, min(taper_weeks(p, predict(p, r, ctl)["total"]), a - prev - rec - 1)))
            end_day, prev, ptot = dt.date.fromisoformat(r["date"]), a, predict(p, r, ctl)["total"]
            anchor_ids.add(r["id"])
        if len(segs) == 1:
            segs = []
        else:
            n = segs[-1][0] + 1
    R = int(p.get("recovery_every", 4))
    build_n = max(1, n - T)
    legsecs = {}
    for sg in (tpred or {}).get("segs") or []:
        if sg["kind"] == "leg" and sg.get("secs"):
            legsecs[sg["sport"]] = legsecs.get(sg["sport"], 0) + sg["secs"]
    now_w = (today - ONE * today.weekday() - week0).days // 7
    run_s = legsecs.get("Run", 0)
    run_class = "short" if 0 < run_s < 720 else "mid" if 0 < run_s < 3000 else ""
    cal, seen = [], {}  # each week's (start, phase, hours, block): the shape of the plan before anything goes in it
    for i in range(n):
        ws = week0 + dt.timedelta(weeks=i)
        out, Ti, bn, iw, hlo, first_seg, j = n - i, T, build_n, i, p["weekly_hours"], True, 0
        if segs:
            j = next(k for k, sg in enumerate(segs) if sg[0] >= i)
            a, s0, Ti = segs[j]
            out, first_seg = a - i + 1, j == 0
            if j and i < s0:
                out = -1  # recovering from the last race
            else:
                bn, iw = max(1, a - (s0 if j else 0) + 1 - Ti), i - (s0 if j else 0)
                if j:
                    hlo = p["weekly_hours"] + 0.6 * (p["peak_hours"] - p["weekly_hours"])
        ending = bool(target or gend)
        if out < 0:
            phase, hrs = "Recovery", max(p["weekly_hours"] * 0.7, hlo * 0.6)
        elif ending and out == 1:
            phase, hrs = ("Race week", p["peak_hours"] * float(p.get("race_week_pct", 40)) / 100) if target else (
                "Checkpoint",
                p["peak_hours"] * float(p.get("taper_floor", 60)) / 100,
            )
        elif ending and out <= Ti:
            phase, hrs = "Taper", p["peak_hours"] * min(1.0, float(p.get("taper_floor", 60)) / 100 + 0.1 * (out - 2))
        else:
            frac = iw / max(1, bn - 1)
            style = p.get("ramp_style", "linear")
            top = (bn - 1) // 3 * 3  # the week the last step starts
            lift = (  # how much of the climb from now-hours to peak-hours has happened by this week
                min(1.0, iw // 3 * 3 / top) if style == "stepped" and top else frac**2 if style == "late" else frac
            )
            hrs = hlo + (p["peak_hours"] - hlo) * lift
            ad = p.get("adapt")
            if ad and first_seg and ws >= today - ONE * today.weekday():  # start from real hours
                hrs *= ad["factor"] + (1 - ad["factor"]) * min(1.0, (i - now_w) / max(1, build_n - 1 - now_w))
            peak, build = int(p.get("peak_weeks", 3)), float(p.get("build_frac", 0.45))
            phase = "Peak" if ending and out <= Ti + peak else "Build" if frac >= build else "Base"
            if R and (iw + 1) % R == 0 and out > Ti + 1:
                phase, hrs = "Recovery", hrs * (1 - float(p.get("recovery_cut", 35)) / 100)
        seen[j, phase] = seen.get((j, phase), -1) + 1  # weeks into this block; a recovery week doesn't reset it
        cal.append((ws, phase, hrs, (j, phase), seen[j, phase]))
    # where the athlete is behind the block's progression (missed key sessions), it waits for them
    held, here = p.get("held") or {}, next((c[3] for k, c in enumerate(cal) if k == now_w), None)
    by_sport = {}
    for t in tmpl:
        by_sport[t[2]] = by_sport.get(t[2], 0) + t[3]
    weeks, tkey = [], {}  # tkey: which rhythm slot a session came from, so its ref ignores the weekday

    def lay(i, ws, phase, hrs, block, step, scale=1.0):
        """One week's sessions from the template, written and sized, with what is known about each (by id)."""
        sessions, meta, times = [], {}, {}
        dp = "Taper" if phase == "Checkpoint" else phase
        # when there is too much hard work, the week's main session gives up the least: it is the one that has to grow
        # from week to week. That is the interval session, and before a long race the long ride or run at race effort
        first = {"run_q", "bike_q", "swim_q", "gen_q"}
        if dp == "Peak" and not run_class:
            first = {"long_bike"} if any(t[1] == "long_bike" for t in tmpl) else {"long_run", "gen_long", "run_q"}
        trim = lambda key: scale**0.4 if key in first else scale**1.7
        write = lambda m, sport, dur: key_session(
            m["key"], sport, dp, m["idx"], m["q"], dur, m["min"], run_class, run_s, tgt["ratios"], trim(m["key"]))
        for wd, key, sport, share, IF, _ in tmpl:
            day = ws + dt.timedelta(days=(wd - ws.weekday()) % 7)
            dur = hrs * 3600 * share / tot
            if av.get(wd):  # a time cap trims the session; the hours are not moved elsewhere
                dur = min(dur, av[wd] * 60)
            nth = times[key] = times.get(key, -1) + 1  # the second of a kind in one week takes the next format
            wait = min(step, held.get(key, 0)) if block == here and i >= now_w else 0
            m = dict(key=key, quality=IF >= 0.8, idx=step - wait + nth, wait=wait, tail="", work=None,
                     q=min(1.0, (step - wait) / max(1, seen[block])), min=hrs * 60 * by_sport[sport] / tot)
            x = [day, sport, dur, 0.0, "", None]
            if phase == "Race week":
                x[4] = RACE_WEEK_DESC.get(sport, RACE_WEEK_DESC["*"])
            elif not key.startswith(LONG_KEYS):  # a long session is written once its length is settled
                m["work"] = write(m, sport, dur)
                x[4] = m["work"]["text"].format(sport=sport, **tgt) if m["work"] else ""
            sessions.append(x)
            meta[id(x)] = m
        if phase != "Race week":
            size_long(sessions, meta, i - now_w, phase, p.get("long_hist") or {}, legsecs, bool(gt), av)
        for x in sessions:
            m, key, sport = meta[id(x)], meta[id(x)]["key"], x[1]
            if phase != "Race week" and key.startswith(LONG_KEYS):
                m["work"] = write(m, sport, x[2])
                x[4] = m["work"]["text"].format(sport=sport, **tgt) if m["work"] else ""
            if not x[4]:
                d = DESC[key].get(dp, DESC[key].get("*", DESC[key].get("Base")))
                if isinstance(d, list):  # offset per session so the week's sessions differ
                    d = d[(step + sum(map(ord, key)) + x[0].weekday()) % len(d)]
                if sport == "Run":
                    d = EVENT_TEXT.get(run_class, {}).get(d, d)
                if key == "bike_easy" and x[2] > 4500:  # nobody recovers on a two-hour recovery spin
                    d = "Easy ride at the bottom of Z2 ({z2w}) or below. Eat and drink as on any ride this long."
                x[4] = d.format(sport=sport, **tgt)
            x[4] += m["tail"]
            wk = m["work"] or {}
            if not wk and m["quality"] and phase in ("Taper", "Checkpoint", "Race week"):  # a few minutes to stay sharp
                wk = dict(work_s=min(900, x[2] * 0.25), r=1.0)
            x[3] = plan_load(sport, x[2], wk.get("work_s", 0), wk.get("r", 0), PLAN_EASY.get(key))
        return sessions, meta

    for i, (ws, phase, hrs, block, step) in enumerate(cal):
        sessions, meta = lay(i, ws, phase, hrs, block, step)
        budget = WORK_BUDGET.get(phase)
        scale = 1.0
        for _ in range(4 if budget else 0):  # trimming one session's reps moves in steps, so it takes a pass or two
            # race effort in a long race is only a little harder than easy, so an hour of it spends less of the budget
            spent = lambda x, k: k["work_s"] * (1 if k["r"] >= BAND_EDGE.get(x[1], (0, 0.86))[1] else 0.85)
            share = sum(spent(x, meta[id(x)]["work"]) for x in sessions if meta[id(x)]["work"]) / max(
                1, sum(x[2] for x in sessions))
            if share <= budget * 1.05:
                break
            scale *= budget / share
            sessions, meta = lay(i, ws, phase, hrs, block, step, scale)
        for x in sessions:
            tkey[id(x)] = (meta[id(x)]["key"], x)  # holding the session keeps its id from being reused
        sm = max(10.0, float(p.get("strength_min") or 30))
        if p.get("strength") and phase in ("Base", "Build", "Recovery", "Peak"):
            for k, off in enumerate((2, 4)[: 1 if phase in ("Peak", "Recovery") else 2]):
                day = ws + dt.timedelta(days=((lday + off) - ws.weekday()) % 7)
                for _ in range(7 if len(noway) < 7 else 0):  # strength lands on a day you can train too
                    if day.weekday() not in noway:
                        break
                    day += ONE
                sessions.append(
                    [
                        day,
                        "Strength",
                        sm * 60,
                        sm * 20.0 / 30,
                        f"Strength {sm:g} min: squats, RDLs, split squats, calf raises, core. "
                        + ("Heavy, low reps." if phase == "Build" else "Moderate load, good form."),
                        None,
                    ]
                )
                tkey[id(sessions[-1])] = (f"strength{k}", sessions[-1])
        if p.get("team_on") and p.get("team_days"):  # coach-led practice replaces the plan's own sessions on those days
            tdays = {ws + dt.timedelta(days=(int(wd) - ws.weekday()) % 7) for wd in p["team_days"]}
            sessions = [x for x in sessions if x[0] not in tdays]
            mins = float(p.get("team_min") or 90)
            for d in sorted(tdays):
                sessions.append(
                    [d, p.get("team_sport") or "Run", mins * 60, mins / 60 * 0.85**2 * 100, team_desc(p), None]
                )
        weeks.append(dict(start=ws, phase=phase, sessions=sessions, target_s=hrs * 3600, step=step, work={}, meta=meta))

    def on(d):
        return [s for w in weeks for s in w["sessions"] if s[0] == d]

    def drop(d, keep_team=False):
        for w in weeks:
            w["sessions"] = [s for s in w["sessions"] if s[0] != d or (keep_team and is_team(s))]

    own_rest = {wd for wd, r in (valid_shape(p.get("week_shape")) or {}).items() if r == "rest"}

    def around_race(d, note, sport, secs, tss, desc):
        """Day before/after a race: team practice stays (with a note), otherwise the plan's own easy session."""
        drop(d, keep_team=True)
        team = [s for s in on(d) if is_team(s)]
        for s in team:
            s[4] += " " + note
        if not team and d.weekday() not in own_rest:  # a rest day the athlete set stays rest, shakeout or not
            add(d, sport, secs, tss, desc, None)

    def add(d, *sess):
        for w in weeks:
            if w["start"] <= d < w["start"] + 7 * ONE:
                w["sessions"].append([d, *sess])

    first_sport = lambda r: next((l["sport"] for l in r["legs"]), "Run")
    byu = tpred.get("byu") if tpred else None
    if byu:  # a backyard ultra is trained as one: long runs become practice yards on the hour
        for w in weeks:
            longs = sorted((s for s in w["sessions"] if s[1] == "Run" and s[2] >= 5400), key=lambda s: -s[2])
            for s in longs:
                n = max(2, round(s[2] / 3600))
                s[4] = (f"Practice yards: {n} x {byu['yard']} on the hour. Run each in ~{byu['run']}, then use the rest "
                        "of the hour like race day: eat, drink, sit, back on the line early.")
            if longs and w.get("phase") == "Peak":
                longs[0][4] += " Start in the evening so the last yards are in the dark: headlamp and night fuelling."
    if target:  # race-week specifics
        drop(race_day)
        long_race = (tpred["total"] or 0) > 5400
        load = " Carb load day: 8-10 g carbs/kg." if long_race else ""
        around_race(
            race_day - ONE,
            "Day before your race: keep it light unless your coach says otherwise." + load,
            first_sport(target),
            1200,
            12.0,
            "Shakeout: 20 min easy with 3-4 short pickups." + load,
        )
        if long_race:
            for s in on(race_day - 2 * ONE):
                s[4] += " Carb load day 1: 8-10 g carbs/kg."
        weeks[-1]["sessions"] = [s for s in weeks[-1]["sessions"] if s[0] <= end_day]
    if gend:  # the test that closes a goal block, with an easy day before it
        drop(gend)
        around_race(
            gend - ONE,
            "Test day tomorrow: keep it light.",
            (gt.get("sport") or p["sports"][0]),
            1200,
            12.0,
            "Easy 20 min with 3-4 short pickups.",
        )
        cp = goal_checkpoint(gt)
        if cp:
            add(gend, cp[0], cp[1], cp[1] / 3600 * cp[2] ** 2 * 100, cp[3], None)
        tests = [gend]
        for ex in extras:  # each other goal gets its own test, on its date or just before the closing one
            ecp = goal_checkpoint(ex)
            if not ecp:
                continue
            ed = min(dt.date.fromisoformat(ex["end"]) if ex.get("end") else gend - 3 * ONE, gend - 2 * ONE)
            while any(abs((ed - t).days) <= 1 for t in tests):  # never two tests on neighbouring days
                ed -= ONE
            if ed <= week0 + 2 * ONE:
                continue
            tests.append(ed)
            drop(ed)
            around_race(
                ed - ONE,
                "Test day tomorrow: keep it light.",
                ex.get("sport") or p["sports"][0],
                1200,
                12.0,
                "Easy 20 min with 3-4 short pickups.",
            )
            add(ed, ecp[0], ecp[1], ecp[1] / 3600 * ecp[2] ** 2 * 100, ecp[3], None)
        weeks[-1]["sessions"] = [s for s in weeks[-1]["sessions"] if s[0] <= gend]
    first_day, last_day = weeks[0]["start"], (end_day or gend or weeks[-1]["start"] + 6 * ONE)
    for r in races:
        d = dt.date.fromisoformat(r["date"])
        if not first_day <= d <= last_day:
            continue
        pr = predict(p, r, ctl)
        if r is not target and (not target or r["id"] != target["id"]):
            drop(d)
            if r["priority"] in ("A", "B"):
                around_race(
                    d - ONE,
                    "Meet tomorrow: keep it light unless your coach says otherwise.",
                    first_sport(r),
                    1200,
                    12.0,
                    "Pre-race shakeout: 20 min easy with pickups.",
                )
                for s in on(d - 2 * ONE):
                    if not is_team(s):
                        s[2] *= 0.6
                        s[3] *= 0.6
            around_race(
                d + ONE,
                "Day after a race: tell your coach how your legs feel.",
                first_sport(r),
                1800,
                15.0,
                "Post-race recovery: 30 min very easy, or rest.",
            )
        add(
            d,
            "Race",
            pr["total"] or 3600,
            race_tss(pr["total"]),
            f"{r['name']} ({r['priority']} race). See Races for pacing and fueling.",
            r["id"],
        )
    cut = {"A": 0.45, "B": 0.3, "C": 0.12}  # how hard a race that is not the plan's focus bites into its week
    for r in races:
        d = dt.date.fromisoformat(r["date"])
        if not first_day <= d <= last_day or (target and r["id"] == target["id"]) or r["id"] in anchor_ids:
            continue
        for k, f in ((0, 1 - cut[r["priority"]]), (1, 1 - cut[r["priority"]] / 2)):
            wk = next((w for w in weeks if w["start"] <= d + dt.timedelta(weeks=k) < w["start"] + 7 * ONE), None)
            if not wk or wk["phase"] in ("Taper", "Race week", "Checkpoint"):
                continue
            for s in wk["sessions"]:
                if s[1] not in ("Race", "Rest", "Mobility") and s[5] is None and (k or s[0] < d):
                    s[2], s[3] = s[2] * f, s[3] * f
    count, slot, alias = {}, {}, {}
    for w in weeks:  # refs come before locks and edits, which find sessions by them
        for s in w["sessions"]:
            if s[5] is None:
                n = count[s[0], s[1]] = count.get((s[0], s[1]), -1) + 1
                s[5] = f"p:{s[0].isoformat()}|{s[1]}|{n}"
                tk = tkey.get(id(s))
                if tk:  # a session of the weekly rhythm is named by its slot in the week, not its day
                    m = slot[w["start"], tk[0], s[1]] = slot.get((w["start"], tk[0], s[1]), -1) + 1
                    alias[s[5]] = s[5] = f"p:{w['start'].isoformat()}|{tk[0]}|{s[1]}|{m}"
                    wk = (w["meta"].get(id(s)) or {}).get("work")
                    if wk:  # what the session is for and how big it is, for the ladder the plan page draws
                        w["work"][s[5]] = dict(key=tk[0], zone=wk["zone"], min=round(wk["work_s"] / 60), r=wk["r"],
                                               text=s[4][:24], held=w["meta"][id(s)]["wait"])
        del w["meta"]
    apply_weeks(weeks, weeks_cfg or [], today)
    apply_locks(weeks, locks or [], today)
    apply_edits(weeks, edits or [], last_day, alias, orphans, today, shelved)
    touched = set()
    for sc in sorted(scheduled or [], key=lambda x: x["date"]):  # the athlete's own sessions win over the plan's
        d = dt.date.fromisoformat(sc["date"])
        if not first_day <= d <= last_day:
            continue
        for w in weeks:
            w["sessions"] = [x for x in w["sessions"] if x[0] != d or x[1] == "Race"]
        IF, dur = SCHED_KINDS[sc["kind"]][0], sched_duration(p, sc) or 3600
        add(d, sc["sport"], dur, dur / 3600 * IF * IF * 100, sched_desc(p, sc), "s:" + sc["uid"])
        wk = next(w for w in weeks if w["start"] <= d < w["start"] + 7 * ONE)
        mine = lambda x: is_theirs(x[5]) or x[1] == "Race" or is_team(x)
        if sc["kind"] == "Long":  # one long session a week: the plan's own becomes an easy one
            same = [x for x in wk["sessions"] if x[1] == sc["sport"] and x[0] != d and not mine(x) and x[2] >= 3600]
            if same:
                x = max(same, key=lambda x: x[2])
                x[2] = max(1800, x[2] * 0.5)
                x[3] = plan_load(x[1], x[2])
                x[4] = f"Easy {x[1].lower()} Z2, shorter this week: your long {sc['sport'].lower()} is on {d:%A}."
        if IF >= 0.85 or sc["kind"] == "Long":  # no hard session the day after a hard one
            for x in on(d + ONE):
                if not mine(x) and is_hard(x):
                    x[3] = plan_load(x[1], x[2])
                    x[4] = (
                        f"Easy {x[1].lower()} Z2, conversational: yesterday was your {sc['kind'].lower()} {sc['sport'].lower()}."
                    )
        touched.add(wk["start"])
    for wk in weeks:  # the week keeps its planned hours: what the athlete added is paid for by trimming the plan's own
        if wk["start"] not in touched:
            continue
        theirs = lambda x: is_theirs(x[5]) or x[1] == "Race" or is_team(x)
        mine_s = sum(x[2] for x in wk["sessions"] if theirs(x) and x[1] != "Race")
        ours = [x for x in wk["sessions"] if not theirs(x)]
        own_s = sum(x[2] for x in ours)
        if own_s and mine_s + own_s > wk["target_s"]:
            f = max(0.5, max(0.0, wk["target_s"] - mine_s) / own_s)
            if f < 0.97:
                for x in ours:
                    x[2], x[3] = x[2] * f, x[3] * f
                    if x[1] not in ("Rest", "Mobility", "Strength"):
                        x[4] += " Trimmed to fit the session you added."
    adapt_plan(p, weeks, issues or [])
    for w in weeks:
        for x in w["sessions"]:
            if not is_theirs(x[5]) and x[1] not in ("Race", "Rest"):
                x[4] = fit_reps(sync_minutes(x[4], x[2]), x[1], x[2])
        w["sessions"] = sorted(
            (tuple(s) for s in w["sessions"] if s[0] >= first_day), key=lambda s: (s[0], s[1] == "Race")
        )
        w["hours"] = sum(s[2] for s in w["sessions"] if s[1] != "Race") / 3600
    return target, weeks


# ---------------------------------------------------------------- health: injuries, illness, fatigue


def test_update(kind, v):
    """The profile change a field-test result means. Raises ValueError (or its cousins) on a result that makes no
    sense; apply_test and preview_test both go through it so the preview can never disagree with the save."""
    if kind == "ftp":
        upd = {"ftp": round(float(v[0]) * 0.95)}
    elif kind == "lthr":
        upd = {"lthr": float(v[0])}
    elif kind == "maxhr":
        upd = {"max_hr": float(v[0])}
    elif kind == "css":
        upd = {"css": (parse_clock(v[0]) - parse_clock(v[1])) / 2 / (YD if imp() else 1)}
    else:
        d, t = from_ui("dist", v[0]), parse_clock(v[1])
        upd = {"run_thr_pace": threshold_from_race(d, t), "recent_race_km": d, "recent_race_s": t}
    if any(not x > 0 for x in upd.values()):
        raise ValueError("Result must be positive")
    follow_lthr(upd)
    return upd


FIELD_TESTS = {  # kind -> (sport, minutes, load, what to do): what "schedule this test" puts on the calendar
    "ftp": ("Bike", 60, 75, "FTP test. Warm up 15 min, 5 min all-out, 10 min easy, then 20 min as hard as you can "
            "evenly hold. FTP is 95% of that 20-min average."),
    "lthr": ("Run", 45, 55, "LTHR test. After a warm-up, a solo 30-minute all-out effort, lapping at 10 min. LTHR is "
             "your average heart rate over the last 20 minutes."),
    "maxhr": ("Run", 40, 50, "Max heart rate test. Thorough warm-up, 3 min hard, then a 1-min all-out uphill finish. "
              "Record the peak. Only when healthy and used to hard efforts."),
    "css": ("Swim", 45, 40, "CSS test. Warm up, 400 all-out, rest 5-10 min, then 200 all-out. CSS is "
            "(T400 - T200) / 2 per 100."),
    "race": ("Run", 40, 60, "Threshold time trial. A fair, flat 5K as hard as you can pace it; the result sets "
             "your run threshold."),
}


def issue_from_row(r):
    return dict(
        id=r["id"],
        kind=r["kind"],
        name=r["name"],
        area=r["area"] or "",
        side=r["side"] or "",
        severity=int(r["severity"] or 1),
        sports=json.loads(r["sports"] or "[]"),
        start=r["start"],
        end=r["end"] or None,
        ramp_days=r["ramp_days"],
        notes=r["notes"] or "",
    )


def issue_effect(i):
    """What an open issue does to the plan, in the words adapt_session acts on."""
    k, sv, sports = i["kind"], i["severity"], " and ".join(i["sports"]).lower()
    if sv >= 5 or (k == "Illness" and sv >= 3):
        return "plan rests you"
    if k in ("Illness", "Fatigue") or not i["sports"]:
        return "plan volume and intensity reduced"
    if sv >= 3:
        return f"plan swaps {sports} for cross-training"
    return f"{sports} kept easy" + (" and shorter" if sv == 2 else "")


def gear_from_row(r):
    return dict(
        id=r["id"],
        name=r["name"],
        kind=r["kind"] or "Other",
        sports=json.loads(r["sports"] or "[]"),
        purchased=r["purchased"] or "",
        retire_km=r["retire_km"],
        active=bool(r["active"]),
        is_default=bool(r["is_default"]),
        notes=r["notes"] or "",
    )


def suggest_ramp_days(i, end=None):
    """How long the graded return should run: a floor from severity, stretched for an episode that dragged on -
    a few lost days barely need easing back into, a month out does."""
    sev = int(i["severity"] or 1)
    end = end or i.get("end")
    episode = (dt.date.fromisoformat(end) - dt.date.fromisoformat(i["start"])).days + 1 if end else 1
    return max(RAMP_BASE_DAYS.get(sev, 10), min(28, round(episode * 0.5)))


def active_on(issues, day):
    d = day.isoformat()
    return [i for i in issues if i["start"] <= d and (not i["end"] or d <= i["end"])]


def swap_sport(p, sport, restricted):
    for s in SWAP.get(sport, ["Bike", "Swim"]):
        if s in p["sports"] and s not in restricted:
            return s, SWAP_DESC[s]
    return "Other", "Cross-train: elliptical, aqua jogging or an upper-body erg, whichever is pain-free"


def adapt_session(p, s, issues):
    """Rewrite one planned session for active or recently resolved health issues. Returns a list of sessions."""
    day, sport, dur, tss, desc, rid = s
    if sport in ("Race", "Rest", "Mobility"):
        return [list(s)]
    act = active_on(issues, day)
    ramp_of = lambda i: DEFAULT_RAMP_DAYS if i.get("ramp_days") is None else i["ramp_days"]
    recent = [i for i in issues if i["end"] and 0 < (day - dt.date.fromisoformat(i["end"])).days <= ramp_of(i)]
    if not act and not recent:
        return [list(s)]
    notes, factor, easy, swapped = [], 1.0, False, None
    for i in act:
        k, sv, nm = i["kind"], i["severity"], i["name"]
        if sv >= 5 or (k == "Illness" and sv >= 3):
            why = (
                "No training with fever or symptoms below the neck."
                if k == "Illness"
                else "Recovery is the training today."
            )
            return [[day, "Rest", 0, 0.0, f"Rest: {nm}. {why}", None]]
        if k == "Illness":
            factor, easy = min(factor, 0.6), True
            notes.append(f"{nm}: easy only, stop if you feel worse")
        elif k == "Fatigue":
            factor, easy = min(factor, {1: 0.85, 2: 0.7, 3: 0.55, 4: 0.35}[sv]), True
            notes.append(f"{nm}: reduced load, no intensity")
        elif sport == "Strength":
            if sv >= 2:
                notes.append(f"{nm}: work around it with upper body, core and pain-free movements only")
        elif sport in i["sports"]:
            if sv == 1:
                easy = True
                notes.append(f"{nm}: keep it easy, stop if pain goes above 3/10")
            elif sv == 2:
                factor, easy = min(factor, 0.6), True
                notes.append(f"{nm}: shortened, and pain must stay under 3/10")
            elif not swapped:
                restricted = set().union(*(j["sports"] for j in act if j["kind"] in ("Injury", "Other")))
                swapped = swap_sport(p, sport, restricted)
                notes.append(f"Swapped from {sport.lower()} for {nm}: {swapped[1]}")
                if sv == 4:
                    factor, easy = min(factor, 0.6), True
    for i in recent:
        if i["kind"] == "Injury" and sport not in i["sports"]:
            continue
        since = (day - dt.date.fromisoformat(i["end"])).days
        ramp = ramp_of(i)
        half = max(1, ramp // 2)  # first half of the ramp at half volume, second half at three-quarters
        f = (0.5 if since <= half else 0.75) if i["kind"] != "Fatigue" else 0.8
        factor, easy = min(factor, f), easy or since <= half
        notes.append(f"Returning after {i['name']}: {f:.0%} volume")
    if not notes:
        return [list(s)]
    hz = hr_zones(p)
    text = ". ".join(notes) + "."
    if easy:
        text += f" Keep it Z1-Z2 ({hz[1][1]:.0f}-{hz[1][2]:.0f} bpm), no intervals."
    text += f" Originally planned: {desc}"
    return [[day, swapped[0] if swapped else sport, dur * factor, tss * factor * (0.7 if easy else 1), text, rid]]


def adapt_plan(p, weeks, issues):
    """Apply health issues to every planned session, add daily rehab for injuries, collapse rest days."""
    if not issues:
        return
    for w in weeks:
        out = [x for s in w["sessions"] for x in adapt_session(p, s, issues)]
        for k in range(7):
            d = w["start"] + ONE * k
            inj = [i for i in active_on(issues, d) if i["kind"] == "Injury"]
            if inj:
                i = max(inj, key=lambda x: x["severity"])
                out.append(
                    [d, "Mobility", 900, 5.0, f"Rehab for {i['name']}: {BODY.get(i['area'], BODY['Other'])[1]}", None]
                )
        rest_days = {s[0] for s in out if s[1] == "Rest"}
        seen, kept = set(), []
        for s in out:
            if s[0] in rest_days and s[1] not in ("Rest", "Mobility", "Race"):
                continue
            if s[1] == "Rest" and s[0] in seen:
                continue
            if s[1] == "Rest":
                seen.add(s[0])
            kept.append(s)
        w["sessions"] = kept


def fatigue_signals(rows, series, today):
    """Warning signs of accumulated fatigue from the last 7 days vs a 4-week baseline."""

    def mean(rs, k):
        v = [r[k] for r in rs if r[k] is not None]
        return sum(v) / len(v) if v else None

    age = lambda r: (today - dt.date.fromisoformat(r["date"])).days
    last7 = [r for r in rows if 0 <= age(r) < 7]
    base = [r for r in rows if 7 <= age(r) < 35]
    last10 = [r for r in rows if 0 <= age(r) < 10]
    sig = []
    a, b = mean(last7, "rhr"), mean(base, "rhr")
    if a and b and a > b + 3:
        sig.append(f"Resting HR is up {a - b:.0f} bpm on your 4-week baseline")
    a, b = mean(last7, "hrv"), mean(base, "hrv")
    if a and b and a < b * 0.9:
        sig.append(f"HRV is {100 - a / b * 100:.0f}% below your 4-week baseline")
    f = [r["fatigue"] for r in last10 if r["fatigue"]]
    if len(f) >= 4 and sum(f) / len(f) >= 3.5:
        sig.append(f"You've rated fatigue {sum(f) / len(f):.1f}/5 on average over the last 10 days")
    a = mean(last7, "sleep_h")
    if a and a < 6.5:
        sig.append(f"Sleep is averaging {a:.1f} h over the last week")
    a = mean(last7, "soreness")
    if a and a >= 3.5:
        sig.append("Muscle soreness has stayed high all week")
    tsb14 = [x[3] for x in series[-14:]]
    if tsb14 and sum(tsb14) / len(tsb14) < -20:
        sig.append("Training stress balance has been below -20 for two weeks")
    return sig


def say(key, **kw):
    """One user-facing line from the catalog. Missing keys surface loudly rather than printing an empty box."""
    try:
        return COPY[key].format(**kw)
    except KeyError:
        return f"[missing copy: {key}]"


# ---------------------------------------------------------------- the coach: what today should actually be
# The plan is a template written weeks ago. This is the part that reads what you have actually done and how you
# have actually felt, and rewrites today before you see it. Everything here works from training load alone, so
# an athlete who never fills in a check-in still gets a real answer; check-ins sharpen it rather than unlock it.


def workout_if(dur_s, tss):
    """Intensity factor implied by a session's load and length. The inverse of TSS = hours * IF^2 * 100."""
    h = (dur_s or 0) / 3600
    return min(1.25, max(0.3, math.sqrt((tss or 0) / h / 100))) if h > 0.05 and tss else 0.65


def recovery_hours(dur_s, tss, sport, ctl=None):
    """How long a session needs before the body is square again: a load-and-intensity curve fitted to the usual rules
    of thumb (a threshold hour costs about two days, an easy hour about half of one) for someone with a fitness of
    50, scaled to the athlete's own. 150 TSS is a week's worth of trouble for a beginner and a Tuesday for a pro.
    ponytail: a real EPOC model would need beat-by-beat HR we do not store."""
    if sport in ("Rest", "Mobility") or not tss:
        return 0.0
    e, h = effort_of(sport, dur_s, tss), (dur_s or 0) / 3600
    hours = h * e * e * 100 * (0.22 + 0.22 * e) * (0.5 if sport == "Strength" else 1)
    return min(96.0, hours * (min(1.4, max(0.45, (50 / max(ctl, 5)) ** 0.7)) if ctl else 1.0))


def _ended_at(w, p):
    """When a logged session finished. Uses the recorded start when there is one, otherwise the hour this
    athlete usually trains, so the recovery clock is never wildly out."""
    day = dt.date.fromisoformat(w["date"])
    if w["start"]:
        try:
            return dt.datetime.fromisoformat(w["start"]) + dt.timedelta(seconds=w["dur_s"] or 0)
        except ValueError:
            pass
    return at(day, p.get("train_time", "07:00")) + dt.timedelta(seconds=w["dur_s"] or 0)


def recovery_clock(rows, p, now=None, ctl=None):
    """Hours of recovery still owed, and what is owing them. Sessions stack: the biggest debt counts in full and
    the rest add a share, because two hard days in a row cost more than the harder of the two alone."""
    now = now or dt.datetime.now()
    owed = []
    for w in rows:
        if not 0 <= (now.date() - dt.date.fromisoformat(w["date"])).days <= 5:
            continue  # filtered rather than broken out of: this must not depend on how rows are sorted
        full = recovery_hours(w["dur_s"], w["tss"], w["sport"], ctl)
        if full <= 0:
            continue
        left = full - (now - _ended_at(w, p)).total_seconds() / 3600
        if left > 0.5:
            owed.append((left, w))
    if not owed:
        return dict(hours=0.0, until="", items=[])
    owed.sort(reverse=True, key=lambda x: x[0])
    total = min(96.0, owed[0][0] + 0.35 * sum(x[0] for x in owed[1:]))  # stacked, but never more than four days
    return dict(
        hours=round(total, 1),
        until=(now + dt.timedelta(hours=total)).isoformat(timespec="minutes"),
        items=[
            dict(
                id=w["id"] if "id" in w.keys() else None,
                date=w["date"],
                sport=w["sport"],
                dur=hms(w["dur_s"] or 0),
                tss=round(w["tss"] or 0),
                left=round(left, 1),
            )
            for left, w in owed[:4]
        ],
    )


def load_state(rows, series, p, today=None, now=None, before=None):
    """Everything the coach reasons from: acute vs chronic load, how spiky and how monotonous the last week was,
    how many hard days are stacked up, how long since a genuine day off, and what is still owed in recovery.
    `before` is load_history's (first day, load a day before it): what stands in for the weeks not on record."""
    today = today or dt.date.today()
    by_day, hard_days = {}, set()
    for w in rows:
        d = dt.date.fromisoformat(w["date"])
        by_day[d] = by_day.get(d, 0.0) + (w["tss"] or 0)
        if was_hard(w):
            hard_days.add(d)
    first = min([*by_day, today])
    if before:
        first, seed = before[0], before[1]
    known = lambda d: by_day.get(d, 0.0) if d >= first or not before else seed
    day = lambda n: by_day.get(today - ONE * n, 0.0)
    week = [by_day.get(today - ONE * i, 0.0) for i in range(7)]
    acute = sum(known(today - ONE * i) for i in range(7)) / 7
    chronic = sum(known(today - ONE * i) for i in range(28)) / 28
    if not before and (today - first).days < 13:
        chronic = 0.0  # under two weeks on record there is no "usual" to compare with
    mean7 = sum(week) / 7
    sd7 = (sum((x - mean7) ** 2 for x in week) / 7) ** 0.5
    monotony = mean7 / sd7 if sd7 > 1 else (3.0 if mean7 > 10 else 0.0)  # every day the same is the risky shape
    streak = 0
    while (today - ONE * (streak + 1)) in hard_days and streak < 14:
        streak += 1
    if today in hard_days:
        streak += 1
    since_rest, d = 0, today if by_day.get(today, 0.0) > 0 else today - ONE
    while by_day.get(d, 0.0) > 0 and since_rest < 40:  # length of the run of days without one off
        since_rest, d = since_rest + 1, d - ONE
    ctl = series[-1][1] if series else 0
    return dict(
        today_tss=round(day(0)),
        yesterday_tss=round(day(1)),
        last48=round(day(0) + day(1)),
        last72=round(day(0) + day(1) + day(2)),
        week_tss=round(sum(week)),
        acwr=round(acute / chronic, 2) if chronic > 3 else None,
        monotony=round(monotony, 2),
        strain=round(sum(week) * monotony),
        hard_streak=streak,
        since_rest=since_rest,
        trained_today=day(0) > 0,
        tsb=round(series[-1][3]) if series else 0,
        ctl=round(ctl),
        recovery=recovery_clock(rows, p, now, ctl),
        by_day=by_day,
    )


def daily_advice(state, readiness_score, active_issues=(), today=None, ctx=None):
    """The verdict for today and, in plain words, every reason behind it. Reasons are ordered by how much they
    moved the answer, so the first line is always the one that actually decided it. `ctx` (advice_context) is what
    the load numbers can't see: the plan's phase, a gap in the log, a race close ahead, and whether the load of the
    last week is the load the plan asked for. A plan already spaces its hard days and pays for its long ones, so
    being tired from doing it is not news: on plan, only how the athlete feels or a genuine extreme changes today."""
    today = today or dt.date.today()
    ctx = ctx or {}
    rec, votes = state["recovery"], []
    vote = lambda level, why, load=False: votes.append((ORDER.index(level), level, why, load))
    hours, streak, rest_days = rec["hours"], state["hard_streak"], state["since_rest"]
    acwr, monotony, tsb = state["acwr"], state["monotony"], state["tsb"]
    if active_issues:
        worst = max(active_issues, key=lambda i: i["severity"])
        vote(
            "easy" if worst["severity"] <= 2 else "rest",
            say("advice.issue", name=worst["name"], severity=SEVERITY[worst["severity"]].lower()),
        )
    if streak >= 3:
        vote("rest", say("advice.streak.many", n=streak), streak == 3)
    elif streak == 2 and hours >= 14:
        vote("rest", say("advice.streak.owed", hours=hours), True)
    elif streak == 2:
        vote("easy", say("advice.streak.two"), True)
    if hours >= 30:
        vote("rest", say("advice.recovery.deep", hours=hours), hours < 60)
    elif hours >= 14:
        vote("easy", say("advice.recovery.some", hours=hours), True)
    elif hours >= 6:
        vote("moderate", say("advice.recovery.tail", hours=hours), True)
    if rest_days >= 12:
        vote("rest", say("advice.rest.none", n=rest_days))
    elif rest_days >= 8:
        vote("easy", say("advice.rest.few", n=rest_days), True)
    if acwr is not None:
        if acwr >= 1.6:
            vote("rest", say("advice.acwr.spike", acwr=acwr))
        elif acwr >= 1.35:
            vote("easy", say("advice.acwr.high", acwr=acwr), True)
        elif acwr < 0.8 and state["ctl"] > 25:
            vote("push", say("advice.acwr.low", acwr=acwr), True)
    if monotony >= 2.2 and state["week_tss"] > 250:
        vote("easy", say("advice.monotony", monotony=monotony), True)
    if readiness_score is not None:
        if readiness_score < 45:
            vote("rest", say("advice.ready.poor", score=readiness_score))
        elif readiness_score < 60:
            vote("easy", say("advice.ready.low", score=readiness_score))
        elif readiness_score < 75:
            vote("moderate", say("advice.ready.mid", score=readiness_score))
        elif readiness_score >= 88 and hours <= 3:
            vote("push", say("advice.ready.good", score=readiness_score), True)
    if ctx.get("new"):  # nothing on record: every load number is a guess from setup, and none of them is news
        votes = [v for v in votes if not v[3]]
        if not votes:
            return dict(level="normal", label=VERDICTS["normal"][0], reasons=[say("advice.new")], others=[])
    if tsb <= -35:
        vote("rest", say("advice.form.hole", tsb=tsb))
    elif tsb <= -22:
        vote("easy", say("advice.form.low", tsb=tsb), True)
    elif tsb >= 8 and state["ctl"] > 20:
        vote("push", say("advice.form.fresh", tsb=tsb), True)
    if (ctx.get("gap") or 0) >= 7:
        vote("easy", say("advice.gap", n=ctx["gap"]))
    # the plan's own load, on a morning the body has no complaint: expected, so it explains rather than decides
    expected = []
    if ctx.get("on_plan") and not active_issues and (readiness_score is None or readiness_score >= 70):
        expected = [v for v in votes if v[3]]
        votes = [v for v in votes if not v[3]]
        if any(v[0] < ORDER.index("normal") for v in expected):
            vote("normal", say("advice.on_plan", done=ctx["did"], planned=ctx["planned"]))
        elif (readiness_score or 0) >= 85:
            vote("normal", say("advice.ready.plan", score=readiness_score))
            expected = [v for v in expected if v[1] != "push"]
    # freshness is the point of a recovery week, a taper or race week, not a licence to go harder
    calm = None
    if ctx.get("race_in") is not None and ctx["race_in"] <= 7:
        calm = say("advice.race.near", name=ctx["race_name"], n=ctx["race_in"])
    elif ctx.get("phase") in ("Recovery", "Taper", "Race week"):
        calm = say("advice.phase.fresh", phase=ctx["phase"].lower())
    if calm and any(v[1] == "push" for v in votes + expected):
        votes = [v for v in votes if v[1] != "push"]
        expected = [v for v in expected if v[1] != "push"]
        vote("normal", calm)
    if not votes:
        vote("normal", say("advice.nothing"))
    votes.sort(key=lambda v: v[0])  # stable: within a level the earlier, more specific rule leads
    level = votes[0][1]
    # only reasons that argue for at least as much caution as the verdict belong in the explanation
    reasons = [v[2] for v in votes if v[0] <= ORDER.index(level)] or [votes[0][2]]
    return dict(
        level=level,
        label=VERDICTS[level][0],
        reasons=reasons,
        others=[v[2] for v in votes if v[0] > ORDER.index(level)] + [v[2] for v in expected],
    )


def advice_context(rows, weeks, races, today):
    """What the verdict needs beyond load: this week's phase, days since the last logged session, the next A/B race
    (whether or not the plan is built toward it), and whether the last week's load is what the plan asked for."""
    phase = next((w["phase"] for w in weeks if w["start"] <= today < w["start"] + 7 * ONE), None)
    past = [r["date"] for r in rows if r["date"] < today.isoformat()]
    gap = (today - dt.date.fromisoformat(max(past))).days if past else None
    if any(r["date"] == today.isoformat() for r in rows):
        gap = 0
    up = sorted((r for r in races if r["date"] >= today.isoformat() and r.get("priority") in ("A", "B")),
                key=lambda r: r["date"])
    nxt = up[0] if up else None
    want, got = {}, {}
    for w in weeks:
        for s in w["sessions"]:
            want[s[0]] = want.get(s[0], 0.0) + (s[3] or 0)
    for r in rows:
        d = dt.date.fromisoformat(r["date"])
        got[d] = got.get(d, 0.0) + (r["tss"] or 0)
    began = min((w["start"] for w in weeks), default=today)
    days = [today - ONE * k for k in range(1, 8) if today - ONE * k >= began]
    planned, did = sum(want.get(d, 0) for d in days), sum(got.get(d, 0) for d in days)
    last = lambda x: sum(x.get(d, 0) for d in days[:2])
    on_plan = len(days) >= 3 and planned > 0 and did <= planned * 1.15 + 15 and last(got) <= last(want) * 1.2 + 15
    return dict(
        phase=phase, gap=gap, new=not rows,
        race_in=(dt.date.fromisoformat(nxt["date"]) - today).days if nxt else None,
        race_name=nxt["name"] if nxt else "",
        on_plan=on_plan, planned=round(planned), did=round(did),
    )


def adapt_for_load(p, sessions, advice, state):
    """Rewrite today's planned sessions to match the verdict. Mirrors adapt_session, which does the same job for
    injury and illness; this one answers to training load and recovery instead."""
    level = advice["level"]
    if level in ("normal", "push") or not sessions:
        return [list(s) for s in sessions]
    why = advice["reasons"][0]
    if level == "rest":
        planned = ", ".join(sorted({s[1] for s in sessions if s[1] not in ("Rest", "Race")}))
        text = (
            say("session.rest.had", why=why, planned=planned.lower()) if planned else say("session.rest.empty", why=why)
        )
        # rehab is part of resting an injury, not training: a day off keeps it
        return [[sessions[0][0], "Rest", 0, 0.0, text, None]] + [list(s) for s in sessions if s[1] == "Mobility"]
    factor = VERDICTS[level][1]
    hz, out = hr_zones(p), []
    for s in sessions:
        day, sport, dur, tss, desc, rid = s
        # rehab, strength and anything an injury or illness already rewrote keep that one rewrite
        if sport in ("Race", "Rest", "Mobility", "Strength") or " Originally planned: " in desc:
            out.append(list(s))
            continue
        if level == "easy":
            text = say("session.easy", why=why, lo=hz[1][1], hi=hz[1][2], was=desc)
            out.append([day, sport, dur * factor, tss * factor * 0.7, text, rid])
        else:
            out.append([day, sport, dur * factor, tss * factor * 0.85, say("session.moderate", why=why, was=desc), rid])
    return out


def coached_today(p, open_today, advice, state, today):
    """The coach's rewrite of today, unless the athlete said to keep what was planned."""
    if p.get("coach_keep") == today.isoformat():
        return [list(s) for s in open_today]
    return adapt_for_load(p, open_today, advice, state)


def planned_drop(issues, weeks, today):
    """Why fitness is meant to be falling right now, in words for the status line, or "" if it is not."""
    if issues:
        i = issues[0]
        return f"your {i['area'].lower()} settles" if i["kind"] == "Injury" and i["area"] else "you recover"
    phase = next((w["phase"] for w in weeks if w["start"] <= today < w["start"] + 7 * ONE), None)
    return {"Recovery": "this recovery week", "Taper": "the taper", "Race week": "race week"}.get(phase, "")


def training_status(rows, series, state, days_to_race=None, why=""):
    """Productive, overreaching, detraining and the rest - from the direction fitness is moving and what it is
    costing. Garmin calls this training status; the inputs are the same ones, the labels are the standard ones.
    `why` names a planned reason for a drop (an injury, a recovery week, the taper): that is recovery, not loss."""
    logged = [r["date"] for r in rows]
    young = not logged or (dt.date.today() - dt.date.fromisoformat(min(logged))).days < 14
    if len(series) < 21 or state["ctl"] < 5 or young:  # two weeks of log is the least that has a direction
        return dict(status="No data", colour=STATUS_COLOUR["No data"], ramp=0.0, detail=say("status.none"))
    ramp = round(series[-1][1] - series[-8][1], 1)  # CTL change over the last week
    ramp4 = round(series[-1][1] - series[-29][1], 1) if len(series) > 29 else ramp
    tsb, acwr, ef = state["tsb"], state["acwr"], efficiency_trend(rows)
    if ramp <= -4 and why:
        s, d = "Recovery", say("status.planned", drop=abs(ramp), why=why)
    elif ramp <= -4:
        s, d = "Detraining", say("status.detraining", drop=abs(ramp))
    elif acwr is not None and acwr >= 1.5 or tsb <= -32:
        s, d = "Overreaching", say(
            "status.overreach.load" if acwr and acwr >= 1.5 else "status.overreach.form", tsb=tsb
        )
    elif tsb >= 5 and state["ctl"] >= 25 and days_to_race is not None and days_to_race <= 21:
        s, d = "Peaking", say("status.peaking")
    elif ramp >= 1.5 and tsb > -32:
        s, d = "Productive", say("status.productive", ramp=ramp)
    elif ramp >= 1.5 and ef is not None and ef < -3:
        s, d = "Unproductive", say("status.unproductive")
    elif state["week_tss"] < state["ctl"] * 4 and tsb > -10:
        s, d = "Recovery", say("status.recovery")
    else:
        s, d = "Maintaining", say("status.maintaining")
    return dict(status=s, colour=STATUS_COLOUR[s], ramp=ramp, ramp4=ramp4, ef=ef, detail=d)


def efficiency_trend(rows, today=None):
    """Percent change in aerobic efficiency - output per heartbeat - over six weeks against the six before. Rising
    means the same work is costing you less. Only steady aerobic sessions with heart rate count, because intervals
    make the number meaningless, and a ride counts only with power: its speed is mostly wind, hills and drafting."""
    today = today or dt.date.today()
    buckets = {}
    for w in rows:
        ride = w["sport"] in ("Bike", "Brick")
        out = (w["avg_w"] if "avg_w" in w.keys() else None) if ride else (w["dist_km"] or 0) * 1000 / (w["dur_s"] or 1)
        if w["sport"] not in ("Run", "Bike", "Brick") or not w["avg_hr"] or not out or (w["dur_s"] or 0) < 1500:
            continue
        if w["avg_hr"] < 90 or was_hard(w):
            continue
        age = (today - dt.date.fromisoformat(w["date"])).days
        if 0 <= age < 84:
            buckets.setdefault("Bike" if ride else "Run", ([], []))[age >= 42].append(out / w["avg_hr"])
    ch = [(sum(a) / len(a)) / (sum(b) / len(b)) - 1 for a, b in buckets.values() if len(a) >= 3 and len(b) >= 3]
    return round(sum(ch) / len(ch) * 100, 1) if ch else None


def intensity_mix(rows, today=None, days=28):
    """How the last four weeks split across easy, moderate and hard - by time, not session count. The classic finding
    is that most training should sit in the first band; the middle is where amateurs quietly lose the plot."""
    today = today or dt.date.today()
    band = [0.0, 0.0, 0.0]
    for w in rows:
        if (today - dt.date.fromisoformat(w["date"])).days >= days or not w["dur_s"]:
            continue
        if w["sport"] in ("Rest", "Mobility", "Strength"):
            continue
        band = [a + b / 3600 for a, b in zip(band, bands_of(w))]
    total = sum(band)
    if total < 2:
        return None
    pct = [round(x / total * 100) for x in band]
    pct[0] = 100 - pct[1] - pct[2]
    note = say(
        (
            "mix.polarised"
            if pct[0] >= 72 and pct[2] >= 4
            else "mix.grey" if pct[1] >= 30 else "mix.too_easy" if pct[2] < 4 else "mix.too_hard" if pct[2] >= 25
            else "mix.close"
        ),
        moderate=pct[1],
        hard=pct[2],
        easy=pct[0],
    )
    return dict(
        hours=round(total, 1),
        easy=pct[0],
        moderate=pct[1],
        hard=pct[2],
        note=note,
        bands=[
            dict(name="Easy", pct=pct[0], hours=round(band[0], 1), colour="#12b76a"),
            dict(name="Moderate", pct=pct[1], hours=round(band[1], 1), colour="#f5b400"),
            dict(name="Hard", pct=pct[2], hours=round(band[2], 1), colour="#f03d3d"),
        ],
    )


def threshold_drift(p, recs, ftp_floor=0.0, rows=()):
    """Your bests say one thing, your saved thresholds say another. Surfaces the gap and the number to change,
    but never changes it - a PR can be a downhill course or a short GPS track, and only you know which. Everything
    downstream (zones, load, paces, predictions) is only as good as these, so each one the log can check is checked."""
    out, today = [], dt.date.today()
    ago = lambda iso: (today - dt.date.fromisoformat(iso)).days
    best = {(e["sport"], e["key"]): e for e in recs["events"]
            if e.get("have") and not e.get("training") and e["date"] and ago(e["date"]) <= 120}
    say_when = lambda e: f"Your {e['label']} of {e['time']} on {_nice_date(dt.date.fromisoformat(e['date']))}"
    for key, km in (("5k", 5.0), ("10k", 10.0), ("half", 21.0975)):
        e = best.get(("Run", key))
        if not e:
            continue
        implied = threshold_from_race(km, e["secs"])
        gain = p["run_thr_pace"] - implied
        if gain >= 4:  # at least four seconds a kilometre, otherwise it is noise
            out.append(
                dict(
                    what="Run threshold pace",
                    key="run_thr_pace",
                    now=fd("pace", p["run_thr_pace"]),
                    suggested=fd("pace", implied),
                    value=implied,
                    gain=f"{gain:.0f} s/km faster",
                    why=f"{say_when(e)} implies it.",
                )
            )
            break
    if ftp_floor >= p["ftp"] * 1.03:
        out.append(
            dict(
                what="FTP",
                key="ftp",
                now=f"{p['ftp']:.0f} W",
                suggested=f"{ftp_floor:.0f} W",
                value=round(ftp_floor),
                gain=f"{ftp_floor - p['ftp']:.0f} W higher",
                why="A ride in the last eight weeks averaged more than your FTP can explain.",
            )
        )
    short, long = best.get(("Swim", "400m")), best.get(("Swim", "1500m"))
    if long:  # two distances give CSS by definition; a 1500 alone is raced a touch slower than it
        both = short and long["secs"] > short["secs"] * 3
        css = (long["secs"] - short["secs"]) / 11 if both else long["secs"] / 15 - 1.5
        if p["css"] - css >= 1.5 and css > 45:
            out.append(dict(
                what="Critical swim speed", key="css", now=fd("swim", p["css"]), suggested=fd("swim", css),
                value=round(css, 1), gain=f"{p['css'] - css:.0f} s per 100 faster",
                why=f"{say_when(long)}{' and your 400 m imply' if both else ' implies'} it."))
    recent = [r for r in rows if ago(r["date"]) <= 90 and r["avg_hr"] and r["sport"] in ("Run", "Bike", "Brick")]
    # 35 to 75 minutes flat out is ridden or run right around threshold heart rate
    tests = [r for r in recent if (r["rpe"] or 0) >= 8 and 2100 <= (r["dur_s"] or 0) <= 4500]
    top = max(tests, key=lambda r: r["avg_hr"], default=None)
    if top and top["avg_hr"] >= p["lthr"] + 3 and top["avg_hr"] < p["max_hr"]:
        out.append(dict(
            what="Threshold heart rate", key="lthr", now=f"{p['lthr']:.0f} bpm", suggested=f"{top['avg_hr']:.0f} bpm",
            value=round(top["avg_hr"]), gain=f"{top['avg_hr'] - p['lthr']:.0f} bpm higher",
            why=f"You averaged {top['avg_hr']:.0f} for {hms(top['dur_s'])} on "
                f"{_nice_date(dt.date.fromisoformat(top['date']))}, longer than anyone holds above threshold."))
    peak = None
    for r in sorted(recent, key=lambda r: -r["avg_hr"])[:12]:  # the hardest dozen; reading every track would be slow
        v = track_top_hr(r["track"] if "track" in r.keys() else None) or r["avg_hr"]
        if v > (peak[0] if peak else p["max_hr"] + 1):
            peak = (v, r["date"])
    if peak:
        out.append(dict(
            what="Maximum heart rate", key="max_hr", now=f"{p['max_hr']:.0f} bpm", suggested=f"{peak[0]:.0f} bpm",
            value=round(peak[0]), gain=f"{peak[0] - p['max_hr']:.0f} bpm higher",
            why=f"You reached it on {_nice_date(dt.date.fromisoformat(peak[1]))}."))
    return out


# ---------------------------------------------------------------- life: sleep, habits, reminders, motivation


def seed_life(db):
    """Default habits and the starter quote collection, once per database. Stamped as ancient (updated=1, rev=0) with
    fixed ids, so every device seeds identical rows and any real edit or delete from another device wins over them."""
    if kv_get(db, "seeded_life") and not kv_get(db, "curated_life"):
        db.execute("INSERT OR REPLACE INTO kv VALUES('applying', '1')")
        for t in CURATED_QUOTES["drop"]:
            db.execute("DELETE FROM quotes WHERE text=? AND updated=1", (t,))
        for t in CURATED_QUOTES["unknown"]:
            db.execute("UPDATE quotes SET author='Unknown' WHERE text=? AND updated=1", (t,))
        for uid, old, new in CURATED_QUOTES["habits"]:
            db.execute("UPDATE habits SET name=? WHERE uid=? AND name=? AND updated=1", (new, uid, old))
        db.execute("DELETE FROM kv WHERE k='applying'")
    if not kv_get(db, "curated_life"):
        db.execute("INSERT OR REPLACE INTO kv VALUES('curated_life', '1')")
        db.commit()
    batches = ([("seeded_life", DEFAULT_QUOTES)] if not kv_get(db, "seeded_life") else []) + [
        (k, qs) for k, qs in QUOTE_BATCHES if not kv_get(db, k)
    ]
    if not batches:
        return
    db.execute("INSERT OR REPLACE INTO kv VALUES('applying', '1')")
    if not kv_get(db, "seeded_life"):
        for i, (uid, name) in enumerate(DEFAULT_HABITS):
            db.execute(
                "INSERT OR IGNORE INTO habits(uid, name, days, sort, updated, rev) VALUES(?,?,?,?,1,0)",
                (uid, name, json.dumps(list(range(7))), i),
            )
    for key, quotes in batches:
        for text, author in quotes:
            db.execute(
                "INSERT OR IGNORE INTO quotes(uid, text, author, updated, rev) VALUES(?,?,?,1,0)",
                ("q-" + hashlib.sha1(text.encode()).hexdigest()[:16], text, author),
            )
        db.execute("INSERT OR REPLACE INTO kv VALUES(?, '1')", (key,))
    db.execute("DELETE FROM kv WHERE k='applying'")
    db.commit()


def clock(s):
    """'HH:MM' (24 h) -> (h, m), validating."""
    h, m = (int(x) for x in str(s).strip().split(":"))
    if not (0 <= h < 24 and 0 <= m < 60):
        raise ValueError(s)
    return h, m


def at(day, hhmm):
    return dt.datetime.combine(day, dt.time(*clock(hhmm)))


def fmt12(t):
    return f"{t.hour % 12 or 12}:{t.minute:02d} {'AM' if t.hour < 12 else 'PM'}"


def sleep_goal(p):
    """Hours of sleep to plan for; 0 = auto (9 h for teens, whose need is 8-10 h; 8 h for adults)."""
    return float(p.get("sleep_goal") or (9 if int(p.get("age") or 30) < 18 else 8))


def wake_on(p, day):
    once = (p.get("wake_once") or {}).get(day.isoformat())  # one-off wake-up for a single date
    return at(day, once or (p["wake_weekday"] if day.weekday() in p.get("school_days", []) else p["wake_weekend"]))


def bedtime_before(p, day):
    """Lights-out time the night before `day` (so you wake at `day`'s wake time with your sleep goal banked)."""
    return wake_on(p, day) - dt.timedelta(hours=sleep_goal(p))


def streak(done_dates, sched, today):
    """Consecutive scheduled days done, ending today (or yesterday if today isn't done yet). Unscheduled days skip."""
    d, n = today, 0
    if today.weekday() in sched and today.isoformat() not in done_dates:
        d -= ONE
    for _ in range(400):
        if d.weekday() in sched:
            if d.isoformat() not in done_dates:
                break
            n += 1
        d -= ONE
    return n


# ---------------------------------------------------------------- nutrition


def bmr(p):
    return 10 * p["weight_kg"] + 6.25 * p["height_cm"] - 5 * p["age"] + (5 if p["sex"] == "M" else -161)


def carb_share(effort):
    """The share of a session's energy that comes from carbohydrate: about half when easy, most of it at threshold."""
    return max(0.4, min(0.9, 0.52 + 0.95 * (effort - 0.65)))


FFM = {"M": 0.86, "F": 0.77}  # lean share of body weight assumed for an endurance athlete
EA_FLOOR = 32.0  # kcal per kg of lean mass left after training; under ~30 hormones, bone and immunity pay for it


def daily_nutrition(p, sessions, goal, tomorrow=()):
    """sessions (and tomorrow's): [(sport, dur_s, kcal[, effort])], effort on effort_of's scale. Carbohydrate is a daily
    base plus what the training burns, so an easy 90 minutes and a threshold 90 no longer ask for the same plate, and
    61 minutes isn't a third more food than 59. It lands inside the ACSM/IOC ranges (3-5 g/kg on a light day, 6-10 for
    one to three hours, up to 12). A long day tomorrow starts tonight."""
    kg = p["weight_kg"]
    h = sum(s[1] for s in sessions) / 3600
    train = sum(s[2] for s in sessions)
    burnt = lambda day: sum(s[2] * carb_share(s[3] if len(s) > 3 else 0.68) / 4 for s in day)
    tdee = bmr(p) * ACTIVITY.get(p.get("activity"), 1.35) + train
    kcal = tdee + {"lose": -400 if h < 1.5 else -200, "gain": 300}.get(goal, 0)
    lean = kg * FFM["F" if _female(p) else "M"]
    floor = EA_FLOOR * lean + train
    guard = kcal < floor
    kcal = max(kcal, floor)
    protein = kg * (p.get("protein_gkg") or (2.2 if goal == "lose" else 1.8))
    ahead = min(1.5 * kg, max(0.0, burnt(tomorrow) - max(burnt(sessions), 1.6 * kg)) * 0.35)
    carbs = min(12 * kg, (3.2 if goal == "lose" else 3.8) * kg + burnt(sessions) + ahead)
    fat = (kcal - 4 * carbs - 4 * protein) / 9
    if fat < 0.8 * kg:  # keep fat at a healthy floor; trim carbs (not below 3 g/kg) to stay near target
        fat = 0.8 * kg
        carbs = max(3 * kg, (kcal - 4 * protein - 9 * fat) / 4)
    kcal = 4 * carbs + 4 * protein + 9 * fat
    return dict(
        hours=h,
        train_kcal=train,
        bmr=bmr(p),
        life=bmr(p) * (ACTIVITY.get(p.get("activity"), 1.35) - 1),
        tdee=tdee,
        kcal=kcal,
        carbs=carbs,
        protein=protein,
        fat=fat,
        cpk=carbs / kg,
        ahead=ahead,
        ea=(kcal - train) / lean,
        guard=guard and (kcal - train) / lean < EA_FLOOR + 1.5,  # and not already above it for other reasons
    )


def carbs_per_hour(p, total_h, sport):
    if sport == "Swim":
        return 0
    c = 0 if total_h < 1 else 30 if total_h < 1.5 else 60 if total_h < 2.5 else min(90, p["gut_carbs"])
    return min(c, 60) if sport == "Run" and total_h < 2.5 else min(c, p["gut_carbs"])


def fuel_session(p, sport, dur_s, IF=0.72, hot=False):
    kg, h, gel = p["weight_kg"], dur_s / 3600, p.get("gel_carbs") or 25
    if h <= 0 or sport in ("Rest", "Race", "Strength", "Mobility"):
        return []
    L = []
    if h >= 1.25:
        L.append(f"Before: {1 * kg:.0f}-{2 * kg:.0f} g carbs 2-3 h out, low fibre/fat.")
    else:
        L.append("Before: normal meal 2-3 h out, or a 20-30 g carb snack if training fasted-ish.")
    carbs = carbs_per_hour(p, h, sport) if sport != "Swim" else (30 if h >= 1.5 else 0)
    fluid = min(p["sweat_rate"] * 0.75 * (1.25 if hot else 1), 1.2)
    if h >= 1 and sport != "Swim":
        L.append(
            f"During: ~{carbs:.0f} g carbs/h (~{carbs / gel:.1f} gels/h), {fd('vol', fluid)}/h fluid, "
            f"~{fluid * p['sweat_na']:.0f} mg sodium/h."
        )
    elif h >= 0.75:
        L.append("During: water to thirst" + (f"; {carbs:.0f} g carbs/h" if carbs else "") + ".")
    if h >= 1 or IF >= 0.85:
        L.append(f"After: {0.3 * kg:.0f} g protein + {1.0 * kg:.0f} g carbs within ~1 h; drink ~1.5x fluid lost.")
    return L


CAFFEINE_MG_PER_KG = {"low": 6.0, "normal": 4.5, "high": 3.0}  # sensitivity -> where in the 3-6 mg/kg band to sit
CAFFEINE_CAP_MG = 400.0  # FDA/EFSA generally-safe daily ceiling for a healthy adult - a dose never exceeds this


def caffeine_cap(p):
    """Most caffeine in a day: the adult 400 mg, or Health Canada's suggested 2.5 mg/kg for anyone under 18."""
    return CAFFEINE_CAP_MG if (p.get("age") or 30) >= 18 else min(CAFFEINE_CAP_MG, 2.5 * p["weight_kg"])


def caffeine_dose(p, dur_s):
    """Pre-session caffeine, scaled to body weight and split across long events. Not medical advice."""
    kg = p["weight_kg"]
    sens = p.get("caffeine_sensitivity") or "normal"
    mgkg = CAFFEINE_MG_PER_KG.get(sens, 4.5)
    raw = kg * mgkg
    cap = caffeine_cap(p)
    total = min(raw, cap)
    h = (dur_s or 0) / 3600
    if h >= 3:  # split so the second half still has it on board, rather than one big jittery hit
        pre = round(total * 0.6 / 5) * 5
        splits = [
            dict(when="45-60 min before", mg=round(pre)),
            dict(when=f"~{hms(dur_s / 2)} in (halfway)", mg=round(total - pre)),
        ]
    else:
        splits = [dict(when="45-60 min before", mg=round(total))]
    return dict(
        mg=round(total),
        mg_per_kg=round(total / kg, 1),
        sensitivity=sens,
        splits=splits,
        capped=raw > cap + 1e-6,
        basis=(
            f"{mgkg:.1f} mg/kg (within the usual 3-6 mg/kg sports-nutrition range for your {sens} sensitivity), "
            f"capped at {cap:.0f} mg - "
            + ("Health Canada's suggested daily ceiling for under-18s (2.5 mg/kg)." if cap < CAFFEINE_CAP_MG else
               "above that the side-effect risk (jitters, GI upset, racing heart) rises faster than any further "
               "performance benefit.")
        ),
    )


def caffeine_deload(p, days_out=None):
    """Optional taper of habitual caffeine before a race, so the race-day dose still has a real effect."""
    habitual = p.get("caffeine_mg") or 0
    if habitual < 100:
        return dict(
            needed=False, days=0, note="Habitual intake is low enough that race day will already feel like a boost."
        )
    days = 3 if habitual < 300 else 5
    if days_out is not None and days_out < days:
        return dict(
            needed=True,
            days=days_out,
            note=f"Only {days_out} day(s) out - taper what you can; a full taper is {days} days "
            "for your habitual intake.",
        )
    return dict(
        needed=True,
        days=days,
        note=(
            f"Starting {days} days before the race, cut your usual caffeine roughly in half each day toward zero. "
            "Taper rather than quit cold - that avoids withdrawal headaches and fatigue clouding race week."
        ),
    )


def race_fueling(p, race, pred):
    kg, gel = p["weight_kg"], p.get("gel_carbs") or 25
    total_h = (pred["total"] or 3600) / 3600
    fluid = min(p["sweat_rate"] * 0.75 * (1.25 if race.get("temp_c", 18) >= 24 else 1), 1.2)
    na = fluid * p["sweat_na"]
    tl, grams = [], 0.0
    if total_h >= 2.5:
        tl.append(
            (
                "2 days out",
                "Carb load",
                f"{8 * kg:.0f}–{10 * kg:.0f} g carbs/day (8–10 g/kg). Rice, bagels, pasta, juice. Cut fibre and fat.",
            )
        )
    elif total_h >= 1.25:
        tl.append(
            ("Day before", "Carb up", f"{7 * kg:.0f}–{8 * kg:.0f} g carbs (7–8 g/kg). Familiar, low-fibre foods.")
        )
    tl.append(
        (
            "−3 h",
            "Breakfast",
            f"{(2 if total_h >= 1.25 else 1) * kg:.0f}–{(3 if total_h >= 1.25 else 2) * kg:.0f} g carbs + ~{fd('vol', 0.5)} fluid. Bagel + honey + banana + sports drink.",
        )
    )
    caf, byu = caffeine_dose(p, pred["total"] or 3600), pred.get("byu")
    if p.get("caffeine_mg"):
        try:
            days_out = (dt.date.fromisoformat(race["date"]) - dt.date.today()).days
        except (KeyError, ValueError, TypeError):
            days_out = None
        deload = caffeine_deload(p, days_out)
        if deload["needed"] and (days_out is None or 0 < days_out <= deload["days"] + 1):
            tl.append((f"{deload['days']} days out", "Caffeine deload", deload["note"]))
    if byu:
        when = "once, in the small hours" if byu["caffeine_mg"] <= byu["dose"] else "every third night yard"
        tl.append(("Start", "No caffeine yet",
                   f"Save it for the night: {byu['dose']} mg {when}, marked in the yard plan." if byu["caffeine_mg"]
                   else "None planned: the race ends before the small hours."))
    else:
        tl.append(
            (
                "45-60 min before",
                "Caffeine (optional)",
                f"{caf['splits'][0]['mg']:.0f} mg, only if practised. {caf['basis']}",
            )
        )
    if total_h >= 1:
        tl.append(("−15 min", "Pre-start gel", f"One gel (~{gel:.0f} g carbs) + a few sips of water."))
        grams += gel
    for s in pred["segs"]:
        if s["kind"] != "leg" or not s["secs"]:
            continue
        h = s["secs"] / 3600
        c = carbs_per_hour(p, total_h, s["sport"])
        if s["sport"] == "Swim":
            continue
        grams += c * h
        extra = " Mix in real food (potatoes, rice balls, bars) — aim 250-350 kcal/h." if total_h > 6 else ""
        tl.append(
            (
                s["sport"],
                f"{c:.0f} g carbs/h" if c else "Water / mouth rinse",
                (
                    f"{c * h:.0f} g over {hms(s['secs'])} (~{c * h / gel:.0f} gels or drink-mix equivalent). "
                    if c
                    else ""
                )
                + f"{fd('vol', fluid)}/h fluid, ~{na:.0f} mg sodium/h."
                + extra,
            )
        )
    if len(caf["splits"]) > 1 and not byu:
        sp = caf["splits"][1]
        tl.append(
            (
                sp["when"],
                "Caffeine (optional)",
                f"{sp['mg']:.0f} mg - the rest of the dose, split rather than taken all at once.",
            )
        )
    tl.append(
        (
            "Finish",
            "Recovery",
            f"{0.3 * kg:.0f} g protein + {1.2 * kg:.0f} g carbs in the first hour, then normal meals.",
        )
    )
    peak = max([carbs_per_hour(p, total_h, s["sport"]) for s in pred["segs"] if s["kind"] == "leg"] + [0])
    tiles = [
        dict(label="Total race carbs", value=f"{grams:.0f} g", sub=f"~{grams / gel:.0f} gel-equivalents"),
        dict(label="Peak carb rate", value=f"{peak:.0f} g/h", sub=f"gut-trained to {p['gut_carbs']:.0f} g/h"),
        dict(label="Fluid", value=f"{fd('vol', fluid)}/h", sub=f"sweat rate {fd('vol', p['sweat_rate'])}/h"),
        dict(label="Sodium", value=f"{na:.0f} mg/h", sub=f"@ {p['sweat_na']:.0f} mg/L sweat"),
    ]
    return dict(
        tiles=tiles,
        timeline=[dict(when=a, what=b, detail=c) for a, b, c in tl],
        note="Only use products you've trained with. Redo the sweat test in race-like heat.",
    )


# ---------------------------------------------------------------- activity file import


def _tag(e):
    return e.tag.rsplit("}", 1)[-1]


def _child(e, name):
    for c in e:
        if _tag(c) == name:
            return c
    return None


def _haversine(a, b):
    la1, lo1, la2, lo2 = map(math.radians, (a[0], a[1], b[0], b[1]))
    h = math.sin((la2 - la1) / 2) ** 2 + math.cos(la1) * math.cos(la2) * math.sin((lo2 - lo1) / 2) ** 2
    return 6371.0 * 2 * math.asin(math.sqrt(h))


def _sport_from(s):
    s = (s or "").lower()
    for keys, sport in (
        (("run",), "Run"),
        (("bik", "cycl", "rid"), "Bike"),
        (("swim",), "Swim"),
        (("row",), "Row"),
        (("ski",), "Ski"),
        (("hik",), "Hike"),
        (("walk",), "Walk"),
        (("paddl", "kayak", "canoe"), "Paddle"),
        (("strength", "weight"), "Strength"),
        (("yoga", "pilates", "stretch", "mobility"), "Mobility"),
    ):
        if any(k in s for k in keys):
            return sport
    return "Other"


FIT_EPOCH = 631065600  # FIT timestamps count seconds from 1989-12-31 00:00:00 UTC, not the Unix epoch

# FIT base_type byte -> (struct format char, "invalid" sentinel). A field holding its type's sentinel value
# (0xFF, 0xFFFFFFFF, ...) means the device recorded nothing, not a real zero/max reading - must become None.
_FIT_BASE_TYPES = {
    0x00: ("B", 0xFF),
    0x01: ("b", 0x7F),
    0x02: ("B", 0xFF),
    0x83: ("h", 0x7FFF),
    0x84: ("H", 0xFFFF),
    0x85: ("i", 0x7FFFFFFF),
    0x86: ("I", 0xFFFFFFFF),
    0x88: ("f", None),
    0x89: ("d", None),
    0x0A: ("B", 0xFF),
    0x8B: ("H", 0xFFFF),
    0x8C: ("I", 0xFFFFFFFF),
    0x0D: ("B", 0xFF),
    0x8E: ("q", 0x7FFFFFFFFFFFFFFF),
    0x8F: ("Q", 0xFFFFFFFFFFFFFFFF),
    0x90: ("Q", 0),
}

# Garmin's nibble-wise CRC-16 (poly 0xA001, reflected). Same table and algorithm run both ways: to validate a
# real file here, and to stamp a correct trailing CRC on the fixtures the self-test builds by hand.
_FIT_CRC_TABLE = (
    0x0000, 0xCC01, 0xD801, 0x1400, 0xF001, 0x3C00, 0x2800, 0xE401,
    0xA001, 0x6C00, 0x7800, 0xB401, 0x5000, 0x9C01, 0x8801, 0x4400,
)


def _fit_crc(data):
    crc = 0
    for byte in data:
        for nibble in (byte & 0xF, (byte >> 4) & 0xF):
            tmp = _FIT_CRC_TABLE[crc & 0xF]
            crc = (crc >> 4) & 0x0FFF
            crc ^= tmp ^ _FIT_CRC_TABLE[nibble]
    return crc & 0xFFFF


# FIT's numeric sport enum -> a word _sport_from() already knows how to bucket; unlisted sports fall through
# to "Other", which is fine - we only need enough of the enum to cover what Garmin/Wahoo actually write.
_FIT_SPORTS = {
    1: "running", 2: "cycling", 5: "swimming", 11: "walking", 12: "skiing", 13: "skiing",
    15: "rowing", 17: "hiking", 19: "paddling", 29: "paddling", 21: "cycling",
}


def _fit_messages(data):
    """Yield (global_mesg_num, {field_num: value}) for every data message in a FIT file.

    FIT is self-describing: a 'definition' message declares a local message type's byte layout (field
    numbers, sizes, base types, endianness) and every later 'data' message using that local number must be
    decoded against the most recent matching definition - there's no way to read the data without this."""
    if len(data) < 12 or data[8:12] != b".FIT":
        raise ValueError("not a FIT file")
    hdr_size = data[0]
    if hdr_size not in (12, 14):
        raise ValueError("not a FIT file")
    data_size = struct.unpack_from("<I", data, 4)[0]
    end = hdr_size + data_size
    if end + 2 > len(data):
        raise ValueError("truncated FIT file")
    crc = struct.unpack_from("<H", data, end)[0]
    if crc and _fit_crc(data[:end]) != crc:  # some devices write 0 meaning "not computed" - not an error
        raise ValueError("FIT file failed its checksum (corrupt or truncated)")
    local_defs = {}
    last_ts = None
    pos = hdr_size
    while pos < end:
        header = data[pos]
        pos += 1
        if header & 0x80:  # compressed-timestamp header: always a data message, local type in 2 bits
            local_num = (header >> 5) & 0x3
            if last_ts is None:
                raise ValueError("FIT file uses a compressed timestamp before any real one")
            offset = header & 0x1F
            new_ts = (last_ts & ~0x1F) + offset
            last_ts = new_ts if new_ts >= last_ts else new_ts + 0x20  # the 5-bit counter wrapped around
            is_def, local_ts = False, last_ts
        else:
            local_num = header & 0xF
            is_def = bool(header & 0x40)
            local_ts = None
        if is_def:
            if pos + 5 > end:
                raise ValueError("truncated FIT file")
            arch = data[pos + 1]
            endian = ">" if arch == 1 else "<"
            global_num = struct.unpack_from(endian + "H", data, pos + 2)[0]
            n_fields = data[pos + 4]
            pos += 5
            fields = []
            for _ in range(n_fields):
                if pos + 3 > end:
                    raise ValueError("truncated FIT file")
                fields.append(tuple(data[pos : pos + 3]))
                pos += 3
            dev_size = 0
            if header & 0x20:  # developer fields: layout is per-file metadata we don't load, so just skip the bytes
                if pos + 1 > end:
                    raise ValueError("truncated FIT file")
                n_dev = data[pos]
                pos += 1
                for _ in range(n_dev):
                    if pos + 3 > end:
                        raise ValueError("truncated FIT file")
                    dev_size += data[pos + 1]
                    pos += 3
            local_defs[local_num] = dict(endian=endian, global_num=global_num, fields=fields, dev_size=dev_size)
            continue
        defn = local_defs.get(local_num)
        if defn is None:
            raise ValueError("FIT data message had no matching definition")
        msg = {}
        for field_num, size, base in defn["fields"]:
            if pos + size > end:
                raise ValueError("truncated FIT file")
            raw = bytes(data[pos : pos + size])
            pos += size
            if base == 0x07:  # string: absent is an empty/missing value, not a numeric sentinel
                msg[field_num] = raw.split(b"\x00", 1)[0].decode("ascii", "replace") or None
                continue
            fmt, invalid = _FIT_BASE_TYPES.get(base, ("B", 0xFF))
            elem = struct.calcsize(fmt)
            count = len(raw) // elem if elem else 0
            if count < 1:
                continue
            val = struct.unpack(defn["endian"] + fmt * count, raw[: count * elem])[0]  # scalar fields only
            msg[field_num] = None if (invalid is not None and val == invalid) else val
        pos += defn["dev_size"]
        if msg.get(253) is not None:
            last_ts = msg[253]
        elif local_ts is not None:
            msg[253] = local_ts
        yield defn["global_num"], msg


def _fit_time(fit_ts):
    return dt.datetime.fromtimestamp(fit_ts + FIT_EPOCH, tz=dt.timezone.utc).isoformat()


def _sum_fit_laps(laps):
    """No session message (rare) - fall back to the lap totals, summed; sport/start come from the first lap."""
    out = dict(laps[0])
    for num in (7, 8, 9):  # total_elapsed_time, total_timer_time, total_distance
        out[num] = sum(l.get(num) or 0 for l in laps)
    return out


def _parse_fit(path):
    """A Garmin/Wahoo .fit activity file -> (sport, start, dur_s, dist_km, hrs, watts, track, normalised power), what
    the TCX/GPX branches of parse_activity build. Record-message lat/lon (semicircles -> degrees, same as a
    GPX trackpoint) are decoded only as a fallback for files missing session/lap totals."""
    with open(path, "rb") as fh:
        data = fh.read()
    file_type, session, laps, pts = None, {}, [], []
    hrs, watts, samples = [], [], []
    for global_num, msg in _fit_messages(data):
        if global_num == 0:  # file_id
            file_type = msg.get(0)
        elif global_num == 18:  # session
            session = msg
        elif global_num == 19:  # lap
            laps.append(msg)
        elif global_num == 20:  # record
            if msg.get(3) is not None:
                hrs.append(msg[3])
            if msg.get(7) is not None:
                watts.append(msg[7])
            lat, lon, ts = msg.get(0), msg.get(1), msg.get(253)
            if lat is not None and lon is not None and ts is not None:
                pts.append((lat * 180 / 2**31, lon * 180 / 2**31, ts))
            # record.distance is hundredths of a metre; altitude is fifths of a metre, offset 500 below zero
            if ts is not None and (msg.get(5) is not None or msg.get(3) is not None or msg.get(7) is not None):
                samples.append(
                    dict(
                        t=ts,
                        dist_m=msg[5] / 100 if msg.get(5) is not None else None,
                        **({"ele_m": msg[2] / 5 - 500} if msg.get(2) is not None else {}),
                        **(
                            {"lat": round(msg[0] * 180 / 2**31, 5), "lon": round(msg[1] * 180 / 2**31, 5)}
                            if msg.get(0) is not None and msg.get(1) is not None
                            else {}
                        ),
                        **({"hr": msg[3]} if msg.get(3) is not None else {}),
                        **({"w": msg[7]} if msg.get(7) is not None else {}),
                    )
                )
    if file_type is not None and file_type != 4:
        raise ValueError(f"not an activity FIT file (file_id.type={file_type})")
    totals = session or (_sum_fit_laps(laps) if laps else {})
    if not totals and len(pts) < 2:
        raise ValueError("FIT file has no session, lap or track data")
    dur = totals.get(8) or totals.get(7)  # total_timer_time, else total_elapsed_time; both scale 1000
    dist_m = totals.get(9)  # total_distance, scale 100 (hundredths of a metre)
    start_s = totals.get(2)  # start_time
    if dur is not None:
        dur = dur / 1000
    elif len(pts) >= 2:
        dur = pts[-1][2] - pts[0][2]
    else:
        raise ValueError("FIT file has no duration")
    if dist_m is not None:
        dist = dist_m / 100000
    elif len(pts) >= 2:
        dist = sum(_haversine(pts[i][:2], pts[i + 1][:2]) for i in range(len(pts) - 1))
    else:
        dist = 0.0
    if start_s is not None:
        start = _fit_time(start_s)
    elif pts:
        start = _fit_time(pts[0][2])
    else:
        start = None
    sport = _sport_from(_FIT_SPORTS.get(totals.get(5), ""))
    if not hrs and session.get(16) is not None:  # no per-sample records: fall back to the session average
        hrs = [session[16]]
    if not watts and session.get(20) is not None:
        watts = [session[20]]
    t0 = samples[0]["t"] if samples else 0
    track = downsample_track([dict(p, t_s=p.pop("t") - t0) for p in samples])
    np_w = session.get(34) if session.get(34) not in (None, 0, 0xFFFF) else None  # normalized_power, whole watts
    return sport, start, dur, dist, hrs, watts, track, np_w


_FIT_OUT = dict(Run=1, Bike=2, Swim=5, Walk=11, Ski=12, Row=15, Hike=17, Paddle=19, Strength=10)
_FIT_INDOOR = dict(Run=1, Bike=6, Swim=17)  # treadmill, indoor_cycling, lap_swimming


def write_fit(w, track, power=True):
    """A workout row + its track -> the bytes of a FIT activity file (file_id, records, lap, session, activity).
    `power` False leaves watts out: an estimate written into a FIT reads as a power meter's to Strava."""
    import struct

    try:
        start = dt.datetime.fromisoformat(w["start"]) if w["start"] else None
    except ValueError:
        start = None
    start = start or dt.datetime.fromisoformat(w["date"] + "T12:00")
    t0 = int(start.timestamp()) - FIT_EPOCH
    dur, dist = w["dur_s"] or 0, (w["dist_km"] or 0) * 1000
    out, defs = bytearray(), {}  # (global, layout) -> local message type

    def msg(glob, fields):  # fields: [(num, fmt, value)]; a definition goes out the first time a layout is seen
        key = (glob, tuple((n, f) for n, f, _ in fields))
        if key not in defs:
            local = len(defs) % 16
            defs.pop(next((k for k, v in defs.items() if v == local), None), None)
            defs[key] = local
            out.extend(struct.pack("<BBBHB", 0x40 | local, 0, 0, glob, len(fields)))
            for n, f in key[1]:
                out.extend(struct.pack("<BBB", n, struct.calcsize("<" + f), FIT_BASE[f]))
        out.append(defs[key])
        out.extend(struct.pack("<" + "".join(f for _, f, _ in fields), *(v for _, _, v in fields)))

    sport = _FIT_OUT.get(w["sport"], 0)
    sub = _FIT_INDOOR.get(w["sport"], 0) if w["indoor"] else 0
    end = t0 + int(w["elapsed_s"] or dur)
    msg(0, [(0, "B", 4), (1, "H", 255), (2, "H", 0), (4, "I", t0)])
    for p in track or []:
        fs = [(253, "I", t0 + int(round(p["t_s"]))), (5, "I", int(p["dist_m"] * 100))]
        if p.get("lat") is not None:
            fs += [(0, "i", int(p["lat"] / 180 * 2**31)), (1, "i", int(p["lon"] / 180 * 2**31))]
        if p.get("ele_m") is not None:
            fs.append((2, "H", max(0, min(0xFFFE, int((p["ele_m"] + 500) * 5)))))
        if p.get("hr") is not None:
            fs.append((3, "B", min(254, int(p["hr"]))))
        if power and p.get("w") is not None:
            fs.append((7, "H", min(0xFFFE, int(p["w"]))))
        msg(20, fs)
    totals = [(2, "I", t0), (7, "I", int((w["elapsed_s"] or dur) * 1000)), (8, "I", int(dur * 1000)),
              (9, "I", int(dist * 100)), (11, "H", int(w["kcal"] or 0))]
    msg(19, [(253, "I", end), (0, "B", 9), (1, "B", 1), *totals, (25, "B", sport)])
    extra = [(16, "B", int(w["avg_hr"]))] if w["avg_hr"] else []
    extra += [(20, "H", int(w["avg_w"]))] if power and w["avg_w"] else []
    msg(18, [(253, "I", end), (0, "B", 8), (1, "B", 1), *totals, (5, "B", sport), (6, "B", sub),
                 (25, "H", 0), (26, "H", 1), *extra])
    msg(34, [(253, "I", end), (0, "I", int(dur * 1000)), (1, "H", 1), (2, "B", 0), (3, "B", 26), (4, "B", 1)])
    head = struct.pack("<BBHI4s", 14, 0x20, 2132, len(out), b".FIT")
    head += struct.pack("<H", _fit_crc(head))
    body = head + bytes(out)
    return body + struct.pack("<H", _fit_crc(body))


FIT_BASE = dict(B=0x02, H=0x84, I=0x86, i=0x85)  # uint8, uint16, uint32, sint32 (enums share uint8's layout)


def parse_activity(path):
    """FIT, TCX or GPX -> dict(date, sport, dur_s, dist_km, avg_hr, avg_w, track)."""
    hrs, watts, track = [], [], None
    if path.lower().endswith(".fit"):
        sport, start, dur, dist, hrs, watts, track, np_w = _parse_fit(path)
        local = _local(dt.datetime.fromisoformat(start.strip())) if start else None
        return dict(
            date=(local.date() if local else dt.date.today()).isoformat(),
            start=_stamp(local),
            sport=sport,
            dur_s=dur,
            dist_km=dist,
            avg_hr=sum(hrs) / len(hrs) if hrs else None,
            avg_w=sum(watts) / len(watts) if watts else None,
            np_w=np_w,
            track=track or None,
            notes="Imported: " + os.path.basename(path),
        )
    root = ET.parse(path).getroot()
    if path.lower().endswith(".tcx"):
        act = next(e for e in root.iter() if _tag(e) == "Activity")
        dur = dist = 0.0
        start = None
        for e in act.iter():
            t = _tag(e)
            if t == "Lap":
                start = start or e.get("StartTime")
                c = _child(e, "TotalTimeSeconds")
                dur += float(c.text) if c is not None else 0
                c = _child(e, "DistanceMeters")
                dist += float(c.text) / 1000 if c is not None else 0
            elif t == "HeartRateBpm":
                c = _child(e, "Value")
                if c is not None:
                    hrs.append(float(c.text))
            elif t == "Watts" and e.text:
                watts.append(float(e.text))
        sport = _sport_from(act.get("Sport"))
    else:
        pts, sport = [], "Other"
        for e in root.iter():
            t = _tag(e)
            if t == "type" and e.text:
                sport = _sport_from(e.text)
            elif t == "trkpt":
                tm, extra = None, {}
                for c in e.iter():
                    ct = _tag(c)
                    if ct == "time":
                        tm = dt.datetime.fromisoformat(c.text.strip().replace("Z", "+00:00"))
                    elif ct == "ele" and c.text:
                        extra["ele_m"] = float(c.text)
                    elif ct == "hr" and c.text:
                        hrs.append(float(c.text))
                        extra["hr"] = float(c.text)
                    elif ct == "power" and c.text:
                        watts.append(float(c.text))
                        extra["w"] = float(c.text)
                pts.append((float(e.get("lat")), float(e.get("lon")), tm, extra))
        if len(pts) < 2:
            raise ValueError("no track points")
        dist = sum(_haversine(pts[i], pts[i + 1]) for i in range(len(pts) - 1))
        dur = (pts[-1][2] - pts[0][2]).total_seconds() if pts[0][2] and pts[-1][2] else 0
        start = pts[0][2].isoformat() if pts[0][2] else None
        if sport == "Other" and dur:
            kmh = dist / (dur / 3600)
            sport = "Bike" if kmh > 16 else "Run" if kmh > 5 else "Other"
        if pts[0][2]:
            run, raw = 0.0, []
            for i, (la, lo, tm, extra) in enumerate(pts):
                run += _haversine(pts[i - 1], pts[i]) * 1000 if i else 0
                if tm:
                    raw.append(dict(t_s=(tm - pts[0][2]).total_seconds(), dist_m=run, lat=round(la, 5), lon=round(lo, 5), **extra))
            track = downsample_track(raw)
    local = _local(dt.datetime.fromisoformat(start.strip())) if start else None
    return dict(
        date=(local.date() if local else dt.date.today()).isoformat(),
        start=_stamp(local),
        sport=sport,
        dur_s=dur,
        dist_km=dist,
        avg_hr=sum(hrs) / len(hrs) if hrs else None,
        avg_w=sum(watts) / len(watts) if watts else None,
        track=track or None,
        notes="Imported: " + os.path.basename(path),
    )


def _local(t):
    """Aware timestamps (device files, Strava's UTC export) -> this computer's local time; naive ones are already local."""
    return t.astimezone().replace(tzinfo=None) if t.tzinfo else t


def _stamp(t):
    return t.strftime("%Y-%m-%dT%H:%M") if t else None


def parse_strava_csv(path):
    """activities.csv from a Strava account export -> ([activity dicts], bad row count).
    Strava repeats some headers: the first 'Distance' is in display units (metres for swims), a later one
    in metres. Times are UTC."""
    with open(path, newline="", encoding="utf-8-sig") as fh:
        rows = list(csv.reader(fh))
    if not rows:
        raise ValueError("empty file")
    cols = {}
    for i, h in enumerate(rows[0]):
        cols.setdefault(h.strip(), []).append(i)
    if "Activity Date" not in cols or "Activity Type" not in cols:
        raise ValueError(
            "not a Strava activities.csv (get it from Strava: Settings > My Account > Download your archive)"
        )

    def get(r, name, last=False):
        idx = cols.get(name)
        if not idx:
            return ""
        i = idx[-1] if last else idx[0]
        return r[i].strip() if i < len(r) else ""

    def number(s):
        s = s.replace(",", "")
        return float(s) if s else 0.0

    out, bad = [], 0
    for r in rows[1:]:
        if not any(x.strip() for x in r):
            continue
        try:
            raw = get(r, "Activity Date").replace(" ", " ")  # newer exports use a narrow space before AM/PM
            when = _strptime_any(raw, STRAVA_DATE_FORMATS)
            if when is None:
                raise ValueError(raw)
            start = _local(when.replace(tzinfo=dt.timezone.utc))
            kind = get(r, "Activity Type")
            sport = STRAVA_TYPES.get(kind.replace(" ", "").lower()) or _sport_from(kind)
            dur = number(get(r, "Moving Time")) or number(get(r, "Elapsed Time"))
            if len(cols.get("Distance", [])) > 1 and get(r, "Distance", last=True):
                km = number(get(r, "Distance", last=True)) / 1000
            else:
                km = number(get(r, "Distance"))
                km = km / 1000 if sport == "Swim" and km > 20 else km  # swims are listed in metres
            watts = number(get(r, "Weighted Average Power")) or number(get(r, "Average Watts"))
            note = " · ".join(x for x in (get(r, "Activity Name"), get(r, "Activity Description")) if x)
            if dur <= 0:
                raise ValueError("no duration")
            out.append(
                dict(
                    date=start.date().isoformat(),
                    start=_stamp(start),
                    sport=sport,
                    dur_s=dur,
                    elapsed_s=number(get(r, "Elapsed Time")) or None,
                    dist_km=km,
                    avg_hr=number(get(r, "Average Heart Rate")) or None,
                    avg_w=watts or None,
                    notes=note or "Imported from Strava",
                    indoor="virtual" in kind.lower(),
                    file=get(r, "Filename"),
                )
            )
        except (ValueError, IndexError):
            bad += 1
    return out, bad


def _strptime_any(s, formats):
    for f in formats:
        try:
            return dt.datetime.strptime(s, f)
        except ValueError:
            pass
    return None


TABLE_COLS = dict(  # what each app calls a column; the first name found wins, whatever order they come in
    date=("activity date", "workoutday", "start time", "start date", "date"),
    sport=("activity type", "workouttype", "sport", "type"),
    title=("title", "activity name", "name"),
    dur=("moving time", "timetotalinhours", "time", "duration", "elapsed time"),
    dist=("distanceinmeters", "distance", "distance (km)", "distance (mi)", "distance (m)"),
    hr=("heartrateaverage", "avg hr", "average heart rate", "avg heart rate"),
    w=("poweraverage", "avg power", "average power", "average watts"),
    np=("normalized power® (np®)", "normalized power", "np"),
    rpe=("rpe",),
    notes=("athletecomments", "description", "notes"),
)


def parse_table(path):
    """A list of workouts with named columns -> ([activity dicts], bad rows, planned rows). Garmin Connect's
    Activities.csv and TrainingPeaks' workouts.csv both land here. Their columns come and go: they are found by name."""
    with open(path, newline="", encoding="utf-8-sig", errors="replace") as fh:
        rows = list(csv.reader(fh))
    head = [h.strip().lower() for h in rows[0]] if rows else []
    at = {k: next((head.index(n) for n in names if n in head), None) for k, names in TABLE_COLS.items()}
    if None in (at["date"], at["sport"], at["dur"]):
        raise ValueError("no workouts found. It needs columns for the date, the sport and the time")
    out, bad, planned = [], 0, 0
    unit_ = head[at["dist"]] if at["dist"] is not None else ""
    timed_by = [head.index(n) for n in TABLE_COLS["dur"] if n in head]  # a gym session has a time but no moving time
    for r in rows[1:]:
        cell = lambda k: r[at[k]].strip() if at[k] is not None and at[k] < len(r) else ""

        def number(k):
            s = re.sub(r"[^\d.,-]", "", cell(k)).replace(",", "")
            return float(s) if re.search(r"\d", s) else 0.0

        if not any(x.strip() for x in r):
            continue
        try:
            when = _strptime_any(cell("date").replace("T", " ")[:19], (
                "%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d", "%m/%d/%Y", "%m/%d/%Y %H:%M", "%d.%m.%Y"))
            if when is None:
                raise ValueError("date")
            i = next((i for i in timed_by if i < len(r) and re.search(r"\d", r[i])), None)
            t = r[i].strip() if i is not None else ""
            sec = parse_clock(t.split(".")[0]) if ":" in t else float(t.replace(",", "") or 0) * (
                3600 if i is not None and "hour" in head[i] else 60)
            if sec <= 0:
                planned += 1  # TrainingPeaks lists sessions that were planned and never done
                continue
            sport = _sport_from(cell("sport"))
            d = number("dist")
            if "meters" in unit_ or unit_.endswith("(m)"):
                km = d / 1000
            elif unit_.endswith("(km)") or unit_.endswith("(mi)"):
                km = d * (KM_MI if unit_.endswith("(mi)") else 1)
            else:  # Garmin writes the account's own units and doesn't say which: take them to be the app's
                km = leg_dist_from(sport, d)
            text = " · ".join(x for x in (cell("title"), cell("notes")) if x)
            timed = when.hour or when.minute
            out.append(dict(
                date=when.date().isoformat(), start=_stamp(when) if timed else None, sport=sport, dur_s=sec, dist_km=km,
                avg_hr=number("hr") or None, avg_w=number("w") or None, np_w=number("np") or None,
                rpe=number("rpe") if 1 <= number("rpe") <= 10 else None, notes=text or "Imported",
                indoor=bool(re.search(r"treadmill|indoor|virtual", cell("sport").lower())),
            ))
        except (ValueError, IndexError):
            bad += 1
    runs = sorted(a["dist_km"] / a["dur_s"] * 3600 for a in out if a["sport"] == "Run" and a["dist_km"])
    if imp() and not re.search(r"meters|\(", unit_) and runs and runs[len(runs) // 2] > 18:
        for a in out:  # nobody's ordinary run is that fast: the file was in km and metres, not miles and yards
            a["dist_km"] /= KM_MI if a["sport"] != "Swim" else YD
    return out, bad, planned


def parse_archive(path, depth=0):
    """Every workout file in a zip, and in the zips inside it (a Garmin account export is zips of .fit files).
    -> ([activity dicts], how many files inside were something else)."""
    import gzip
    import tempfile
    import zipfile

    out, other, folder = [], 0, tempfile.mkdtemp()
    with zipfile.ZipFile(path) as z:
        for i, info in enumerate(z.infolist()):
            name = os.path.basename(info.filename)
            low = name.lower()
            gz = low.endswith(".gz")
            kind = os.path.splitext(low[:-3] if gz else low)[1]
            if info.is_dir() or kind not in (".fit", ".tcx", ".gpx", ".csv", ".zip") or info.file_size > 300 << 20:
                continue
            local = os.path.join(folder, f"{i}{kind}")
            try:
                data = z.read(info)
                with open(local, "wb") as fh:
                    fh.write(gzip.decompress(data) if gz else data)
                if kind == ".zip":
                    if depth < 3:
                        got, n = parse_archive(local, depth + 1)
                        out, other = out + got, other + n
                elif kind == ".csv":
                    out += parse_table(local)[0]
                else:
                    a = parse_activity(local)
                    if not a["dur_s"]:
                        raise ValueError("not a workout")
                    out.append(dict(a, notes="Imported: " + name))
            except Exception:  # a watch's own export is full of settings and step counts: not workouts, not errors
                other += 1
            finally:
                if os.path.exists(local):
                    os.remove(local)
    return out, other


def parse_strava_zip(path):
    """The whole Strava archive (Settings > My Account > Download your archive): activities.csv for names, notes
    and moving/elapsed time, plus each activity's own FIT/GPX/TCX file for the second-by-second track and HR."""
    import gzip
    import tempfile
    import zipfile

    with zipfile.ZipFile(path) as z:
        csv_name = next(n for n in z.namelist() if n.endswith("activities.csv"))
        base = csv_name[: -len("activities.csv")]
        folder = tempfile.mkdtemp()
        with open(os.path.join(folder, "activities.csv"), "wb") as fh:
            fh.write(z.read(csv_name))
        acts, bad = parse_strava_csv(os.path.join(folder, "activities.csv"))
        names, problems = set(z.namelist()), []
        for a in acts:
            f = a.pop("file", "")
            if not f or base + f not in names:
                continue
            try:
                data = z.read(base + f)
                if f.endswith(".gz"):
                    data, f = gzip.decompress(data), f[:-3]
                local = os.path.join(folder, os.path.basename(f))
                with open(local, "wb") as fh:
                    fh.write(data)
                got = parse_activity(local)
                os.remove(local)
            except Exception as e:  # a damaged file still leaves the CSV summary
                problems.append(f"{os.path.basename(f)}: {e}")
                continue
            a["track"] = got.get("track")
            for k in ("avg_hr", "avg_w"):
                a[k] = a[k] or got.get(k)
        return acts, bad, problems


HK_DAILY = {"RestingHeartRate": "restingHeartRate", "HeartRateVariabilitySDNN": "heartRateVariability",
            "BodyMass": "weight", "VO2Max": "vo2Max"}
HK_STREAM = {"HeartRate": "hr", "RunningPower": "w", "CyclingPower": "w"}
HK_SLEEP = {"AsleepCore": "light", "AsleepDeep": "deep", "AsleepREM": "rem", "AsleepUnspecified": "asleep", "Asleep": "asleep"}
HK_DIST = {"km": 1000, "m": 1, "mi": 1609.344, "yd": 0.9144, "ft": 0.3048}


def _hk_time(s):
    """'2026-11-26 14:31:54 -0600' (Apple's export format) -> aware datetime."""
    return dt.datetime.strptime(s, "%Y-%m-%d %H:%M:%S %z")


def _hk_iter(open_xml, keep):
    """Stream an export.xml, yielding each top-level element whose tag is in `keep`. The file can run to gigabytes,
    so every element is dropped from the tree as soon as it has been handed over."""
    depth, root = 0, None
    for ev, el in ET.iterparse(open_xml(), events=("start", "end")):
        if ev == "start":
            depth += 1
            root = root if root is not None else el
            continue
        depth -= 1
        if depth == 1:
            if el.tag in keep:
                yield el
            root.clear()


def parse_health_export(open_xml, read_route=None):
    """Apple Health's Export All Health Data (export.xml, read twice: workouts and daily values first, then only the
    heart-rate/power samples that fall inside a workout) -> (activities, iPhone-style daily samples).

    open_xml() returns a fresh binary stream each time; read_route(path) returns a route's GPX text, or None.
    An activity carries `stream` [(epoch_s, key, value)] and `t0` so a duplicate workout already in the log can
    take the heart rate it is missing."""
    wos, samples = [], []
    for el in _hk_iter(open_xml, ("Workout", "Record")):
        a = el.attrib
        if el.tag == "Record":
            kind = a.get("type", "").replace("HKQuantityTypeIdentifier", "").replace("HKCategoryTypeIdentifier", "")
            if kind in HK_DAILY:
                val = float(a["value"]) * (0.45359237 if a.get("unit") == "lb" else 1)
                samples.append(dict(dataType=HK_DAILY[kind], value=val, endDate=_hk_time(a["endDate"]).isoformat(),
                                    sourceName=a.get("sourceName", "")))
            elif kind == "SleepAnalysis":
                state = HK_SLEEP.get(a.get("value", "").replace("HKCategoryValueSleepAnalysis", ""))
                if state:
                    s, e = _hk_time(a["startDate"]), _hk_time(a["endDate"])
                    samples.append(dict(dataType="sleep", sleepState=state, value=(e - s).total_seconds() / 60,
                                        endDate=e.isoformat(), sourceName=a.get("sourceName", "")))
            continue
        kind = a.get("workoutActivityType", "").replace("HKWorkoutActivityType", "")
        sport = HEALTH_SPORTS.get(kind[:1].lower() + kind[1:], "Other")
        if not sport:
            continue
        s, e = _hk_time(a["startDate"]), _hk_time(a["endDate"])
        dur = float(a.get("duration") or 0) * {"min": 60, "hr": 3600, "s": 1}.get(a.get("durationUnit", "min"), 60)
        dist = float(a["totalDistance"]) * HK_DIST.get(a.get("totalDistanceUnit"), 1000) if a.get("totalDistance") else 0
        hr, route = None, None
        for c in el:
            t = c.get("type", "")
            if c.tag == "WorkoutStatistics" and "Distance" in t and c.get("sum") and not dist:
                dist = float(c.get("sum")) * HK_DIST.get(c.get("unit"), 1000)
            elif c.tag == "WorkoutStatistics" and t.endswith("HeartRate") and c.get("average"):
                hr = float(c.get("average"))
            elif c.tag == "WorkoutRoute":
                ref = next((r.get("path") for r in c if r.tag == "FileReference"), None)
                route = route or ref
        if dur < 30 and not dist:
            continue
        start = _local(s)
        wos.append(dict(date=start.date().isoformat(), start=_stamp(start), sport=sport, dur_s=dur or (e - s).total_seconds(),
                        elapsed_s=(e - s).total_seconds(), dist_km=dist / 1000, avg_hr=hr, avg_w=None,
                        notes=f"Apple Health · {a.get('sourceName') or 'Workout'}", t0=s.timestamp(), t1=e.timestamp(),
                        route=route, stream=[], uid=health_uid(s.timestamp(), sport)))
    wins = sorted(wos, key=lambda w: w["t0"])
    starts = [w["t0"] for w in wins]
    if wins:
        import bisect

        for el in _hk_iter(open_xml, ("Record",)):
            key = HK_STREAM.get(el.get("type", "").replace("HKQuantityTypeIdentifier", ""))
            if not key:
                continue
            t = _hk_time(el.get("startDate")).timestamp()
            i = bisect.bisect_right(starts, t) - 1
            if i >= 0 and t <= wins[i]["t1"]:
                wins[i]["stream"].append((t, key, float(el.get("value"))))
    for w in wos:
        w["stream"].sort()
        hrs = [v for _, k, v in w["stream"] if k == "hr"]
        w["avg_hr"] = w["avg_hr"] or (sum(hrs) / len(hrs) if hrs else None)
        pts = _route_points(read_route(w["route"]) if read_route and w["route"] else None, w["t0"])
        w["track"] = downsample_track(stream_onto(pts, w["stream"], w["t0"])) if pts else None
        w.pop("route")
        w.pop("t1")
    return wos, samples


def _route_points(gpx, t0):
    """A workout-route GPX -> track points {t_s, dist_m, ele_m, lat, lon} relative to epoch `t0`."""
    if not gpx:
        return None
    fixes = []
    for e in ET.fromstring(gpx).iter():
        if _tag(e) != "trkpt":
            continue
        tm = ele = None
        for c in e:
            if _tag(c) == "time":
                tm = dt.datetime.fromisoformat(c.text.strip().replace("Z", "+00:00")).timestamp()
            elif _tag(c) == "ele":
                ele = float(c.text)
        if tm is not None:
            fixes.append((tm, float(e.get("lat")), float(e.get("lon")), ele))
    return route_track(fixes, t0)


def route_track(fixes, t0):
    """GPS fixes [(epoch_s, lat, lon, ele or None)] -> track points {t_s, dist_m, ele_m, lat, lon} from epoch `t0`.
    The Health export's GPX and the phone's HealthKit route both arrive as this."""
    out, prev, dist = [], None, 0.0
    for tm, la, lo, ele in sorted(fixes, key=lambda f: f[0]):
        here = (la, lo)
        dist += _haversine(prev, here) * 1000 if prev else 0
        prev = here
        out.append(dict(t_s=tm - t0, dist_m=dist, lat=round(la, 5), lon=round(lo, 5),
                        **({"ele_m": ele} if ele is not None else {})))
    return out if len(out) >= 2 else None


def stream_onto(track, stream, t0, hold=10):
    """Give each track point the newest heart-rate/power sample at or before it (within `hold` seconds), filling only
    what the point lacks. `stream` is [(epoch_s, key, value)] sorted; track t_s counts from epoch `t0`."""
    import bisect

    for key in ("hr", "w"):
        ts = [t for t, k, _ in stream if k == key]
        vs = [v for _, k, v in stream if k == key]
        if not ts:
            continue
        for p in track:
            if p.get(key) is not None:
                continue
            i = bisect.bisect_right(ts, t0 + p["t_s"]) - 1
            if i >= 0 and t0 + p["t_s"] - ts[i] <= hold:
                p[key] = round(vs[i])
    return track


def open_health_export(path):
    """export.zip or a bare export.xml -> (open_xml, read_route) for parse_health_export."""
    import zipfile

    if not zipfile.is_zipfile(path):
        folder = os.path.dirname(path)

        def route(p):
            f = os.path.join(folder, *p.strip("/").split("/"))
            return open(f, encoding="utf-8").read() if os.path.exists(f) else None

        return (lambda: open(path, "rb")), route
    z = zipfile.ZipFile(path)
    xml = next(n for n in z.namelist() if n.endswith("export.xml") and "cda" not in n)
    base = xml[: -len("export.xml")]
    names = set(z.namelist())
    return (lambda: z.open(xml)), (lambda p: z.read(base + p.strip("/")).decode("utf-8") if base + p.strip("/") in names else None)


def noted_weather(w):
    """The temperature and humidity a Watch noted with a workout, as the columns they are kept in: °C and dew point."""
    x = w or {}
    if not isinstance(x.get("temp"), (int, float)) or not -60 < x["temp"] < 60:
        return {}
    rh = x.get("humidity")
    if not isinstance(rh, (int, float)) or not 1 <= rh <= 100:
        return dict(wx_temp=round(x["temp"], 1))
    a = math.log(rh / 100) + 17.62 * x["temp"] / (243.12 + x["temp"])  # Magnus
    return dict(wx_temp=round(x["temp"], 1), wx_dew=round(243.12 * a / (17.62 - a), 1))


def health_uid(t0, sport):
    """The same workout in Apple Health is the same one however it is read: by a phone, or from an export on a computer."""
    return hashlib.md5(f"health|{int(t0)}|{sport}".encode()).hexdigest()


def health_to_data(workouts, samples):
    """Apple Health workouts + samples -> (activities for _import_activities, {date: wellness fields}).
    Daily values land on the local date the sample ends (so last night's sleep counts for this morning).
    Sleep is summed per source and the largest source wins, so iPhone + Watch don't double-count a night."""
    iso = lambda x: _local(dt.datetime.fromisoformat(x.replace("Z", "+00:00")))
    acts = []
    for w in workouts:
        sport = HEALTH_SPORTS.get(w.get("workoutType"), "Other")
        if not sport or not w.get("duration"):
            continue
        # a few seconds with no distance is a stray start, not a run (a 100 m sprint is short but has distance)
        if float(w["duration"]) < 30 and not w.get("totalDistance"):
            continue
        start = iso(w["startDate"])
        t0 = start.timestamp()
        # the bridge adds what HealthKit records during the workout: route [[t, lat, lon, ele]], hr and power [[t, v]]
        stream = sorted([(t, "hr", v) for t, v in w.get("hr") or []] + [(t, "w", v) for t, v in w.get("power") or []])
        watts = [v for _, k, v in stream if k == "w"]
        route = route_track(w.get("route") or [], t0)
        meta = w.get("metadata") or {}
        indoor = bool(re.search("Stationary|Treadmill|Pool|Machine", w.get("workoutType") or "")) or str(
            meta.get("HKIndoorWorkout", "")
        ).lower() in ("1", "true", "yes")
        acts.append(
            dict(
                date=start.date().isoformat(),
                start=_stamp(start),
                sport=sport,
                dur_s=float(w["duration"]),
                dist_km=(w.get("totalDistance") or 0) / 1000,
                avg_hr=w.get("avgHr") or None,
                avg_w=round(sum(watts) / len(watts)) if watts else None,
                kcal=round(w["totalEnergyBurned"]) if w.get("totalEnergyBurned") else None,
                indoor=indoor,
                **({} if indoor else noted_weather(w.get("weather"))),
                track=downsample_track(stream_onto(route, stream, t0)) if route else None,
                stream=stream,
                t0=t0,
                notes=f"Apple Health · {w.get('sourceName') or 'Workout'}",
                # two devices can read the same workout from Health: it has to be the same one on both when they sync
                uid=health_uid(t0, sport),
            )
        )
    per, sleep = {}, {}
    for x in samples:
        d = iso(x["endDate"]).date().isoformat()
        kind = x.get("dataType")
        if kind == "sleep":
            if x.get("sleepState") in ("asleep", "rem", "deep", "light"):
                src = sleep.setdefault(d, {})
                src[x.get("sourceName", "")] = src.get(x.get("sourceName", ""), 0) + float(x["value"])
        elif kind in ("restingHeartRate", "heartRateVariability", "weight", "vo2Max"):
            per.setdefault(d, {}).setdefault(kind, []).append(float(x["value"]))
        elif kind in NIGHT_KINDS:
            # breathing and oxygen are only comparable asleep: keep 8 pm-10 am, filed under the morning it ends
            night = iso(x["endDate"]) + dt.timedelta(hours=4)
            if night.hour < 14:
                v = float(x["value"])
                v = v * 100 if kind == "oxygenSaturation" and v <= 1 else v  # a fraction on some sources
                per.setdefault(night.date().isoformat(), {}).setdefault(kind, []).append(v)
    daily = {}
    for d in set(per) | set(sleep):
        v = per.get(d, {})
        mean = lambda k: round(sum(v[k]) / len(v[k]), 1) if v.get(k) else None
        daily[d] = dict(
            rhr=mean("restingHeartRate"),
            hrv=mean("heartRateVariability"),
            weight_kg=v["weight"][-1] if v.get("weight") else None,
            sleep_h=round(max(sleep[d].values()) / 60, 2) if d in sleep else None,
            vo2max=mean("vo2Max"),
            **{col: mean(kind) for kind, col in NIGHT_KINDS.items()},
        )
    return acts, daily


def is_duplicate(a, b):
    """Same day + same sport + (distance within 5%, or duration within 10% when distance is missing).
    When both have start times they must also start within an hour, so a genuine AM/PM double is kept.
    ponytail: without start times two identical sessions on one day look like a duplicate; manual entries have none."""
    if a["date"] != b["date"] or SPORT_FAMILY.get(a["sport"], a["sport"]) != SPORT_FAMILY.get(b["sport"], b["sport"]):
        return False
    if a.get("start") and b.get("start"):
        gap = abs(dt.datetime.fromisoformat(a["start"]) - dt.datetime.fromisoformat(b["start"]))
        if gap > dt.timedelta(hours=1):
            return False
    da, db = a.get("dist_km") or 0, b.get("dist_km") or 0
    if da > 0 and db > 0:
        return abs(da - db) / max(da, db) <= 0.05
    ta, tb = a.get("dur_s") or 0, b.get("dur_s") or 0
    return max(ta, tb) > 0 and abs(ta - tb) / max(ta, tb) <= 0.10


def same_session(a, b):
    """Two recordings of one session, however different they came out: Apple Health holds the Watch's copy and
    Strava's, and one of them may have been cut short. Nobody runs twice at the same time, so two of one sport that share half of the
    shorter one are one. Without both times of day only the same length to the second tells: a round one is typed by hand."""
    ta, tb = a.get("dur_s") or 0, b.get("dur_s") or 0
    if a["date"] != b["date"] or a["sport"] != b["sport"] or not ta or not tb:
        return False
    src = a.get("notes") or ""
    if src == (b.get("notes") or "") and src.startswith("Apple Health") and "Watch" in src:
        return False  # one Watch records one thing at a time: a warm-up and the race after it
    if len(a.get("start") or "") > 11 and len(b.get("start") or "") > 11:
        sa, sb = dt.datetime.fromisoformat(a["start"]), dt.datetime.fromisoformat(b["start"])
        la, lb = max(ta, a.get("elapsed_s") or 0), max(tb, b.get("elapsed_s") or 0)
        shared = min(sa + dt.timedelta(seconds=la), sb + dt.timedelta(seconds=lb)) - max(sa, sb)
        shared = shared.total_seconds() - 60  # a start is kept to the minute: two short reps back to back don't overlap
        return shared > 120 and shared >= 0.5 * min(la, lb)
    return ta >= 600 and ta % 60 != 0 and abs(ta - tb) <= 2


def _pair(a, b):
    return "|".join(sorted(str(w.get("uid") or w["id"]) for w in (a, b)))


def _same_spot(a, b, metres=150):
    """Do two tracks begin at the same place? Then the shorter one was cut off at its end, not at its beginning."""
    p, q = (next((x for x in t or [] if x.get("lat") is not None), None) for t in (a, b))
    if not p or not q:
        return False
    east = math.cos(math.radians(p["lat"]))
    return math.hypot((p["lat"] - q["lat"]) * 111320, (p["lon"] - q["lon"]) * 111320 * east) < metres


def whole(a, b, legs=()):
    """Which of two recordings of one session to believe. In a race the one that fits the course (`legs`, km). Else the longer
    one, if what it has more of was covered at about the same speed: a watch nobody stopped, or a drive home, is not."""
    km = lambda w: w.get("dist_km") or 0
    for leg in legs:
        da, db = abs(km(a) / leg - 1), abs(km(b) / leg - 1)
        if abs(da - db) > 0.03:
            return a if da < db else b
    long, short = (a, b) if a["dur_s"] >= b["dur_s"] else (b, a)
    more = long["dur_s"] - short["dur_s"]
    if more > 0.02 * long["dur_s"]:
        if km(long) and km(short) and not 0.4 <= (km(long) - km(short)) / more / (km(short) / short["dur_s"]) <= 2.2:
            return short
        return long
    known = lambda w: (bool(w.get("start")), bool(w.get("avg_hr")), bool(w.get("track")), km(w))
    return a if known(a) >= known(b) else b


# ---------------------------------------------------------------- storage


def open_db(path=DB_PATH):
    if path != ":memory:":
        os.makedirs(os.path.dirname(path), exist_ok=True)
    db = sqlite3.connect(path, check_same_thread=False)  # the Api serialises access with a lock
    db.row_factory = sqlite3.Row
    db.executescript(SCHEMA)
    if "start" not in [c[1] for c in db.execute("PRAGMA table_info(workouts)")]:
        db.execute("ALTER TABLE workouts ADD COLUMN start TEXT")  # local start time, used for duplicate detection
    have = [c[1] for c in db.execute("PRAGMA table_info(wellness)")]
    for col in ("fatigue", "mood"):
        if col not in have:
            db.execute(f"ALTER TABLE wellness ADD COLUMN {col} INTEGER")
    if "hsrc" not in have:  # which of HEALTH_COLS were last written by a Health import (vs typed in)
        db.execute("ALTER TABLE wellness ADD COLUMN hsrc TEXT")
    for col in ("vo2max", *NIGHT_KINDS.values()):
        if col not in have:
            db.execute(f"ALTER TABLE wellness ADD COLUMN {col} REAL")
    for col, typ in (
        ("wx_temp", "REAL"),
        ("wx_dew", "REAL"),
        ("wx_code", "INTEGER"),
        ("indoor", "INTEGER DEFAULT 0"),
        ("splits", "TEXT"),
        ("gear_id", "INTEGER"),
        ("track", "TEXT"),  # downsampled GPS profile (dist/time/elevation), set only by live GPS sessions
        ("elapsed_s", "REAL"),  # wall-clock time for a live session, when auto-pause makes it differ from dur_s
        ("np_w", "REAL"),  # normalised power, from the file or worked out from the track
        ("bands", "TEXT"),  # [easy, moderate, hard] seconds: from the track, or the planned session it was
        ("wx_wind", "REAL"),  # mean 10 m wind during the session, km/h
        ("est_w", "REAL"),  # physics-estimated average power for a ride with no power meter (ride_power)
    ):
        if col not in [c[1] for c in db.execute("PRAGMA table_info(workouts)")]:
            db.execute(f"ALTER TABLE workouts ADD COLUMN {col} {typ}")
    # checklist: {"done": ["group:item"], "mine": [[group, item]]}; self_supported: no aid stations or marshals
    for col, typ in (("start", "TEXT"), ("checklist", "TEXT"), ("self_supported", "INTEGER")):
        if col not in [c[1] for c in db.execute("PRAGMA table_info(races)")]:
            db.execute(f"ALTER TABLE races ADD COLUMN {col} {typ}")
    if "ramp_days" not in [c[1] for c in db.execute("PRAGMA table_info(issues)")]:
        db.execute("ALTER TABLE issues ADD COLUMN ramp_days INTEGER")
    db.execute("CREATE INDEX IF NOT EXISTS workouts_date ON workouts(date)")
    add_sync_columns(db)
    old = kv_get(db, "health_vo2")
    if old:  # VO2max readings used to sit in a kv blob that neither synced nor backed up; they are check-in values
        for d, v in json.loads(old):
            db.execute("INSERT OR IGNORE INTO wellness(date) VALUES(?)", (d,))
            db.execute("UPDATE wellness SET vo2max=?, hsrc=TRIM(COALESCE(hsrc, '') || ',vo2max', ',') "
                       "WHERE date=? AND vo2max IS NULL", (v, d))
        db.execute("DELETE FROM kv WHERE k='health_vo2'")
    db.commit()
    seed_life(db)
    return db


def now_ms():
    return int(time.time() * 1000)


def kv_get(db, k, default=None):
    row = db.execute("SELECT v FROM kv WHERE k=?", (k,)).fetchone()
    return row[0] if row else default


def current_rev(db):
    return int(kv_get(db, "rev", 0))


def bump_rev(db):
    db.execute("UPDATE kv SET v=CAST(v AS INTEGER)+1 WHERE k='rev'")
    return current_rev(db)


def add_sync_columns(db):
    db.execute(
        "CREATE TABLE IF NOT EXISTS tombstones(tbl TEXT, key TEXT, updated INTEGER, rev INTEGER, PRIMARY KEY(tbl, key))"
    )
    db.execute("INSERT OR IGNORE INTO kv VALUES('rev', '0')")
    db.execute("DELETE FROM kv WHERE k='applying'")  # a crash mid-sync must not disable change tracking
    for t, key in SYNC_TABLES.items():
        have = [c[1] for c in db.execute(f"PRAGMA table_info({t})")]
        for col, typ in (("uid", "TEXT"), ("updated", "INTEGER"), ("rev", "INTEGER")):
            if col not in have and not (col == "uid" and key != "uid"):
                db.execute(f"ALTER TABLE {t} ADD COLUMN {col} {typ}")
        if key == "uid":
            db.execute(f"CREATE UNIQUE INDEX IF NOT EXISTS {t}_uid ON {t}(uid)")
        stamp = (
            f"UPDATE kv SET v=CAST(v AS INTEGER)+1 WHERE k='rev'; "
            f"UPDATE {t} SET {'uid=COALESCE(uid, lower(hex(randomblob(16)))), ' if key == 'uid' else ''}"
            f"updated={NOW_MS}, rev=(SELECT CAST(v AS INTEGER) FROM kv WHERE k='rev') WHERE rowid=NEW.rowid; "
        )
        db.execute(
            f"CREATE TRIGGER IF NOT EXISTS {t}_sync_ins AFTER INSERT ON {t} WHEN {LOCAL} BEGIN {stamp}"
            f"DELETE FROM tombstones WHERE tbl='{t}' AND key=(SELECT {key} FROM {t} WHERE rowid=NEW.rowid); END"
        )
        db.execute(f"CREATE TRIGGER IF NOT EXISTS {t}_sync_upd AFTER UPDATE ON {t} WHEN {LOCAL} BEGIN {stamp} END")
        db.execute(
            f"CREATE TRIGGER IF NOT EXISTS {t}_sync_del AFTER DELETE ON {t} WHEN {LOCAL} BEGIN "
            f"UPDATE kv SET v=CAST(v AS INTEGER)+1 WHERE k='rev'; "
            f"INSERT OR REPLACE INTO tombstones VALUES('{t}', OLD.{key}, {NOW_MS}, (SELECT CAST(v AS INTEGER) FROM kv WHERE k='rev')); END"
        )
        # rows from before sync existed: the update trigger gives them a uid, timestamp and rev
        db.execute(f"UPDATE {t} SET updated=NULL WHERE updated IS NULL{' OR uid IS NULL' if key == 'uid' else ''}")


def in_ranges(rev, ranges):
    return any(lo < rev <= hi for lo, hi in ranges)


def collect_changes(db, since, skip=()):
    """Everything this database changed after rev `since`, in a device-independent form. `skip` holds rev ranges
    (lo, hi] of what that peer itself handed over, so a change is never sent back to where it came from.
    `since` 0 means a device it has never synced with, which gets everything: rows that arrived from another device
    before relaying existed were stored with rev 0 (never stamped for sending), so a PC paired later never saw them."""
    lo_rev = int(since) if since else -1
    cut = "".join(f" AND NOT (rev > {int(lo)} AND rev <= {int(hi)})" for lo, hi in skip)
    rows = {}
    for t in SYNC_TABLES:
        rows[t] = [
            {k: v for k, v in dict(r).items() if k not in ("id", "rev")}
            for r in db.execute(f"SELECT * FROM {t} WHERE rev > ?{cut}", (lo_rev,))
        ]
    tombs = [
        dict(tbl=r["tbl"], key=r["key"], updated=r["updated"])
        for r in db.execute(f"SELECT * FROM tombstones WHERE rev > ?{cut}", (lo_rev,))
    ]
    profile = None
    prev = int(kv_get(db, "profile_rev", 0))
    # a profile nobody has edited (updated 0) is a fresh install's defaults: worth nothing to anyone else
    edited = int(kv_get(db, "profile_updated", 0))
    if edited and (prev > since or not since) and not in_ranges(prev, skip):
        data = {k: v for k, v in json.loads(kv_get(db, "profile", "{}")).items() if k not in LOCAL_KEYS}
        profile = dict(data=data, updated=edited)
    return dict(rows=rows, tombstones=tombs, profile=profile, rev=current_rev(db))


def apply_changes(db, ch, hub, prefer=None):
    """Merge another device's changes. By default the later edit wins per row. A phone is the authority when it
    syncs with a PC: prefer="incoming" is the hub taking a phone's changes, which win unless they are the same edit
    coming back around. The hub does this before it replies, so the phone never has to defend its own rows.
    A hub gives merged rows a fresh rev so other devices receive them.
    ponytail: wall-clock timestamps and whole-profile merges; switch to hybrid logical clocks / per-field profile merge
    if devices with badly wrong clocks or simultaneous settings edits become a real problem."""
    n = 0
    db.execute("INSERT OR REPLACE INTO kv VALUES('applying', '1')")
    try:
        for t, rows in (ch.get("rows") or {}).items():
            if t not in SYNC_TABLES:
                continue
            key = SYNC_TABLES[t]
            cols = {c[1] for c in db.execute(f"PRAGMA table_info({t})")} - {"id", "rev"}
            for r in rows:
                r = {k: v for k, v in r.items() if k in cols}
                if not r.get(key) or not r.get("updated"):
                    continue
                tomb = db.execute("SELECT updated FROM tombstones WHERE tbl=? AND key=?", (t, r[key])).fetchone()
                local = db.execute(f"SELECT updated FROM {t} WHERE {key}=?", (r[key],)).fetchone()
                if prefer == "incoming":
                    if local and local[0] == r["updated"]:
                        continue  # the same edit coming back around
                elif (tomb and tomb[0] >= r["updated"]) or (local and (local[0] or 0) >= r["updated"]):
                    continue
                r["rev"] = bump_rev(db) if hub else 0
                names = ",".join(f'"{c}"' for c in r)
                if local:
                    sets = ",".join(f'"{c}"=?' for c in r)
                    db.execute(f"UPDATE {t} SET {sets} WHERE {key}=?", [*r.values(), r[key]])
                else:
                    db.execute(f"INSERT INTO {t}({names}) VALUES({','.join('?' * len(r))})", list(r.values()))
                db.execute("DELETE FROM tombstones WHERE tbl=? AND key=?", (t, r[key]))
                n += 1
        for tb in ch.get("tombstones") or []:
            t = tb.get("tbl")
            if t not in SYNC_TABLES:
                continue
            key = SYNC_TABLES[t]
            local = db.execute(f"SELECT updated FROM {t} WHERE {key}=?", (tb["key"],)).fetchone()
            gone = db.execute("SELECT updated FROM tombstones WHERE tbl=? AND key=?", (t, tb["key"])).fetchone()
            if gone and gone[0] >= tb["updated"]:
                continue  # already deleted
            if prefer != "incoming" and local and (local[0] or 0) > tb["updated"]:
                continue  # edited after the delete: the edit wins
            db.execute(f"DELETE FROM {t} WHERE {key}=?", (tb["key"],))
            db.execute(
                "INSERT OR REPLACE INTO tombstones VALUES(?,?,?,?)",
                (t, tb["key"], tb["updated"], bump_rev(db) if hub else 0),
            )
            n += local is not None
        pr = ch.get("profile")
        if pr and pr.get("updated"):  # 0 is a new phone's untouched defaults, which once wiped the PC it paired with
            have = int(kv_get(db, "profile_updated", 0))
            take = pr.get("updated", 0) != have if prefer == "incoming" else pr.get("updated", 0) > have
            if take:
                mine = json.loads(kv_get(db, "profile", "{}"))
                merged = {**pr["data"], **{k: v for k, v in mine.items() if k in LOCAL_KEYS}}
                db.execute("INSERT OR REPLACE INTO kv VALUES('profile', ?)", (json.dumps(merged),))
                db.execute("INSERT OR REPLACE INTO kv VALUES('profile_updated', ?)", (str(pr["updated"]),))
                db.execute("INSERT OR REPLACE INTO kv VALUES('profile_rev', ?)", (str(bump_rev(db) if hub else 0),))
                n += 1
    finally:
        db.execute("DELETE FROM kv WHERE k='applying'")
    db.commit()
    return n


def lan_addresses():
    import socket

    ips = set()
    try:
        s_ = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s_.connect(("10.255.255.255", 1))  # no packet is sent; this just picks the outward-facing interface
        ips.add(s_.getsockname()[0])
        s_.close()
    except OSError:
        pass
    try:
        ips.update(socket.gethostbyname_ex(socket.gethostname())[2])
    except OSError:
        pass
    return sorted(ip for ip in ips if not ip.startswith(("127.", "169.254.")))


def new_pairing_code():
    import secrets

    alphabet = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"
    c = "".join(secrets.choice(alphabet) for _ in range(8))
    return f"{c[:4]}-{c[4:]}"


def backup_db(path, keep=20):
    """Copy the DB to backups/ (sqlite online backup, safe while open). Keeps the newest `keep`."""
    if not os.path.exists(path):
        return None
    folder = os.path.join(os.path.dirname(path), "backups")
    os.makedirs(folder, exist_ok=True)
    dst = os.path.join(folder, f"data-{dt.datetime.now():%Y%m%d-%H%M%S}.db")
    src, out = sqlite3.connect(path), sqlite3.connect(dst)
    src.backup(out)
    out.close()
    src.close()
    for old in sorted(glob.glob(os.path.join(folder, "data-*.db")))[:-keep]:
        os.remove(old)
    return dst


def load_profile(db):
    row = db.execute("SELECT v FROM kv WHERE k='profile'").fetchone()
    P.clear()
    P.update(DEFAULTS)
    stored = json.loads(row["v"]) if row else {}
    # v1/v2 kept a single race inside the profile: move it to the races table once
    if "race_name" in stored and not db.execute("SELECT 1 FROM races").fetchone():
        preset = OLD_RACE_TYPES.get(stored.get("race_type"), "70.3 / half-distance triathlon")
        legs = [
            dict(sport=s, km=km, elev=stored.get("elev_gain", 0) if s == "Bike" else 0) for s, km in PRESETS[preset][1]
        ]
        db.execute(
            "INSERT INTO races(name,date,preset,legs,priority,temp_c,t1,t2,goal_s,result_s,notes) "
            "VALUES(?,?,?,?,?,?,?,?,?,?,?)",
            (
                stored["race_name"],
                stored.get("race_date", dt.date.today().isoformat()),
                preset,
                json.dumps(legs),
                "A",
                stored.get("temp_c", 20),
                stored.get("t1", 180),
                stored.get("t2", 120),
                None,
                None,
                "",
            ),
        )
    for k in ("race_name", "race_date", "race_type", "elev_gain", "temp_c", "t1", "t2"):
        stored.pop(k, None)
    if row and "setup_done" not in stored:
        stored["setup_done"] = True  # existing athlete from an earlier version
    # races used to be referenced by local row number; sync needs their permanent ids
    uid_of = {r["id"]: r["uid"] for r in db.execute("SELECT id, uid FROM races")}
    if isinstance(stored.get("plan_race"), int):
        stored["plan_race"] = uid_of.get(stored["plan_race"], "")
    # the packing lists used to live in the profile, which syncs as one piece: each goes onto its race once
    lists = {}
    for k in stored.get("checklist", []):
        rid, rest = k.split(":", 1)
        uid = uid_of.get(int(rid)) if rid.isdigit() else rid
        lists.setdefault(uid, dict(done=[], mine=[]))["done"].append(rest)
    for uid, group, text in stored.get("check_extra", []):
        lists.setdefault(uid, dict(done=[], mine=[]))["mine"].append([group, text])
    for uid, cl in lists.items():
        db.execute("UPDATE races SET checklist=? WHERE uid=? AND checklist IS NULL", (json.dumps(cl), uid))
    if not kv_get(db, "race_kinds"):  # races used to be told apart by name; the preset and a flag say it now, once
        for rid, name, preset, legs in db.execute("SELECT id, name, preset, legs FROM races").fetchall():
            run = all(leg["sport"] == "Run" for leg in json.loads(legs or "[]"))
            if run and preset != BYU_PRESET and BYU_WORDS.search(name or ""):
                db.execute("UPDATE races SET preset=? WHERE id=?", (BYU_PRESET, rid))
            elif "backyard" in (name or "").lower() and not (run and preset == BYU_PRESET):
                db.execute("UPDATE races SET self_supported=1 WHERE id=?", (rid,))
        db.execute("INSERT OR REPLACE INTO kv VALUES('race_kinds', '1')")
    P.update({k: v for k, v in stored.items() if k in DEFAULTS})
    if P["sync_code"]:  # the single PC an earlier version paired with becomes the first of several
        P["sync_peers"] = [
            dict(
                id=secrets.token_hex(4),
                name="",
                host=P["sync_host"],
                code=P["sync_code"],
                remote_rev=P["sync_remote_rev"],
                pushed_rev=P["sync_pushed_rev"],
                last=P["sync_last"],
                echo=[],
            ),
            *P["sync_peers"],
        ]
        P.update(sync_host="", sync_code="", sync_remote_rev=0, sync_pushed_rev=0, sync_last="")
    this_device(P)  # mint this install's id once, here, so the save below is what persists it
    # a profile saved before sync existed counts as edited now, so a brand-new phone never overrides it.
    # A fresh default profile is never an edit: it gets rev 0 on first save and only real edits stamp it.
    save_profile(db, touch=bool(row) and kv_get(db, "profile_rev") is None)
    note_thresholds(P)


def save_profile(db, touch=True):
    """touch=True marks a real edit that should sync; loading or updating local-only keys passes False."""
    db.execute("INSERT OR REPLACE INTO kv VALUES('profile', ?)", (json.dumps(P),))
    db.execute("INSERT OR REPLACE INTO kv VALUES('saved_at', ?)", (dt.datetime.now().isoformat(timespec="seconds"),))
    if touch:
        db.execute("INSERT OR REPLACE INTO kv VALUES('profile_updated', ?)", (str(now_ms()),))
        db.execute("INSERT OR REPLACE INTO kv VALUES('profile_rev', ?)", (str(bump_rev(db)),))
    else:
        db.execute("INSERT OR IGNORE INTO kv VALUES('profile_updated', '0')")
        db.execute("INSERT OR IGNORE INTO kv VALUES('profile_rev', '0')")
    db.commit()


def _spread(vals, floor):
    """(mean, standard deviation) with a floor on the spread, so a handful of identical mornings can't make the next
    ordinary one look like an emergency."""
    m = sum(vals) / len(vals)
    return m, max(floor, (sum((v - m) ** 2 for v in vals) / len(vals)) ** 0.5)


FEEL = {"fatigue": 5.0, "soreness": 4.0, "stress": 3.0, "mood": 3.0}  # points each step of a 1-5 rating costs


def readiness_detail(rows, tsb, issues=(), p=None, today=None):
    """This morning against the athlete's own normal, signal by signal. rows: wellness rows newest first.

    Fixed cut-offs ("resting HR up 5") are wrong for nearly everyone: five beats is noise for one athlete and illness
    for another. Each signal is measured in the athlete's own day-to-day spread, today and over the last week
    together, and costs points in proportion. HRV is read as the literature reads it: on a log scale, a 7-day average
    against a longer baseline, with half a standard deviation as the smallest change that means anything."""
    p, today = p or P, today or dt.date.today()
    felt = ("rhr", "hrv", "sleep_h", "soreness", "stress", "fatigue", *NIGHT_KINDS.values())
    get = lambda r, k: r[k] if k in r.keys() else None  # rows made before the overnight columns
    # a day with only a weight or VO2max reading is not a check-in: it says nothing about how the body feels
    rows = [r for r in rows if any(r[k] is not None for k in felt)]
    if not rows or rows[0]["date"] < (today - ONE).isoformat():
        return None  # a check-in from days ago says nothing about this morning
    t, age = rows[0], lambda r: (today - dt.date.fromisoformat(r["date"])).days
    prev = [r for r in rows[1:] if age(r) <= 67]
    out = []

    def add(key, label, value, cost, text, usual="", scale=None):
        watch, low = (9, 22) if key == "feel" else (4, 10)  # four ratings in one row, so they add up to more
        state = "ok" if cost < watch else "watch" if cost < low else "low"
        out.append(dict(key=key, label=label, value=value, cost=round(cost, 1), text=text, usual=usual, scale=scale,
                        state=state))

    body = (("hrv", "HRV", "ms", -1, 0.06, 24), ("rhr", "Resting HR", "bpm", 1, 1.5, 20))
    for key, label, unit_, worst, floor, most in body:
        if not t[key]:
            continue
        f, back = (math.log, math.exp) if key == "hrv" else (float, float)
        old = [f(r[key]) for r in prev if r[key] and age(r) > 7]
        base = old if len(old) >= 10 else [f(r[key]) for r in prev if r[key]]
        if len(base) < 4:
            add(key, label, f"{t[key]:.0f} {unit_}", 0, f"Learning your normal: {len(base)} of 4 mornings so far.")
            continue
        m, sd = _spread(base, floor)
        week = [f(r[key]) for r in [t, *prev] if r[key] and age(r) <= 7]
        z = max(-4.0, min(4.0, (f(t[key]) - m) / sd)) * worst
        zw = max(-4.0, min(4.0, (sum(week) / len(week) - m) / sd)) * worst
        off = 0.55 * z + 0.6 * zw  # above zero is the bad direction for both
        cost = max(0.0, min(1.0, (off - 0.5) / 2.2)) * most
        # far outside anything normal is not a bigger version of a little off: it is usually the first sign of illness
        alarm = (t[key] - m >= max(8, 3.5 * sd)) if key == "rhr" else (f(t[key]) - m <= -max(0.45, 3.5 * sd))
        if alarm:
            cost = 46.0 if key == "rhr" else 34.0
        lo, hi = back(m - sd), back(m + sd)
        way = "below" if worst < 0 else "above"
        text = "In your normal range." if cost < 4 else (
            f"{'Well ' if cost >= 10 else 'A little '}{way} your normal"
            + (", and it has been drifting that way all week." if zw > 0.7 else " this morning."))
        if alarm:
            text = f"Far {way} your normal, which often comes a day before feeling ill. See how you are first."
        if key == "hrv" and z < -2.2 and cost < 4:
            text = "Unusually high for you. Often just well rested; with heavy legs it can mean deep fatigue."
        add(key, label, f"{t[key]:.0f} {unit_}", cost, text, f"{lo:.0f}-{hi:.0f}",
            dict(v=round(t[key], 1), lo=round(lo, 1), hi=round(hi, 1), min=round(back(m - 3.2 * sd), 1),
                 max=round(back(m + 3.2 * sd), 1)))
    # Overnight vitals tend to move a day or two before you feel ill; the margins sit above ordinary nightly noise
    for key, label, unit_, margin, most, why in (
        ("resp", "Breathing asleep", "/min", 1.5, 16, "Breathing faster asleep than usual, an early sign of illness."),
        ("wrist_c", "Wrist temperature", "°C", 0.5, 16,
         "Wrist temperature up overnight, often the first sign of illness."),
        ("spo2", "Blood oxygen", "%", -2.0, 11, "Blood oxygen lower overnight than usual."),
    ):
        now, usual = get(t, key), [get(r, key) for r in prev[:7] if get(r, key)]
        if not now or not usual:
            continue
        m = sum(usual) / len(usual)
        off = now - m > margin if margin > 0 else now < 94 and now - m < margin
        as_ = lambda v: f"{v:.0f}{unit_}" if key == "spo2" else f"{v:.1f}{unit_}"
        if off and key == "wrist_c":  # the watch reports the change from your norm, not a body temperature
            add(key, label, f"{now - m:+.1f}{unit_}", most, why)
        elif off:
            add(key, label, as_(now), most, why, as_(m))
    if t["sleep_h"]:
        need = sleep_goal(p)
        nights = [r["sleep_h"] for r in [t, *prev] if r["sleep_h"] and age(r) <= age(t) + 3]
        short, debt = need - t["sleep_h"], need - sum(nights) / len(nights)
        cost = max(0.0, min(1.0, (short - 0.5) / 2.5)) * 13 + max(0.0, min(1.0, (debt - 0.5) / 2)) * 9
        text = "Enough." if cost < 4 else (
            f"{short:.1f} h short of the {need:g} h you aim for" if short >= 0.5 else "Last night was fine")
        if len(nights) >= 3 and debt >= 0.75:
            text += f", and {debt:.1f} h a night short over the last {len(nights)}"
        add("sleep", "Sleep", f"{t['sleep_h']:.1f} h", cost, text.rstrip(".") + ".", f"goal {need:g} h",
            dict(v=t["sleep_h"], lo=need - 0.5, hi=need + 1.5, min=3, max=max(11, need + 2)))
    rated = [(k, get(t, k)) for k in FEEL if get(t, k)]
    if rated:
        cost, top = 0.0, []
        for k, v in rated:
            mine = [r[k] for r in prev if r[k]]
            usual = sorted(mine)[len(mine) // 2] if len(mine) >= 7 else 1
            pts = max(0.0, (v - 1) - 0.5 * (usual - 1)) * FEEL[k]  # half credit for what is normal for you
            cost += pts
            if v >= 3 and v >= usual + 1:
                top.append(("low mood" if k == "mood" else k, v))
        names = " and ".join(n for n, _ in sorted(top, key=lambda x: -x[1])[:2]) if cost >= 6 else ""
        avg = sum(v for _, v in rated) / len(rated)
        plain = "About your usual." if cost < 14 else "Rated heavy, as it has been lately."
        text = f"{names[:1].upper()}{names[1:]} up on your usual." if names else (
            "You rate yourself fresh." if avg < 2 else plain)
        add("feel", "How you feel", f"{avg:.1f} of 5", cost, text, "1 is best",
            dict(v=round(avg, 1), lo=1, hi=2.2, min=1, max=5))
    if tsb < -20:
        cost = min(1.0, (-20 - tsb) / 25) * 12
        add("form", "Form", f"{tsb:+.0f}", cost, "You are carrying a lot of recent training.", "above -20")
    for i in issues:
        add("issue", i["name"], SEVERITY[i["severity"]].lower(), i["severity"] * 8, "Active, so today bends around it.")
    # costs add up with diminishing effect, so one bad night is a bad night and not a zero; each is then restated in
    # points of the final score, so the parts still sum to the whole
    total = sum(f["cost"] for f in out)
    score = round(100 * math.exp(-total / 90))
    for f in out:
        f["cost"] = round(f["cost"] * (100 - score) / total, 1) if total else 0
    have = [k for k in ("hrv", "rhr", "sleep", "feel") if any(f["key"] == k for f in out)]
    return dict(score=score, factors=out, signals=len(have), of=4, yesterday=t["date"] < today.isoformat())


# the one-tap morning check-in, in the app and on a widget: what each answer writes down
FEELS = {
    "great": ("Great", dict(fatigue=1, soreness=1, mood=1)),
    "normal": ("Normal", dict(fatigue=2, soreness=2, mood=2)),
    "rough": ("Rough", dict(fatigue=4, soreness=4, mood=3)),
}


def readiness(rows, tsb, issues=()):
    """(score, lines) for the places that show one number and a sentence; readiness_detail has the working."""
    d = readiness_detail(rows, tsb, issues)
    if not d:  # an injury alone is not a reading of this morning: the verdict handles it, not a made-up score
        return None, ["Log a morning check-in on the Wellness page to get a readiness score."] + [
            f"{i['name']} ({SEVERITY[i['severity']].lower()})" for i in issues
        ]
    score = d["score"]
    advice = (
        "Green light - hit today's key session."
        if score >= 80
        else (
            "Train, but cap intensity at tempo; swap intervals to Z2 if legs feel flat."
            if score >= 60
            else "Easy day or rest. Recovery is where fitness is banked."
        )
    )
    when = " (from yesterday)" if d["yesterday"] else ""
    notes = [f"{f['label']} {f['value']}: {f['text'][:1].lower()}{f['text'][1:]}"
             for f in sorted(d["factors"], key=lambda f: -f["cost"]) if f["state"] != "ok"]
    return score, [f"Readiness {score}/100{when}: {advice}"] + notes


# ---------------------------------------------------------------- desktop API (called from ui.html via pywebview)


def _locked(fn):
    def w(self, *a):
        with self._lock:
            return fn(self, *a)

    w.__name__ = fn.__name__
    return w


def race_levers():
    """(key, label, unit, profile key, factor to the stored unit, lo, hi, step, sport it needs) for the what-if
    sliders on a race. The same five the needle list tries, so a slider at the needle's size agrees with it."""
    pace_f, kg_f = (KM_MI if imp() else 1), (KG_LB if imp() else 1)
    return [
        ("ftp", "FTP", "W", "ftp", 1, -30, 30, 5, "Bike"),
        ("cda", "CdA", "", "cda", 1, -0.04, 0.04, 0.005, "Bike"),
        ("pace", "Threshold pace", "s" + unit("pace"), "run_thr_pace", 1 / pace_f, -30, 30, 1, "Run"),
        ("css", "CSS", "s" + unit("swim"), "css", 1, -8, 8, 1, "Swim"),
        ("weight", "Body weight", unit("weight"), "weight_kg", 1 / kg_f, -5, 5, 0.5, None),
    ]


def _bests_after(fn):
    """Attach the personal bests this save created (new_bests) to a successful result."""

    def w(self, *a):
        before = self._went()
        r = fn(self, *a)
        if isinstance(r, dict) and r.get("ok"):
            self._estimate_rides()
            r["new_bests"] = self._new_bests(before)
            self._show_bests([b["key"] for b in r["new_bests"]])  # the screen that saved it celebrates it
        return r

    w.__name__ = fn.__name__
    return w


def _f(v, fmt="{:.0f}"):
    return fmt.format(v) if v else ""


def not_done(sessions, rows, day):
    """Planned sessions for `day` that no logged workout covers yet. Each logged workout ticks off one planned
    session of the same sport (Brick counts as Bike), so two planned runs and one logged run leave one open."""
    fam = lambda sp: SPORT_FAMILY.get(sp, sp)
    logged = [fam(w["sport"]) for w in rows if w["date"] == day.isoformat()]
    out = []
    for s in sessions:
        if s[1] not in ("Race", "Rest") and fam(s[1]) in logged:
            logged.remove(fam(s[1]))
        else:
            out.append(s)
    return out


def sess_ref(s):
    """A planned session points at a race (int id) or at a session the athlete scheduled ("s:uid"); `ref` is its
    stable name for moving, pinning and skipping."""
    return dict(
        race_id=s[5] if isinstance(s[5], int) else None,
        sched=sched_uid(s[5]),
        ref=s[5] if isinstance(s[5], str) else None,
    )


def _nice_date(d):
    year = f", {d.year}" if (dt.date.today() - d).days > 365 else ""  # a date over a year back needs its year
    return f"{d:%a, %b} {d.day}{year}"


# ---------------------------------------------------------------- plain words
# "ran 8k in 42 min, felt easy", "holiday 3 to 10 jan", "how far did I run last month?" A grammar, not a language model:
# it works offline, answers the same way every time and cannot make a number up. Each reader lifts the parts it knows
# out of the sentence and what nobody took becomes the note. Reading never saves: the screen shows what was understood,
# and the athlete presses the button.
_WORD_N = dict(a=1, an=1, one=1, two=2, three=3, four=4, five=5, six=6, seven=7, eight=8, nine=9, ten=10, eleven=11,
               twelve=12, fifteen=15, twenty=20, thirty=30, forty=40, fifty=50, sixty=60, ninety=90)
_D = r"(\d+(?:[.,]\d+)*)"  # a number in digits; _N also takes it in words, for units long enough not to be a slip
_N = r"(\d+(?:[.,]\d+)*|" + "|".join(sorted(_WORD_N, key=len, reverse=True)) + ")"
_MON = r"(jan(?:uary)?|feb(?:ruary)?|mar(?:ch)?|apr(?:il)?|may|june?|july?|aug(?:ust)?|sept?(?:ember)?|" \
       r"oct(?:ober)?|nov(?:ember)?|dec(?:ember)?)"
_DAY = r"(mon(?:day)?|tues?(?:day)?|wed(?:nesday|s)?|thur?s?(?:day)?|fri(?:day)?|saturday|sunday|" \
       r"(?<=[a-z\d-] )(?:sat|sun)(?=$|[^a-z]))(?:'?s)?"
_NTH = r"(\d{1,2})(?:st|nd|rd|th)?"
SAY_SPORTS = [  # (sport, indoors, words)
    ("Brick", False, r"brick"),
    ("Swim", False, r"swam|swum|swim(?:s|ming)?"),
    ("Bike", True, r"zwift(?:ed)?|turbo|peloton|trainer|spin class"),
    ("Bike", False, r"rode|rides?|riding|bik(?:e|es|ed|ing)|cycl(?:e|ed|ing)|spin"),
    ("Run", True, r"treadmill|dreadmill"),
    ("Run", False, r"ran|runs?|running|jog(?:s|ged|ging)?|parkrun"),
    ("Hike", False, r"hik(?:e|es|ed|ing)"),
    ("Walk", False, r"walk(?:s|ed|ing)?"),
    ("Row", False, r"row(?:s|ed|ing)?|erg(?:ed)?"),
    ("Ski", False, r"ski(?:s|ed|ied|ing)?"),
    ("Paddle", False, r"paddl(?:e|ed|ing)|kayak(?:ed|ing)?|canoe(?:d|ing)?"),
    ("Strength", False, r"gym|strength(?: training| session| work)?|lift(?:ed|ing)?|weights|weight training"),
    ("Mobility", False, r"yoga|pilates|stretch(?:ed|ing)?|mobility|foam roll(?:ed|ing)?"),
]
SAY_EFFORT = [  # (RPE, words), the longer phrase before the shorter one it contains
    (10, r"all[ -]?out|max(?:imal|ed out)?(?: effort)?|full gas|flat out"),
    (9, r"(?:very|really|super|extremely) (?:hard|tough)|brutal"),
    (7, r"comfortably hard|tempo|solid|challenging|fairly hard|quite hard"),
    (2, r"(?:very|really|super|extremely) (?:easy|gentle|relaxed)|recovery"),
    (5, r"moderate|steady|medium"),
    (3, r"easy|relaxed|comfortable|gentle|chilled?"),
    (8, r"hard|tough|threshold|intervals?|vo2"),
]
_PAST = (r"\b(ran|rode|swam|swum|biked|cycled|jogged|walked|hiked|rowed|lifted|did|done|finished|completed|logged|"
         r"went|was|raced|zwifted|skied|paddled)\b")
_ASKS = (
    r"^(how|what|what's|whats|when|when's|which|who|where|why|did i|do i|am i|are my|is my|can i|could i|should i|"
    r"show|compare|tell me|find|list|explain|define|average|avg|total|longest|furthest|farthest|biggest|fastest|"
    r"quickest|predict|estimate|my (?:longest|fastest|average|best|last|next|total)|last (?:run|ride|swim)|"
    r"next (?:run|ride|swim|race|long|key|hard)|days (?:to|until|till)|pb|pr|best)\b|\?\s*$|"
    r"^(?:today|tomorrow|(?:this|next) week(?:end)?|(?:mon|tues|wednes|thurs|fri|satur|sun)day)$|"
    r"^(?:training load|tss|distance|mileage|hours|volume|sleep|hrv|weight|calories|pace|runs|rides|swims|workouts|"
    r"sessions)(?! ?:? ?\d)\b.*\b(?:this|last|past|since|in)\b")
_EDGE = set("i i'm im my me we it its it's was were is am are be been the a an in for with at of on and then to from "
            "by "
            "about around took take got get had have today this that please log did do done just but so went go going "
            "felt feel feeling feels session workout effort avg average averaged averaging total pace time distance hr "
            "km k mi miles min mins minutes hours hour watts w bpm over all up some very really quite bit long "
            "finished completed".split())


class Words:
    """A sentence being read. `take` lifts a part out, so what is left at the end is what nobody understood."""

    def __init__(self, text):
        t = str(text or "").translate(str.maketrans("’‘“”–—−×", "''\"\"---x"))
        self.raw = " ".join(t.split())[:300]
        self.more = []  # understood, but as words: "6x800m at 3:10" belongs in the note
        # lower-casing may lengthen a string (İ); positions in `low` have to be positions in `raw`
        self.low = "".join(c.lower() if len(c.lower()) == 1 else c for c in self.raw)

    def see(self, rx):
        return re.search(rx, self.low)

    def take(self, rx):
        m = re.search(rx, self.low)
        if m:
            self.low = self.low[:m.start()] + "\x01" * (m.end() - m.start()) + self.low[m.end():]
        return m

    def note(self):
        """What the athlete added in their own words: the leftovers, clause by clause, without the glue around them."""
        m = re.search(r"\bnotes?\s*:\s*(.+)$", self.low)
        if m:
            return self.raw[m.start(1):].strip()
        keep, at = [], 0
        for sep in [*re.finditer(r"[,;!?\n]|\.(?!\d)|\s-+\s", self.low), None]:
            end = sep.start() if sep else len(self.low)
            for seg in re.finditer(r"[^\x01]+", self.low[at:end]):
                words = list(re.finditer(r"[^\s]+", seg.group()))
                while words and words[0].group().strip("'\"()") in _EDGE:
                    # "with Sam", "along the river" read better with the word that ties them on
                    rest = [x.group() for x in words[1:] if x.group() not in ("the", "my", "a")]
                    if words[0].group() == "with" and rest and rest[0] not in _EDGE:
                        break
                    words.pop(0)
                while words and words[-1].group().strip("'\"()") in _EDGE:
                    words.pop()
                if words and any(c.isalpha() for c in "".join(x.group() for x in words)):
                    a, b = at + seg.start() + words[0].start(), at + seg.start() + words[-1].end()
                    keep.append(self.raw[a:b].strip())
            at = sep.end() if sep else end
        text = ", ".join(self.more + keep)
        return text[:1].upper() + text[1:]


def _nof(s):
    if s in _WORD_N:
        return float(_WORD_N[s])
    if re.fullmatch(r"\d{1,3}(?:,\d{3})+", s):
        return float(s.replace(",", ""))
    s = s.replace(",", ".")
    return float(s if s.count(".") < 2 else s.replace(".", ""))


def _month_span(y, m):
    a = dt.date(y, m, 1)
    return a, dt.date(y + m // 12, m % 12 + 1, 1) - ONE


def say_days(w, today, ahead):
    """Every day or stretch of days named in the sentence, in the order they were said: [(first, last, position)].
    `ahead` settles the unclear ones: "saturday" is the coming one in a plan and the last one in a log."""
    found, wk = [], today - ONE * today.weekday()
    add = lambda m, a, b=None: found.append((a, b or a, m.start()))
    first3 = lambda s: "jan feb mar apr may jun jul aug sep oct nov dec".split().index(s[:3]) + 1

    def near(month, day, year=None):
        out = []
        for y in [int(year)] if year else (today.year - 1, today.year, today.year + 1):
            try:
                out.append(dt.date(y, month, day))
            except ValueError:
                pass
        if year or not out:
            return out[0] if out else None
        side = [d for d in out if (d >= today if ahead else d <= today)]
        return (min if ahead else max)(side) if side else None

    def each(rx, fn):
        while True:
            m = w.take(rx)
            if not m:
                return
            got = fn(m)
            if got and got[0]:
                add(m, *got)

    iso = lambda m: (dt.date(int(m[1]), int(m[2]), int(m[3])),)
    try:
        each(r"\b(20\d\d)-(\d\d)-(\d\d)\b", iso)
    except ValueError:
        pass
    yr = r"(?:,? (20\d\d))?\b"
    link = r" ?(?:-|to|until|till|through|thru|and) ?(?:the )?"

    def both(a, b):  # the end of a range decides its year; the start is the last such day before it
        if not a or not b:
            return None
        while a > b:
            a = a.replace(year=a.year - 1) if (a.month, a.day) != (2, 29) else a - 365 * ONE
        return a, b

    each(rf"\b{_NTH}{link}{_NTH}(?: of)? {_MON}{yr}",
         lambda m: both(near(first3(m[3]), int(m[1]), m[4]), near(first3(m[3]), int(m[2]), m[4])))
    each(rf"\b{_MON} {_NTH}{link}{_NTH}{yr}(?! ?(?:min|km|k\b|mi|h\b|h\d))",
         lambda m: both(near(first3(m[1]), int(m[2]), m[4]), near(first3(m[1]), int(m[3]), m[4])))
    each(rf"\b{_NTH}(?: of)? {_MON}{yr}", lambda m: (near(first3(m[2]), int(m[1]), m[3]),))
    each(rf"\b{_MON} (?:the )?{_NTH}(?!\d|:|[.,]\d| ?(?:k|km|mi|min)\b){yr}",
         lambda m: (near(first3(m[1]), int(m[2]), m[3]),))

    def slashed(m):
        a, b = int(m[1]), int(m[2])
        month, day = (a, b) if a <= 12 and (imp() or b > 12) else (b, a)
        y = m[3] and (int(m[3]) if len(m[3]) == 4 else 2000 + int(m[3]))
        return (near(month, day, y),) if 1 <= month <= 12 else None

    each(r"(?:(?<=\bon )|(?<=from )|(?<=\bto )|(?<=since )|(?<=until ))(\d{1,2})/(\d{1,2})(?:/(\d{4}|\d\d))?\b",
         slashed)
    each(r"\bday after tomorrow\b", lambda m: (today + 2 * ONE,))
    each(r"\bday before yesterday\b", lambda m: (today - 2 * ONE,))
    each(r"\b(?:tomorrow|tmrw|tmr|tomorow)(?:'?s)?\b", lambda m: (today + ONE,))
    each(r"\b(?:yesterday(?:'?s)?|last night)\b", lambda m: (today - ONE,))
    each(rf"\b{_N} (day|week)s? ago\b", lambda m: (today - ONE * int(_nof(m[1])) * (7 if m[2] == "week" else 1),))
    each(rf"\bin {_N} (day|week)s?\b", lambda m: (today + ONE * int(_nof(m[1])) * (7 if m[2] == "week" else 1),))
    each(r"\b(?:the )?rest of (?:the|this) week\b", lambda m: (today, wk + 6 * ONE))

    def rolling(m):
        k = int(_nof(m[2])) * dict(day=1, week=7, month=30, year=365)[m[3]]
        return (today, today + ONE * (k - 1)) if m[1] == "next" else (today - ONE * (k - 1), today)

    each(rf"\b(?:the )?(last|past|next|previous) {_N} (day|week|month|year)s?\b", rolling)
    # "the 12th", with the month left out: the nearest one in the right direction

    def bare(m):
        d = int(m[1])
        for k in range(0, 62):
            x = today + ONE * (k if ahead else -k)
            if x.day == d:
                return (x,)
        return None

    each(r"\bthe (\d{1,2})(?:st|nd|rd|th)\b", bare)

    def calendar(m):
        which, what = m[1], m[2]
        if what == "weekend":
            sat = wk + 5 * ONE
            sat += {"last": -7, "past": -7, "next": 7}.get(which, 0) * ONE
            if not ahead and which not in ("last", "past", "next") and sat > today:
                sat -= 7 * ONE
            return sat, sat + ONE
        if what == "week":
            if which == "past":
                return today - 6 * ONE, today
            a = wk + {"last": -7, "previous": -7, "next": 7}.get(which, 0) * ONE
            return a, a + 6 * ONE
        k = {"last": -1, "previous": -1, "next": 1}.get(which, 0)
        if which == "past":
            return today - ONE * (29 if what == "month" else 364), today
        if what == "year":
            return dt.date(today.year + k, 1, 1), dt.date(today.year + k, 12, 31)
        i = today.year * 12 + today.month - 1 + k
        return _month_span(i // 12, i % 12 + 1)

    each(r"\b(this|the|next|last|past|previous) (weekend|week|month|year)(?:'?s)?\b", calendar)

    def weekday(m):
        i = "mon tue wed thu fri sat sun".split().index(m[2][:3])
        if m[1] == "next":
            return (wk + ONE * (7 + i),)
        if m[1] == "this":
            return (wk + ONE * i,)
        if m[1] in ("last", "past"):
            return (today - ONE * ((today.weekday() - i - 1) % 7 + 1),)
        return (today + ONE * ((i - today.weekday()) % 7) if ahead else today - ONE * ((today.weekday() - i) % 7),)

    each(rf"\b(?:(last|past|next|this|on|coming) )?{_DAY}(?![a-z])", weekday)

    def month(m):
        k = first3(m[1])
        if m[2]:
            return _month_span(int(m[2]), k)
        y = today.year + (1 if ahead and k < today.month else -1 if not ahead and k > today.month else 0)
        return _month_span(y, k)

    each(rf"(?:(?<=\bin )|(?<=since )|(?<=during )|(?<=last )|(?<=for )|(?<=vs )|(?<=and )|(?<=with )|(?<=to )){_MON}"
         r"(?: (20\d\d))?\b", month)
    each(rf"\b(jan(?:uary)|feb(?:ruary)|april|june|july|august|september|october|november|december)(?: (20\d\d))?\b",
         month)
    each(r"\b(20[0-4]\d)\b", lambda m: (dt.date(int(m[1]), 1, 1), dt.date(int(m[1]), 12, 31)))
    each(r"\b(?:today(?:'?s)?|tonight|this (?:morning|afternoon|evening))\b", lambda m: (today,))
    each(r"\bweekend\b", lambda m: calendar({1: "this", 2: "weekend"}))
    return sorted(found, key=lambda x: x[2])


def say_sport(w):
    """(sport, indoors) named first in the sentence, or (None, False)."""
    hits = [(m.start(), s, ins, rx) for s, ins, rx in SAY_SPORTS for m in [w.see(rf"\b(?:{rx})\b")] if m]
    if not hits:
        return None, False
    _, sport, _, _ = min(hits)
    inside = any(h[2] and h[1] == sport for h in hits) or bool(w.see(r"\bindoors?\b"))
    # the verb and the place it happened are both spent: "rode zwift", "ran on the treadmill"
    for _, s, _, rx in hits:
        if s == sport:
            w.take(rf"\b(?:on (?:the|my) )?(?:{rx})\b")
    w.take(r"\bindoors?\b")
    return sport, inside


_HMS = r"(\d{1,2}):(\d\d)(?::(\d\d))?"


def say_amounts(w, sport):
    """How far, how long and how hard: dict(km, dur, pace, hr, watts, rpe). `pace` is seconds per km."""
    out = dict(km=None, dur=None, pace=None, hr=None, watts=None, rpe=None)
    w.take(r"\bat \d{1,2}(?::\d\d)? ?(?:am|pm)\b")
    m = w.take(r"\b\d{1,2} ?x ?\d+(?:[.,:]\d+)? ?(?:m|km|k|min(?:ute)?s?|mi|miles?|sec(?:ond)?s?|s|yds?)?\b"
               r"(?: ?(?:@|at|in|on) ?\d{1,2}:\d\d(?: ?/ ?\w+)?)?")
    if m:
        w.more.append(w.raw[m.start():m.end()].strip())
    per = lambda u: 10 / YD if u.startswith("100") and "y" in u else 10 if u.startswith("100") else (
        1 / KM_MI if u.startswith("mi") else 1)
    m = w.take(r"(?:(?:@|\bat|\bpace(?: of)?|\baverag\w+|\bavg) ?)?\b(\d{1,2}):(\d\d) ?(?:min(?:utes?)? ?)?(?:/|per |"
                "a |an ) ?"
               r"(100 ?(?:m|yd?s?|yards|met\w+)?|kilomet\w+|km|k|miles?|mi)\b")
    if m:
        out["pace"] = (int(m[1]) * 60 + int(m[2])) * per(m[3])
    else:
        m = w.take(r"(?:(?:@|\bat) ?)?\b(\d{1,2}):(\d\d) pace\b") or w.take(r"@ ?(\d{1,2}):(\d\d)\b(?!:)") or (
            w.see(r"\bpace\b") and w.take(r"\bpace(?: of| was)? (\d{1,2}):(\d\d)\b"))
        if m:
            unit_ = "100" + ("y" if imp() else "") if sport == "Swim" else "mi" if imp() else "km"
            out["pace"] = (int(m[1]) * 60 + int(m[2])) * per(unit_)
    m = w.take(rf"(?:(?:@|\bat|\baverag\w+|\bavg) ?)?\b{_D} ?(km/?h|kph|mph)\b")
    if m:
        out["pace"] = 3600 / max(1.0, _nof(m[1]) * (KM_MI if m[2] == "mph" else 1))
    m = (w.take(r"\b(?:avg|average|mean)? ?(?:hr|heart ?rate|pulse)(?: (?:of|was|avg|average|averaged|around|about|at|"
                 "~))* ?:? ?"
                r"(\d{2,3})\b") or w.take(r"\b(\d{2,3}) ?(?:bpm|hr)\b"))
    out["hr"] = int(m[1]) if m and 40 <= int(m[1]) <= 230 else None
    m = w.take(r"(?:(?:@|\bat|\baverag\w+|\bavg) ?)?\b(\d{2,4}) ?(?:w|watts?)\b")
    out["watts"] = int(m[1]) if m else None
    m = w.take(r"\b(?:rpe|effort)(?: of| was|:)? ?(10|\d)\b(?:/10)?") or w.take(r"\b(10|\d) ?(?:/|out of) ?10\b")
    if m:
        out["rpe"] = max(1, int(m[1]))
    # how long
    dur = None
    if w.take(r"\bhalf (?:an|a) hour\b"):
        dur = 1800.0
    else:
        m = w.take(rf"\b{_N} hours? and a half\b") or w.take(r"\b(an) hour and a half\b")
        if m:
            dur = (_nof(m[1]) + 0.5) * 3600
        else:
            m = w.take(rf"\b{_N} ?(?:h|hrs?|hours?)(?:(?: and)? ?(\d{{1,2}}) ?(?:m(?:in(?:ute)?s?)?)?)?"
                       r"(?: ?(\d{1,2}) ?s(?:ec(?:ond)?s?)?)?(?![a-z\d:])")
            if m:
                dur = _nof(m[1]) * 3600 + int(m[2] or 0) * 60 + int(m[3] or 0)
    # how far, before a bare "1500 m" can be mistaken for minutes
    km = None
    if w.take(r"\bhalf[ -]?marathon\b") or (sport in (None, "Run") and w.take(r"\bhalf\b(?! an| a\b)")):
        km = 21.0975
    elif w.take(r"\bmarathon\b"):
        km = 42.195
    else:
        long_ = r"kilomet(?:er|re)s?|kms?|k|clicks|miles?|mi|yards?|yds?|met(?:er|re)s?"
        m = w.take(rf"\b{_D} ?({long_})\b") or w.take(rf"\b{_N} (kilomet(?:er|re)s?|miles?|k)\b")
        if not m and sport in ("Swim", None):
            m = w.take(r"\b(\d{3,5}|\d,\d{3}) ?(m)\b")
        if not m:
            m = w.take(r"\b([2-9]\d\d|\d{4,5}|\d,\d{3}) ?(m)\b")
        if m:
            u = m[2]
            f = KM_MI if u.startswith("mi") else YD / 1000 if u.startswith("y") else 0.001 if u.startswith("m") else 1
            km = _nof(m[1]) * f
    m = w.take(r"\b(\d{1,3}) (?:lengths?|laps?)\b") if sport == "Swim" and not km else None
    if m:
        pool = w.take(r"\b(?:of |in |x )?(?:a |an )?(25|50|33|20) ?(m|y(?:d|ard)?s?)?(?:et\w+)?(?: pool)?\b")
        out["lengths"] = int(m[1])
        if pool:
            km = int(m[1]) * int(pool[1]) * (YD if (pool[2] or "").startswith("y") else 1) / 1000
    if "parkrun" in w.raw.lower() and not km:
        km = 5.0
    out["km"] = km
    if dur is None:
        m = w.take(rf"\b{_HMS}\b")
        if m and m[3]:
            dur = int(m[1]) * 3600 + int(m[2]) * 60 + int(m[3])
        elif m:  # "1:05" is an hour and five for a run of 12 km and a minute for a sprint: the likely speed decides
            a, b = int(m[1]) * 3600 + int(m[2]) * 60, int(m[1]) * 60 + int(m[2])
            lo, hi = SAY_SPEED.get(sport, (2, 60))
            fits = [d for d in (a, b) if km and lo <= km / (d / 3600) <= hi]
            dur = fits[0] if len(fits) == 1 else b if int(m[1]) >= 10 else a
        else:
            m = w.take(rf"\b{_N} ?(?:minutes?|mins?)(?: (?:and )?(\d{{1,2}}) ?s(?:ec(?:ond)?s?)?)?\b") or w.take(
                r"\b(\d{1,3}) ?(?:m|')(?: ?(\d{1,2}) ?(?:s|\"))?(?![a-z\d])")
            if m:
                dur = _nof(m[1]) * 60 + int(m[2] or 0)
            elif km:  # "8k in 42"
                m = w.take(r"\bin (\d{2,3})\b(?!:)")
                dur = int(m[1]) * 60.0 if m else None
    out["dur"] = dur
    if out["rpe"] is None:
        for rpe, rx in SAY_EFFORT:
            if w.see(rf"(?<!not )(?<!n't )\b(?:{rx})\b"):
                w.take(rf"\b(?:{rx})\b")
                out["rpe"] = rpe
                break
    return out


# km/h an amateur can plausibly average: outside it, the sentence was misread or mistyped
SAY_SPEED = dict(Run=(4.5, 23.5), Bike=(9, 62), Swim=(1.2, 7.2), Walk=(1.5, 9), Hike=(1, 9), Row=(5, 23), Ski=(4, 35),
                 Paddle=(2, 18), Brick=(6, 50))
_IN_SPORT = dict(Run="run", Bike="ride", Swim="swim", Walk="walk", Hike="hike", Row="row", Ski="ski", Paddle="paddle",
                 Strength="strength session", Mobility="mobility session", Brick="brick", Other="session")
_DID_SPORT = dict(Run="ran", Bike="rode", Swim="swam", Walk="walked", Hike="hiked", Row="rowed", Ski="skied",
                  Paddle="paddled")


def _d(day, today=None):
    """"today", "tomorrow", "Fri 9 Jan" - a day the way a person would say it back."""
    today = today or dt.date.today()
    k = (day - today).days
    if -1 <= k <= 1:
        return ("yesterday", "today", "tomorrow")[k + 1]
    return f"{day:%a} {day.day} {day:%b}" + (f" {day.year}" if day.year != today.year and abs(k) > 200 else "")


def _up(s):
    return s[:1].upper() + s[1:]


def _span(a, b, today):
    """A stretch of days in words: "this week", "November 2026", "3 Jan to 10 Jan"."""
    wk = today - ONE * today.weekday()
    if a == b:
        return _d(a, today)
    if a <= dt.date(1971, 1, 1):
        return "all time"
    if b - a == 6 * ONE and a.weekday() == 0 and abs((a - wk).days) <= 7:
        return ("last week", "this week", "next week")[(a - wk).days // 7 + 1]
    if a.day == 1 and _month_span(a.year, a.month) == (a, b):
        return f"{a:%B}" + ("" if a.year == today.year else f" {a.year}")
    if (a.month, a.day, b.month, b.day) == (1, 1, 12, 31) and a.year == b.year:
        return str(a.year)
    if b == today:
        return f"the last {(b - a).days + 1} days"
    return f"{a.day} {a:%b} to {b.day} {b:%b}"


def _when(named):
    """A stretch of time with the word that ties it to a sentence: "in November", "from 3 Jan to 10 Jan"."""
    if named == "all time":
        return "in all"
    if re.match(r"(?:this|last|next) |yesterday|today|tomorrow|since ", named):
        return named
    return ("on " if re.match(r"[A-Z][a-z]{2} \d", named) else "from " if " to " in named else "in ") + named


def _hm(sec):
    """'45 min', '1 h 20' - for a sentence rather than a clock."""
    m = round((sec or 0) / 60)
    return f"{m} min" if m < 60 else f"{m // 60} h" + (f" {m % 60:02d}" if m % 60 else "")


def _far(sport, km):
    return swim_dist_ui(km) if sport == "Swim" and km < 10 else fd("dist", round(km, 1 if km >= 10 else 2))


def sess_name(s):
    """A planned session by name: "CSS set", "Long run Z2"."""
    head = re.split(r"[.:](?:\s|$)", planned_text(s[4] or "").strip() or s[1])[0]
    return re.sub(r"\s+@.*$|,.*$|\s+Z\d(?:-Z\d)?\b.*$|\s+\d+(?:-\d+)? min\b.*$", "", head).strip() or s[1]


def _say_log(api, text, today):
    """A workout that was done: "ran 8k in 42:10 yesterday, felt easy, knee a bit sore"."""
    w = Words(text)
    if w.see(_ASKS) or w.see(r"^(?:please )?(?:move|swap|skip|cancel|push|postpone|plan|schedule|add|only|set|"
                             r"shorten)\b"
                             r"|\b(?:goal|target|aiming)\b"):
        return None
    past = bool(w.see(_PAST))
    days = say_days(w, today, ahead=False)
    sport, indoor = say_sport(w)
    a = say_amounts(w, sport)
    if not (a["km"] or a["dur"] or (sport and (w.more or a.get("lengths")))) or not (sport or (a["km"] and a["dur"])):
        return None
    if days and days[0][0] > today:
        return None
    if a["pace"] and not (a["km"] and a["dur"]):
        if a["km"]:
            a["dur"] = a["km"] * a["pace"]
        elif a["dur"]:
            a["km"] = round(a["dur"] / a["pace"], 2)
    guess = False
    if not sport:  # two numbers give a speed, and a speed gives the sport away
        kmh, guess = a["km"] / (a["dur"] / 3600), True
        mine = [s for s in ("Run", "Bike", "Swim", "Walk", "Row") if s in P["sports"]]
        fits = [s for s in mine if SAY_SPEED[s][0] <= kmh <= SAY_SPEED[s][1]]
        sport = fits[0] if fits else mine[0] if mine else "Run"
        if "Bike" in fits and kmh > 16:
            sport = "Bike"
    day = days[0][0] if days else today
    if a["dur"] and a["dur"] > 30 * 3600:
        return None
    note, chips, warn = w.note(), [], ""
    f = dict(date=day.isoformat(), sport=sport, h="", m="", s="", dist="", hr=a["hr"] or "", w=a["watts"] or "",
             rpe=a["rpe"] or "", notes=note, indoor=indoor)
    if a["dur"]:
        sec = int(round(a["dur"]))
        f.update(h=sec // 3600 or "", m=sec % 3600 // 60, s=sec % 60 or "")
    if a["km"]:
        f["dist"] = leg_dist_ui(sport, a["km"])
    chips.append(dict(k="sport", t=sport + (" (my guess)" if guess else "") + (", indoors" if indoor else "")))
    chips.append(dict(k="day", t=_up(_d(day, today))))
    if a["km"]:
        chips.append(dict(k="dist", t=_far(sport, a["km"])))
    if a["dur"]:
        chips.append(dict(k="dur", t=hms(a["dur"])))
    if a["km"] and a["dur"]:
        kmh = a["km"] / (a["dur"] / 3600)
        chips.append(dict(k="pace", t=event_pace(sport, a["dur"], a["km"]) if sport in ("Run", "Swim", "Bike", "Row")
                          else speed_ui(kmh)))
        lo, hi = SAY_SPEED.get(sport, (0, 99))
        if not lo <= kmh <= hi:
            warn = f"That works out at {chips[-1]['t']}. Check the distance and the time."
    for k, v in (("hr", a["hr"] and f"{a['hr']} bpm"), ("w", a["watts"] and f"{a['watts']} W"),
                 ("rpe", a["rpe"] and f"Effort {a['rpe']}/10"), ("note", note and f"“{note}”")):
        if v:
            chips.append(dict(k=k, t=v))
    if not warn and a["dur"]:
        same = next((r for r in api._workouts() if r["date"] == day.isoformat() and r["sport"] == sport
                     and abs((r["dur_s"] or 0) - a["dur"]) < 0.15 * a["dur"]), None)
        if same:
            thing = f"{hms(same['dur_s'])} {_IN_SPORT.get(sport, 'session')}"
            warn = f"There is already a {thing} logged for {_d(day, today)}."
    what = _IN_SPORT.get(sport, "session")
    need = "" if a["dur"] else "How long did it take? Add it to the sentence, like “42 min”."
    if a.get("lengths") and not a["km"]:
        need = "How long is the pool? Say it like “60 lengths in a 25 m pool”."
    return dict(kind="log", icon="check", sport=sport, title=f"Log a {what}", chips=chips, warn=warn, need=need,
                form=f, open=["workout", f, "Edit details"], toast=f"{what.capitalize()} logged",
                do=None if need else [f"Log {what}", "save_workout", f],
                score=0.9 if past or not days else 0.72 if day == today else 0.6)


def _say_target(w, weeks, day, sport, today, end=None):
    """The planned sessions a sentence means: a day's, "the long run", "my next swim", else today's."""
    long_, hard = w.take(r"\blong\b"), w.take(r"\b(?:hard|key|intervals?|quality|speed) ?(?:session|workout|day)?\b")
    fam = lambda s: SPORT_FAMILY.get(s, s)
    live = [s for x in weeks for s in x["sessions"]
            if s[1] not in ("Race", "Rest", "Mobility") and isinstance(s[5], str) and s[2]
            and (not sport or fam(s[1]) == fam(sport))]
    if long_:
        live = [s for s in live if "long" in (s[5].split("|") + [""])[1] or s[4].startswith("Long")]
    if hard:
        live = [s for s in live if is_hard(s)]
    if day:
        return [s for s in live if day <= s[0] <= (end or day)]
    ahead = sorted((s for s in live if s[0] >= today), key=lambda s: s[0])
    if long_ or hard or sport:
        return [s for s in ahead if s[0] == ahead[0][0]] if ahead else []
    return [s for s in ahead if s[0] == today]


def _names(got):
    bits = [f"{sess_name(s)} ({_hm(s[2])})" for s in got[:3]]
    return " and ".join(", ".join(bits).rsplit(", ", 1)) + (f" and {len(got) - 3} more" if len(got) > 3 else "")


def _say_plan(api, text, today):
    """A change to the plan: move, swap, skip, days off, shorter, an easier week, a session of one's own."""
    w = Words(text)
    if w.see(_ASKS) and not w.see(r"^can i (?:move|swap|skip)"):
        return None
    verb = lambda rx: w.take(rf"\b(?:{rx})\b")
    card = lambda icon, title, change=None, **k: dict(
        dict(kind="plan", icon=icon, title=title, chips=[], score=0.95, change=change, toast="Plan updated",
             do=["Do it", "apply_change", change, title] if change else None), **k)
    moving = verb(r"move|shift|push(?: back)?|postpone|reschedule|bring forward|delay")
    swapping = not moving and verb(r"swap|switch|trade")
    skipping = not moving and not swapping and verb(r"skip|cancel|drop|miss|missing|ditch|scrap")
    off = not (moving or swapping or skipping) and verb(
        r"(?:a )?(?:rest|day|days) (?:day|off)|off day|no training|(?:can't|cannot|can not|won't) (?:train|run|ride|"
         "swim|make it)|"
        r"not training|days? off") or (w.see(r"\btake\b.{0,24}\boff\b") and verb("off") and w.take(r"\btake\b"))
    trip = verb(r"travell?ing|travel|away|(?:business )?trip|flying|abroad|holidays?|vacation|on hols|camping")
    busy = verb(r"busy|swamped|hectic|slammed")
    easier = verb(r"(?:easy|easier|lighter|light|recovery|down|deload) week|take it easy|go easy|ease off|back off|"
                   "deload")
    cap = w.see(r"\b(?:only|just|max(?:imum)?|at most|up to|shorten|shorter|cut|trim|short on time|fit)\b") or w.see(
        r"\bi(?:'ve| have)(?: got)? .{0,14}(?:min|hour|h\b)")
    past = bool(w.see(_PAST))
    if not (moving or swapping or skipping or off or trip or busy or easier or cap) and past:
        return None
    ranged = bool(w.see(r"\b(?:to|until|till|through|thru)\b|[a-z\d] ?- ?[a-z\d]"))
    days = say_days(w, today, ahead=True)
    weeks = api._plan()[1]
    wk = today - ONE * today.weekday()
    last = max(x["start"] for x in weeks) + 6 * ONE if weeks else today
    sport, _ = say_sport(w)
    inplan = lambda d: d <= last
    if moving or swapping:
        spots = [a for a, b, _ in days if a == b]
        if moving and not spots and not sport and not w.see(r"\b(?:long|hard|key|session|workout|training|today)\b"):
            return None
        if moving:
            if len(spots) >= 2:
                src, dst = spots[0], spots[1]
                if src > dst and src - 7 * ONE >= wk:
                    src -= 7 * ONE  # "move Monday's run to Friday", said on a Wednesday
                got = _say_target(w, weeks, src, sport, today)
            elif spots and not w.raw.lower()[:days[0][2]].rstrip().endswith((" to", " until", " till")) and not w.see(
                    r"\b(?:long|hard|key|intervals?)\b"):
                dst = spots[0] + ONE  # "postpone Friday's run": the day named is the one it leaves
                got = _say_target(w, weeks, spots[0], sport, today)
            else:
                dst = spots[0] if spots else today + ONE
                got = _say_target(w, weeks, None, sport, today)
            got = [s for s in got if s[0] != dst]
            if not got:
                return card("cal", "Nothing to move", need="I couldn't find a session like that in the plan.",
                            score=0.8)
            if any(s[1] == "Race" and s[0] == dst for x in weeks for s in x["sessions"]):
                return card("flag", "That's race day", need=f"There is a race on {_d(dst, today)}. Pick another day.")
            change = dict(edits=[dict(ref=s[5], date=dst.isoformat()) for s in got])
            return card("cal", f"Move {_names(got)} to {_d(dst, today)}", change, toast=f"Moved to {_d(dst, today)}",
                        chips=[dict(k="day", t=f"{_up(_d(got[0][0], today))} → {_d(dst, today)}")])
        if len(spots) >= 2:
            one, two = (_say_target(w, weeks, d, sport, today) for d in spots[:2])
            if not one and not two:
                return card("cal", "Nothing to swap", need="Neither day has a session.", score=0.8)
            edits = [dict(ref=s[5], date=spots[1].isoformat()) for s in one] + [
                dict(ref=s[5], date=spots[0].isoformat()) for s in two]
            a, b = _d(spots[0], today), _d(spots[1], today)
            say_ = lambda got: _names(got) if got else "nothing"
            return card("cal", f"Swap {a} and {b}", dict(edits=edits), toast="Days swapped",
                        sub=f"{_up(a)}: {say_(two)}. {_up(b)}: {say_(one)}.")
        return None
    if skipping:
        a, b = (days[0][0], days[0][1]) if days else (None, None)
        a = max(a, today) if a and b > a else a
        got = _say_target(w, weeks, a, sport, today, b)
        if not got:
            return card("cal", "Nothing to skip", need="I couldn't find a session like that in the plan.", score=0.8)
        when = _span(got[0][0], got[-1][0], today) if got[0][0] != got[-1][0] else _d(got[0][0], today)
        return card("folder", f"Skip {_names(got)}, {when}", dict(edits=[dict(ref=s[5], date=None) for s in got]),
                    sub="Set aside, not deleted: you can put it back from the plan.", toast="Skipped")
    m = w.see(rf"\b{_N} ?(?:h|hrs?|hours?)\b")
    span = next(((a, b) for a, b, _ in days if b > a), None)
    if (cap or easier or busy) and span and span[1] - span[0] == 6 * ONE and span[0].weekday() == 0:
        start, label = span[0].isoformat(), _span(*span, today)
        if m and cap:
            h = _nof(m[1])
            if not 0.5 <= h <= 40:
                return None
            return card("cal", f"At most {h:g} hours {label}",
                        dict(weeks=[dict(start=start, mode="Normal", budget_h=h)]),
                        sub="Drops the easiest sessions first and never the longest, then trims to fit.")
        return card("cal", f"An easier week, {label}", dict(weeks=[dict(start=start, mode="Busy")]),
                    sub="Every session about a third shorter. The hard ones stay in.")
    if easier and not days:
        nxt = wk + 7 * ONE if today.weekday() >= 5 else wk
        return card("cal", f"An easier week, {_span(nxt, nxt + 6 * ONE, today)}",
                    dict(weeks=[dict(start=nxt.isoformat(), mode="Busy")]),
                    sub="Every session about a third shorter. The hard ones stay in.", score=0.7)
    if off or trip or busy:
        if not days:
            days = [(today, today, 0)] if off else []
        if not days:
            return None
        if ranged and len(days) == 2 and days[1][0] >= days[0][0]:
            days = [(days[0][0], days[1][1], 0)]
        dates = [a + ONE * k for a, b, _ in days for k in range(min(61, (b - a).days + 1))]
        dates = [d for d in dates if d >= today]
        races = {s[0] for x in weeks for s in x["sessions"] if s[1] == "Race"}
        if dates and not set(dates) - races:
            return card("flag", "That's race day", need="A race stays where it is. Change it on the Races page.")
        dates = [d for d in dates if d not in races]
        if not dates:
            return None
        kind = "travel" if trip and re.match(r"trav|away|bus|trip|fly|abr",
                                             trip[0]) else "busy" if busy and not off else "off"
        when = _span(dates[0], dates[-1], today)
        title = (f"No training {when}" if len(dates) > 1 else f"Day off {when}")
        out = card("cal", title, dict(locks=[dict(date=d.isoformat(), kind=kind) for d in dates]),
                   toast=f"{len(dates)} day{'s' if len(dates) > 1 else ''} blocked",
                   chips=[dict(k="day", t=LOCK_KINDS[kind]),
                          dict(k="n", t=f"{len(dates)} day{'s' if len(dates) > 1 else ''}")],
                   sub="Sessions move to a free day that week, or drop out if there is none.")
        mondays = sorted({d - ONE * d.weekday() for d in dates})
        if trip and len(dates) >= 5:
            out["also"] = card("leaf", f"Keep it easy instead, {when}",
                               dict(weeks=[dict(start=d.isoformat(), mode="Holiday") for d in mondays]),
                               sub="Only the easy sessions stay, shorter. Good when you will have your shoes with you.",
                               score=0.6)
        return out
    a = say_amounts(w, sport)
    day = next((x for x, y, _ in days if x == y), None)
    if cap and a["dur"] and not a["km"]:
        got = [s for s in _say_target(w, weeks, day or today, sport, today) if s[1] != "Strength"]
        if not got:
            return card("cal", "Nothing to shorten", score=0.7,
                        need=f"There is no session {_d(day or today, today)}.")
        s = max(got, key=lambda s: s[2])
        mins = round(a["dur"] / 60)
        if s[2] <= a["dur"] * 1.02:
            return card("check", f"{sess_name(s)} already fits", score=0.8,
                        need=f"It is {_hm(s[2])}, inside the {_hm(a['dur'])} you have.")
        dur, tss = reshape(s, a["dur"])
        desc = f"Short on time: {dur / 60:.0f} min. Planned: {planned_text(s[4])}"
        return card("clock", f"Fit {sess_name(s)} into {_hm(a['dur'])}",
                    dict(edits=[dict(ref=s[5], dur_s=dur, tss=round(tss, 1), desc=desc)]),
                    sub=f"{_up(_d(s[0], today))}, instead of {_hm(s[2])}. A little harder, so most of the benefit "
                         "stays.",
                    do=["Do it", "fit_session", s[5], mins], toast="Session shortened")
    # a session of the athlete's own
    adding = verb(r"add|plan|schedule|book|put in|i want to|want to|i will|i'll|gonna|going to|let's")
    if not sport or not (a["km"] or a["dur"]) or past or not (adding or (day and day >= today)):
        return None
    day = day or today
    if not inplan(day):
        return card("cal", "That's past the end of the plan", need="Pick a day inside the plan.", score=0.7)
    about = not a["dur"]
    if about:
        a["dur"] = a["km"] * (a["pace"] or say_pace(api, sport))
        a["dur"] = max(300, round(a["dur"] / 300) * 300)
    word = {2: "Recovery", 3: "Easy", 5: "Steady", 7: "Tempo", 8: "Hard", 9: "Hard", 10: "All-out"}.get(a["rpe"] or 3)
    what = _IN_SPORT.get(sport, "session")
    desc = f"{word} {what}" + (f", {_far(sport, a['km'])}" if a["km"] else "") + "."
    note = w.note()
    desc += f" {note}." if note else ""
    e = dict(ref="", date=day.isoformat(), sport=sport, dur_s=a["dur"], desc=desc)
    if a["rpe"] and a["rpe"] >= 7:
        e["tss"] = round(estimate_tss(P, sport, a["dur"], 0, a["rpe"], None, None), 1)
    return card("plus", f"Add {word.lower()} {what} {_d(day, today)}", dict(edits=[e]), sport=sport,
                chips=[dict(k="dur", t=("about " if about else "") + _hm(a["dur"]))]
                + ([dict(k="dist", t=_far(sport, a["km"]))] if a["km"] else []),
                toast="Added to the plan", score=0.93 if adding else 0.75)


def say_pace(api, sport):
    """Seconds per km this athlete usually takes, for a planned distance with no time given."""
    rows = [r["dur_s"] / r["dist_km"] for r in api._workouts()[:200] if r["sport"] == sport and r["dist_km"]
            and r["dur_s"]]
    if len(rows) >= 3:
        return sorted(rows)[len(rows) // 2]
    return dict(Run=P["run_thr_pace"] * 1.25, Bike=3600 / 27, Swim=P["css"] * 11, Walk=660, Hike=840,
                Row=290).get(sport, 300)


def _say_checkin(api, text, today):
    """This morning's numbers and how it feels: "slept 7.5, hrv 62, legs sore"."""
    w = Words(text)
    if w.see(_ASKS):
        return None
    days = say_days(w, today, ahead=False)
    day = next((a for a, b, _ in days if a == b and a <= today and "night" not in w.raw.lower()), today)
    f, chips, firm = {}, [], 0
    put = lambda k, v, t: (f.__setitem__(k, v), chips.append(dict(k=k, t=t)))
    m = w.take(rf"\b(?:slept|sleep|asleep)(?: for| about| around| only| was|:)* ?{_D}(?: ?(?:h|hrs?|hours?))?(?: ?:? "
               rf"?(\d\d)(?: ?m(?:ins?)?)?)?\b") \
        or w.take(rf"\b{_D} ?(?:h|hrs?|hours?)(?: ?(\d\d) ?(?:m(?:ins?)?)?)?(?: of)? sleep\b")
    if m:
        h = _nof(m[1]) + int(m[2] or 0) / 60
        if 0 < h <= 16:
            put("sleep_h", f"{h:.1f}", f"Slept {_hm(h * 3600)}")
            firm += 1
    m = w.take(r"\bhrv(?: of| was| is| at|:)* ?(\d{1,3})\b")
    if m:
        put("hrv", m[1], f"HRV {m[1]}")
        firm += 1
    m = w.take(r"\b(?:resting (?:hr|heart ?rate|pulse)|rhr)(?: of| was| is| at|:)* ?(\d{2,3})\b")
    if m:
        put("rhr", m[1], f"Resting HR {m[1]}")
        firm += 1
    m = w.take(rf"\b(?:weigh(?:t|ed|s|ing)?|scales?)(?: in)?(?: of| was| is| at| says?| said|:)* ?{_D} ?(kg|kgs|"
               rf"kilos?|lbs?|pounds?)?\b")
    if m:
        v = _nof(m[1])
        if m[2]:  # in the other unit than the app is set to
            v = v * (1 if m[2][0] == "k" else 1 / LIN["weight"][0]) if not imp() else v * (
                LIN["weight"][0] if m[2][0] == "k" else 1)
        put("weight_kg", num(round(v, 1)), f"{num(round(v, 1))} {unit('weight')}")
        firm += 1
    strong = r"(?:very|really|super|so|extremely|totally|completely)"
    for k, good, bad in (
        ("soreness", r"fresh legs|legs (?:feel |are |feeling )?fresh|not sore|no soreness",
         r"sore|soreness|achy|stiff|legs (?:feel |are |feeling )?heavy|heavy legs|doms"),
        ("fatigue", r"well[ -]?rested|energi[sz]ed|energetic|full of energy|feel(?:ing)? (?:great|fresh|good)|"
                     "refreshed",
         r"tired|fatigued?|exhausted|knackered|drained|wiped out|shattered|sleepy|low energy|run down"),
        ("stress", r"no stress|not stressed|calm", r"stress(?:ed|ful)?|overloaded|anxious"),
        ("mood", r"(?:good|great) mood|happy|cheerful",
         r"(?:bad|low|terrible) mood|feeling (?:down|low)|unhappy|grumpy|fed up"),
    ):
        if w.take(rf"\b(?:{good})\b"):
            v, t = 1, {"soreness": "Fresh legs", "fatigue": "Rested", "stress": "Calm", "mood": "Good mood"}[k]
        else:
            m = w.take(rf"\b({strong} |a bit |slightly |a little |bit )?({bad})\b")
            if not m:
                continue
            lead = (m[1] or "").strip()
            v = 5 if lead and re.match(strong, lead) or m[2] in ("exhausted", "shattered",
                                                                 "wiped out") else 3 if lead else 4
            t = {"soreness": "Soreness", "fatigue": "Tiredness", "stress": "Stress", "mood": "Low mood"}[k] + f" {v}/5"
        put(k, str(v), t)
    if not f or not firm and w.see(_PAST):  # "ran 8k, legs sore" is a note on the run
        return None
    w.take(r"\b(?:check[ -]?in|legs|muscles|badly|well)\b")
    note = w.note()
    if note:
        put("notes", note, f"“{note}”")
    f["date"] = day.isoformat()
    return dict(kind="checkin", icon="heart", title="Check in for " + _d(day, today), chips=chips, form=f,
                do=["Save check-in", "save_checkin", f], open=["checkin", f, "Edit"], toast="Checked in",
                score=0.93 if firm else 0.62)


_AREAS = [("Ankle", r"ankles?"), ("Foot / plantar", r"foot|feet|plantar|heels?|arch(?:es)?|toes?"),
          ("Achilles / calf", r"achilles|cal(?:f|ves)"), ("Shin", r"shins?(?: splints)?"),
          ("IT band / outer knee", r"it ?band|itb|outer knee"), ("Knee", r"knees?"),
          ("Hip / groin", r"hips?|groin|glutes?"), ("Hamstring", r"hamstrings?|hammy|hammies"),
          ("Lower back", r"(?:lower )?back"), ("Shoulder", r"shoulders?"), ("Wrist / hand", r"wrists?|hands?|thumb")]


def _say_issue(api, text, today):
    """Something hurts, or the athlete is ill. It only opens the form: how bad it is has to be their call."""
    w = Words(text)
    if w.see(_ASKS):
        return None
    ill = w.see(r"\b(?:i'?m|i am|feeling|feel|got|have|caught|down with|been) (?:a |an |the |really |very |so |quite )*"
                r"(sick|ill|unwell|cold|flu|fever|covid|bug|virus|sore throat|poorly)\b") or w.see(r"^(sick|ill|flu|"
                                                                                                    "covid|fever)$")
    if ill:
        return dict(kind="issue", icon="shield", title="Report an illness",
                    chips=[dict(k="kind", t=ill[1].capitalize())],
                    sub="The plan backs off while you are ill and brings you back in steps.", do=None,
                    open=["issue", dict(kind="Illness", name=ill[1].capitalize() if ill[1] not in ("sick", "ill")
                                        else "",
                                        severity=2 if ill[1] == "cold" else 3), "Open the form"], score=0.86)
    pain = (r"hurts?|hurting|pain(?:s|ful)?|injur(?:y|ed)|niggles?|strain(?:ed)?|sprain(?:ed)?|pulled|twisted|"
            r"rolled|tweaked|tore|torn|sore|aches?|aching|tight")
    if not w.see(rf"\b(?:{pain})\b"):
        return None
    area = next((k for k, rx in _AREAS if w.see(rf"\b(?:{rx})\b")), None)
    if not area:
        return None
    side = w.see(r"\b(left|right|both)\b")
    words = [side[1].capitalize()] if side else []
    return dict(kind="issue", icon="shield", title=f"Report an injury: {' '.join([*words, area.lower()]).capitalize()}",
                chips=[], sub="The plan swaps what it stops you doing, then brings you back in steps.", do=None,
                open=["issue", dict(kind="Injury", area=area, side=words[0] if words else "", severity=2, notes=w.raw),
                      "Open the form"], score=0.55 if w.see(rf"\b(?:sore|tight|aches?|aching)\b") else 0.88)


_RACES = [  # what a race is called -> the preset it means, most specific first
    ("70.3 / half-distance triathlon", r"70\.3|half[ -]?(?:iron(?:man)?|distance)|middle distance"),
    ("Ironman / full-distance triathlon", r"iron ?man|full[ -]distance|140\.6"),
    ("Olympic triathlon", r"olympic(?: tri(?:athlon)?)?|standard distance tri(?:athlon)?"),
    ("Sprint triathlon", r"sprint(?: tri(?:athlon)?)?"), ("Standard duathlon", r"duathlon"),
    ("Backyard ultra", r"backyard(?: ultra)?"), ("100-mile ultra", r"100[ -]?mil(?:e|er)s?"),
    ("50-mile ultra", r"50[ -]?mil(?:e|er)s?"), ("100K ultra", r"100 ?k(?:m)?"), ("50K ultra", r"50 ?k(?:m)?|ultra"),
    ("Half marathon", r"half[ -]?marathon|half"), ("Marathon", r"marathon"), ("10K", r"10 ?k(?:m)?"),
    ("5K", r"5 ?k(?:m)?|parkrun"), ("Gran fondo (120 km)", r"gran ?fondo|sportive"), ("Century (100 mi)", r"century"),
    ("40K time trial", r"time trial"), ("Olympic triathlon", r"tri(?:athlon)?"),
]


def _say_race(api, text, today):
    """A race to add: "Berlin marathon on 26 sep, goal 3:30"."""
    w = Words(text)
    if w.see(_ASKS) or w.see(_PAST) or not w.see(
            r"\b(?:race|racing|races|signed up|sign up|entered|enter|registered|goal|target)\b|marathon|"
            r"tri(?:athlon)?\b|iron ?man|70\.3|fondo|duathlon|ultra|parkrun"):
        return None
    low = w.low
    if w.see(rf"\b{_HMS}\b|\b\d+ ?min") and not w.see(r"\b(?:goal|target|aim(?:ing)?|sub|under)\b"):
        return None  # a time that isn't a goal is a result: that is for the log
    goal = w.take(rf"\b(?:goal|target|aiming for|aim|sub|under)(?: of| is|-|:)* ?{_HMS}\b")
    days = [d for d in say_days(w, today, ahead=True) if d[0] == d[1] and d[0] >= today]
    preset = next((n for n, rx in _RACES if re.search(rf"\b(?:{rx})\b", low)), None)
    pr = re.search(r"\b([abc])[ -](?:race|priority)\b|\bpriority ([abc])\b", low)
    w.take(r"\b[abc][ -](?:race|priority)\b|\bpriority [abc]\b")
    if not days or not preset:
        if not w.see(r"\b(?:race|signed up|entered|registered)\b"):
            return None
        return dict(kind="race", icon="flag", title="Add a race", chips=[dict(k="p", t=preset)] if preset else [],
                    do=None,
                    need="" if preset and days else "Say which race and when: “Berlin marathon on 26 Sep, goal 3:30”.",
                    open=["race", dict(preset=preset, date=days[0][0].isoformat() if days else None), "Open the form"],
                    score=0.6)
    day = days[0][0]
    w.take(r"\b(?:i'm|i am|i|add|new|my|a|racing|race|races|signed up|sign up|entered|enter|registered|for|on|the|at|"
           r"do|doing)\b"
           r"(?: (?:for|the|a|on|my|race|racing|at))*:?")
    name = re.sub(r"^[^\w]+|(?<=: )$", "", w.note())
    name = re.sub(r"^(?:for|the|a|on|my|race|at|in)\s+|\s+(?:on|in|at|with|the)$", "", name.strip(),
                  flags=re.I) or preset
    name = preset if name.lower() == preset.lower() else " ".join(map(_up, name.split()))
    legs = [dict(sport=s, dist=leg_dist_ui(s, km), elev="0", time="") for s, km in PRESETS[preset][1]]
    first = pr and next(x for x in pr.groups() if x)
    top = any(r["priority"] == "A" and r["date"] >= today.isoformat() for r in api._races(forecast=False))
    f = dict(name=name, date=day.isoformat(), preset=preset, legs=legs,
             priority=(first or ("b" if top else "a")).upper(),
             start="08:00", temp=to_ui("temp", 18), t1="3:00", t2="2:00", result="", notes="", goal="")
    if goal:
        a, b, c = int(goal[1]), int(goal[2]), int(goal[3] or 0)
        long_ = sum(km / dict(Swim=3, Bike=30, Run=11).get(s, 12) for s, km in PRESETS[preset][1]) > 1
        f["goal"] = hms(a * 3600 + b * 60 + c if goal[3] or long_ else a * 60 + b)
    chips = [dict(k="p", t=preset), dict(k="day", t=f"{day:%a} {day.day} {day:%b %Y}"),
             dict(k="pr", t=f"Priority {f['priority']}")]
    if f["goal"]:
        chips.append(dict(k="goal", t=f"Goal {f['goal']}"))
    away = (day - today).days
    return dict(kind="race", icon="flag", title=f"Add {name}", chips=chips, sub=f"{away} days away." if away > 1
                else "",
                do=["Add race", "save_race", f], open=["race", f, "Edit details"], toast=f"{name} added", score=0.94)


_SETTINGS = [  # (profile key, words, value pattern)
    ("ftp", r"ftp", r"(\d{2,3})(?: ?w(?:atts)?)?"), ("css", r"css|swim threshold(?: pace)?", r"(\d:\d\d)"),
    ("run_thr_pace", r"(?:run )?threshold(?: pace)?|run threshold", r"(\d{1,2}:\d\d)"),
    ("lthr", r"lthr|threshold (?:hr|heart ?rate)|lactate threshold", r"(\d{3})(?: ?bpm)?"),
    ("max_hr", r"max(?:imum)? (?:hr|heart ?rate|pulse)", r"(\d{3})(?: ?bpm)?"),
    ("weekly_hours", r"weekly hours|hours (?:a|per) week|training hours", r"(\d{1,2}(?:\.\d)?)"),
    ("days_per_week", r"training days|days (?:a|per) week", r"([1-7])"), ("vo2max", r"vo2 ?max", r"(\d{2}(?:\.\d)?)"),
    ("age", r"age", r"(\d{2})"),
]


def _say_set(api, text, today):
    """A setting: "ftp 260", "max hr is 188", "dark mode", "use miles"."""
    w = Words(text)
    if w.see(_ASKS):
        return None
    m = w.see(r"^(?:switch to |use |turn on |go )?(dark|light|system)(?: mode| theme)?$")
    if m and (m[0] != m[1] or m[1] != "system"):
        return dict(kind="set", icon="moon", title=f"{m[1].capitalize()} theme", chips=[],
                    do=["Switch", "set_theme", m[1]],
                    toast="Theme changed", score=0.95)
    m = w.see(r"^(?:switch to |use |show |change to )?(miles|imperial|km|kms|kilomet(?:er|re)s|metric)(?: units)?$")
    if m:
        to = "imperial" if m[1] in ("miles", "imperial") else "metric"
        same = P["units"] == to
        return dict(kind="set", icon="gauge", title=f"Show "
            f"{'miles and pounds' if to == 'imperial' else 'kilometres and kilos'}",
                    chips=[], do=None if same else ["Switch", "set_value", "units", to], toast="Units changed",
                    need="That is what you use now." if same else "", score=0.9)
    for k, rx, val in _SETTINGS:
        m = w.see(rf"^(?:(?:set|change|update|new|my) )*(?:{rx})(?: is| to| =|=|:| now| at| of)* ?{val}(?:/\w+| w| "
                    "bpm)?[.!]?$") or (
            k in ("weekly_hours", "days_per_week", "age") and w.see(
                rf"^(?:(?:i|train|i'm|set) )*{val} (?:{rx}|years old)[.!]?$"))
        if not m:
            continue
        label, kind, _ = PROFILE_META[k]
        now = api._profile_value(k, kind)
        u = {"ftp": " W", "lthr": " bpm", "max_hr": " bpm",
             "weekly_hours": " h"}.get(k) or unit(kind) if kind != "int" else ""
        return dict(kind="set", icon="gauge", title=f"{label}: {now}{u} → {m[1]}{u}", chips=[],
                    sub="Zones, paces, predictions and old rides follow." if k == "ftp" else
                    "Zones, paces and predictions follow." if k in ("css", "run_thr_pace", "lthr", "max_hr") else "",
                    do=None if str(now) == m[1] else ["Change it", "set_value", k, m[1]],
                    toast=f"{label} is now {m[1]}{u}",
                    need="It already is." if str(now) == m[1] else "", score=0.97)
    return None


def _say_undo(api, text, today):
    w = Words(text)
    if not w.see(r"^(?:undo|take (?:that|it) back|revert)(?: (?:that|it|the last(?: change| one)?|last))?[.!]?$"):
        return None
    top = next(iter(api.history()["items"]), None)
    if not top:
        return dict(kind="set", icon="undo", title="Nothing to undo", chips=[], do=None, need="No recent changes.",
                    score=1)
    return dict(kind="set", icon="undo", title=f"Undo: {top['label']}", chips=[], do=["Undo", "undo", top["seq"]],
                toast="Undone", score=1)


def _say_done(api, text, today):
    """"done", "did it": today's session as it was planned."""
    w = Words(text)
    m = w.take(r"^(?:done|did it|did (?:today'?s?|the|my)(?: \w+)?(?: session| workout| run| ride| swim)?|finished|"
               r"completed)\b"
               r"(?: (?:as planned|today'?s?(?: \w+)?|it))*")
    if not m:
        return None
    sport, _ = say_sport(Words(text))
    a = say_amounts(w, sport)
    if a["km"] or a["dur"]:
        return None
    todo = not_done([s for x in api._plan()[1] for s in x["sessions"] if s[0] == today and s[1] not in ("Race", "Rest")
                     and (not sport or s[1] == sport)], api._workouts(), today)
    if not todo:
        return dict(kind="log", icon="check", title="Nothing left to tick off", chips=[], do=None, score=0.7,
                    need="Today has no open session. Say what you did instead: “ran 8k in 42 min”.")
    s = todo[0]
    sec = int(s[2])
    f = dict(date=today.isoformat(), sport=s[1], h=sec // 3600 or "", m=sec % 3600 // 60, s="", rpe=a["rpe"] or "",
             hr=a["hr"] or "", w=a["watts"] or "", dist="", notes=w.note(), indoor=False)
    chips = [dict(k="sport", t=s[1]), dict(k="dur", t=_hm(s[2]))]
    chips += [dict(k="rpe", t=f"Effort {a['rpe']}/10")] if a["rpe"] else []
    return dict(kind="log", icon="check", sport=s[1], title=f"{sess_name(s)}, done as planned", chips=chips, form=f,
                score=0.92,
                do=["Log it", "save_workout", f], open=["workout", f, "Edit details"], toast=f"{s[1]} logged")


# ---------------------------------------------------------------- what the numbers mean
# key: (words that ask for it, name, what it is in plain words, what moves it, [(up to, what that means)] or None, page)
TERMS = {
    "tss": (r"tss|training stress(?: score)?|training load|load", "Training load",
            "One number for how much a session took out of you: how long it was and how hard. An hour as hard as you "
            "could "
            "possibly hold is 100, and an easy hour is about 45.",
            "Longer sessions raise it steadily. Harder ones raise it fast, because intensity counts twice.", None,
            "log"),
    "ctl": (r"ctl|fitness|chronic(?: training)? load", "Fitness (CTL)",
            "Your average daily training load over about six weeks. It is what your body has got used to carrying.",
            "It climbs slowly with steady weeks and fades slowly without them. Three to seven points a week is a good "
            "climb.",
            None, "dashboard"),
    "atl": (r"atl|fatigue|acute(?: training)? load", "Fatigue (ATL)",
            "The same average over about one week, so it shows how tired recent training has made you.",
            "One big weekend sends it up. A few easy days bring it back down.", None, "dashboard"),
    "tsb": (r"tsb|form|training stress balance|freshness", "Form (TSB)",
            "Fitness minus fatigue. Below zero you are working hard and carrying it. Above zero you are fresh.",
            "Training pushes it down and rest lifts it. The plan aims to have it above zero on race morning.",
            [(-30, "Overreaching, back off"), (-10, "Productive training"), (5, "Neutral"), (25, "Fresh, race ready"),
             (999, "Very fresh, fitness is fading")], "dashboard"),
    "acwr": (r"acwr|load ratio|acute[ :-]*(?:to[ -])?chronic.*|week vs normal", "Load ratio",
             "This week's load against your normal week. 1.0 is a normal week for you.",
             "Sudden jumps raise it. Building by about a tenth a week keeps it in the normal range.",
             [(0.8, "Lighter than usual"), (1.35, "Normal range"), (1.6, "Climbing fast"),
              (99, "A sudden jump, ease off")],
             "coach"),
    "ftp": (r"ftp|functional threshold(?: power)?", "FTP",
            "The most power you could hold on a bike for about an hour. Your power zones and bike training load come "
            "from it.",
            "Threshold and sweet spot work raise it. Test it every six to eight weeks.", None, "zones"),
    "np": (r"np|normali[sz]ed power|weighted power", "Weighted power",
           "What a stop-and-go ride would have been if you had held one steady power. Surges cost more than the "
           "average shows.",
           "Hills, sprints and stop signs push it above your average power.", None, "log"),
    "if": (r"if|intensity(?: factor)?", "Intensity",
           "How hard a session was compared with your threshold. 1.0 is threshold and an easy ride is about 0.65.",
           "It follows the effort, not the length.", None, "log"),
    "css": (r"css|critical swim speed", "CSS",
            "Critical swim speed: about the fastest pace you could keep up for a 1500 m swim. Swim paces come from it.",
            "Sets at this pace with short rests raise it. The test is a 400 and a 200, all out.", None, "zones"),
    "thr": (r"threshold(?: pace)?|run threshold", "Threshold pace",
            "The pace you could race for about an hour. Every other run pace in the app is worked out from it.",
            "Threshold runs and steady weeks lower it. A recent race updates it best.", None, "zones"),
    "lthr": (r"lthr|(?:lactate )?threshold (?:hr|heart ?rate)|lactate threshold", "Threshold heart rate",
             "Your heart rate at the hardest effort you could hold for about an hour. Heart rate zones come from it.",
             "It barely changes with fitness. What changes is how fast you go at it.", None, "zones"),
    "rpe": (r"rpe|perceived (?:exertion|effort)|effort", "Effort (RPE)",
            "How hard it felt, from 1 to 10. 3 is chatty, 5 is short sentences, 7 is a few words, 10 is everything "
            "you had.",
            "It is worth a second of thought after each session: it catches bad days that pace and power miss.", None,
            "log"),
    "hrv": (r"hrv|heart ?rate variability", "HRV",
            "How much the time between heartbeats varies at rest. For most people a normal or higher value means "
            "recovered.",
            "Poor sleep, alcohol, illness, stress and hard training lower it. Only compare it with your own normal.",
            None,
            "wellness"),
    "rhr": (r"rhr|resting (?:hr|heart ?rate|pulse)", "Resting heart rate",
            "Your heart rate when you wake up. It drifts down over months of training.",
            "Seven or more beats above your normal is an early sign of illness, heat or too much training.", None,
            "wellness"),
    "readiness": (r"readiness(?: score)?|ready", "Readiness",
                  "How recovered you are this morning, from 0 to 100, measured against your own normal and nobody "
                  "else's.",
                  "Sleep, HRV, resting heart rate, how you feel and recent load all count.",
                  [(40, "Rest or very easy"), (60, "Keep it easy"), (80, "Train, watch the hard parts"),
                   (101, "Ready for anything")],
                  "wellness"),
    "zones": (r"zones?|z[1-6]|zone [1-6]|heart ?rate zones?|power zones?", "Training zones",
              "Bands of effort from very easy (Z1) to all out. Z2 is easy enough to talk in full sentences, and most "
              "of your "
              "training belongs there.", "They follow your thresholds, so a new test moves all of them.", None,
              "zones"),
    "decoupling": (r"(?:aerobic )?decoupling|cardiac drift|drift", "Aerobic decoupling",
                   "How much your heart rate crept up for the same pace between the first and second half.",
                   "Easy volume brings it down. Heat and too little to drink push it up.",
                   [(5, "Strong endurance at that effort"), (10, "Fair, more easy volume helps"),
                    (99, "Too hard or too long for now")],
                   "log"),
    "vo2max": (r"vo2 ?max|vo2", "VO2max",
               "The most oxygen your body can use, per kilo of body weight. It is the size of your engine.",
               "Short hard intervals raise it, and so does more easy volume over months.", None, "ranks"),
    "vdot": (r"vdot", "VDOT",
             "Your running level worked out from a race time instead of a lab. A 20 minute 5K is about 50.",
             "It goes up when you race faster.", None, "ranks"),
    "monotony": (r"monotony|training monotony", "Monotony",
                 "How alike your days are. High means every day is about the same, which wears you down more than "
                 "hard days with easy "
                 "days between them.", "Make hard days harder and easy days easier.",
                 [(1.5, "Good variety"), (2, "A bit samey"), (99, "Too samey, add a real rest day")], "coach"),
    "strain": (r"strain|training strain", "Strain",
               "The week's load multiplied by its monotony. It is highest when weeks are both big "
               "and samey.", "A rest day lowers it more than trimming every session does.", None, "coach"),
    "taper": (r"taper(?:ing)?", "Taper",
              "The last one to three weeks before a race. You train less so fatigue drops while fitness stays.",
              "Keep some short fast work in and cut the time.", None, "plan"),
    "base": (r"base(?: phase)?|build(?: phase)?|peak(?: phase)?|phases?", "Base, Build, Peak",
             "The three parts of a plan. Base builds endurance, Build adds hard work at threshold, and Peak practises "
             "race effort.",
             "Every few weeks there is a lighter recovery week, where the fitness from the hard ones settles in.",
             None, "plan"),
    "sweetspot": (r"sweet ?spot", "Sweet spot",
                  "Riding at 84 to 94% of FTP: hard enough to raise it, easy enough to do a lot of.",
                  "It builds FTP for less fatigue than threshold work.", None, "zones"),
    "tempo": (r"tempo", "Tempo", "Comfortably hard: you can say a few words but you would rather not. Between easy "
                                 "and threshold.",
              "It builds the ability to hold a strong pace for a long time.", None, "zones"),
    "strides": (r"strides?", "Strides", "Short, fast, relaxed runs of about 20 seconds with full rest between them.",
                "They keep your legs quick without tiring you.", None, "plan"),
    "brick": (r"bricks?", "Brick", "A run straight after a ride, to get your legs used to the change.",
              "Even 10 minutes of running off the bike counts.", None, "plan"),
    "polarised": (r"polari[sz]ed|80 ?/ ?20|intensity mix", "Easy and hard mix",
                  "About four fifths easy and one fifth hard. Endurance athletes improve most when easy days are "
                  "really easy.",
                  "Slow down on easy days. That is what makes the hard ones possible.", None, "coach"),
    "rank": (r"ranks?|tiers?|rank score|age[ -]grad(?:e|ed|ing)", "Ranks",
             "Your best time as a share of world class for your age and sex, from Iron up to Elite. It never compares "
             "you with other users.",
             "Any recording can set a best. If one is wrong (a short GPS track, a lift home), open it on Ranks and "
             "leave it out.", None, "ranks"),
    "recovery": (r"recovery(?: hours| time)?", "Recovery hours",
                 "How long until your recent sessions stop costing you. It counts down on its own.",
                 "Harder sessions add more, and the fitter you are the faster it clears.", None, "coach"),
    "carbs": (r"carbs per hour|carbs/h|g/h|carbohydrates?|carbs", "Carbs",
              "The fuel for anything harder than easy. Your body stores enough for about 90 minutes of hard effort.",
              "Past 75 to 90 minutes, eating on the move keeps you going.", None, "nutrition"),
}


def explain_term(api, key):
    """A number in plain words, with the athlete's own value and what it means for them."""
    t = TERMS.get(key)
    if not t:
        return None
    _, name, what, moves, bands, page = t
    series = api._series()
    now = series[-1] if series else None
    back = lambda i, k: series[-1 - k][i] if len(series) > k else None
    val = yours = trend = None
    if key in ("ctl", "atl", "tsb") and now:
        i = dict(ctl=1, atl=2, tsb=3)[key]
        val, was = now[i], back(i, 28)
        yours = f"{val:+.0f}" if key == "tsb" else f"{val:.0f}"
        if was is not None:
            trend = f"Four weeks ago it was {was:+.0f}." if key == "tsb" else f"Four weeks ago it was {was:.0f}."
        if key == "ctl" and len(series) > 60:
            hi = max(series, key=lambda x: x[1])
            trend = (trend or "") + f" Your highest is {hi[1]:.0f}, on {hi[0].day} {hi[0]:%b %Y}."
    elif key == "tss":
        rows = [r for r in api._workouts() if r["tss"] and r["date"] >= (dt.date.today() - 41 * ONE).isoformat()]
        if len(rows) >= 4:
            yours = f"{sum(r['tss'] for r in rows) / 6:.0f} a week"
            mid = sorted(r["tss"] for r in rows)[len(rows) // 2]
            trend = f"Averaged over six weeks. A typical session of yours is {mid:.0f}."
    elif key in ("acwr", "monotony", "strain"):
        st = load_state(api._workouts(), series, P, dt.date.today(),
                        before=load_history(api._workouts(), P, dt.date.today()))
        val = st[key]
        yours = None if val is None else {"strain": f"{val:.0f}", "acwr": f"{val:.2g}×"}.get(key, f"{val:.1f}")
    elif key in ("ftp", "css", "thr", "lthr"):
        yours = {"ftp": f"{P['ftp']:.0f} W", "css": fd("swim", P["css"]), "thr": fd("pace", P["run_thr_pace"]),
                 "lthr": f"{P['lthr']:.0f} bpm"}[key]
        if key == "ftp" and P["weight_kg"]:
            trend = f"That is {P['ftp'] / P['weight_kg']:.1f} W per kg."
    elif key in ("hrv", "rhr"):
        got = [r[key] for r in api._wellness()[:28] if r[key]]
        if got:
            yours = f"{got[0]:.0f}" + (" ms" if key == "hrv" else " bpm")
            if len(got) >= 7:
                lo, hi = sorted(got)[len(got) // 6], sorted(got)[-1 - len(got) // 6]
                trend = f"Most of your mornings this month were {lo:.0f} to {hi:.0f}."
    elif key == "readiness":
        val, _ = readiness(api._wellness(), series[-1][3], active_on(api._issues(), dt.date.today()))
        yours = None if val is None else f"{val}"
    elif key == "vo2max":
        v = api._vo2()
        yours = f"{v if isinstance(v, (int, float)) else P['vo2max']:.0f}" if v or P["vo2max"] else None
    elif key == "recovery":
        yours = f"{recovery_clock(api._workouts(), P, ctl=series[-1][1])['hours']:g} h"
    scale = None
    if bands and val is not None:
        i = next((i for i, (hi, _) in enumerate(bands) if val < hi), len(bands) - 1)
        scale = dict(at=i, labels=[b for _, b in bands])
    return dict(key=key, name=name, what=what, moves=moves, yours=yours, trend=trend, scale=scale, page=page)


def _say_explain(api, text, today):
    w = Words(text)
    m = w.see(r"^(?:what(?:'s| is| are| does)|explain|define|meaning of|how does|help with)(?: (?:a|an|the|my))? (.+?)"
              r"(?: mean| stand for| work| tell me)?\??$")
    q = m[1] if m else w.low.strip(" ?.")
    for k, t in TERMS.items():
        if re.fullmatch(rf"(?:{t[0]})", q):
            x = explain_term(api, k)
            return dict(kind="explain", icon="info", title=x["name"], chips=[], explain=x, do=None,
                        score=0.98 if m else 0.9)
    return None


# ---------------------------------------------------------------- questions about the athlete's own log
_METRIC = [  # (metric, words)
    ("count", r"how many (?:times|workouts|sessions|runs|rides|swims|walks|hikes|activities|days)|how often|number of"),
    ("kcal", r"calories|kcal|burn(?:t|ed)?"), ("tss", r"tss|training load|training stress|load"),
    ("sleep_h", r"sleep|slept"), ("hrv", r"hrv"), ("rhr", r"resting (?:hr|heart ?rate|pulse)|rhr"),
    ("weight_kg", r"weigh(?:t|ed)?"), ("avg_hr", r"(?:avg |average )?(?:hr|heart ?rate|pulse)"),
    ("avg_w", r"power|watts"), ("pace", r"pace|speed"),
    ("dist", r"how far|distance|mileage|kilomet(?:er|re)s?|kms?|miles|metres"),
    ("dur", r"how long|how much|hours|time|duration|volume|train(?:ed|ing)?"),
]
_BARS = lambda n: 1 if n <= 14 else 7 if n <= 126 else 30 if n <= 900 else 365


def _agg(metric, rows, sport):
    """(value, text) of a metric over workouts."""
    tot = lambda k: sum(r[k] or 0 for r in rows)
    if metric == "count":
        return len(rows), f"{len(rows)}"
    if metric == "kcal":
        return tot("kcal"), f"{tot('kcal'):,.0f} kcal"
    if metric == "tss":
        return tot("tss"), f"load {tot('tss'):,.0f}"
    if metric == "dist":
        km = tot("dist_km")
        d = km / (KM_MI if imp() else 1)
        far = f"{d:,.0f} {unit('dist')}" if d >= 1000 else f"{d:.1f} {unit('dist')}"
        return km, swim_dist_ui(km) if sport == "Swim" and km < 10 else far
    if metric in ("avg_hr", "avg_w"):
        got = [(r[metric], r["dur_s"] or 0) for r in rows if r[metric]]
        v = sum(a * b for a, b in got) / max(1, sum(b for _, b in got))
        return v, f"{v:.0f} {'bpm' if metric == 'avg_hr' else 'W'}" if got else "–"
    if metric == "pace":
        got = [r for r in rows if r["dist_km"] and r["dur_s"]]
        km, s = sum(r["dist_km"] for r in got), sum(r["dur_s"] for r in got)
        return (s / km if km else 0), event_pace(sport or "Bike", s, km) if km else "–"
    return tot("dur_s"), _hm(tot("dur_s"))


def _bars(a, b, today, value):
    """The span cut into days, weeks, months or years for a small chart: [{l, v}], oldest first."""
    step, out, d = _BARS((b - a).days + 1), [], a
    if step == 7:
        d -= ONE * d.weekday()
    elif step >= 30:
        d = d.replace(day=1) if step == 30 else d.replace(month=1, day=1)
    while d <= b and len(out) < 60:
        e = (d + ONE * step if step < 30 else _month_span(d.year, d.month)[1] + ONE if step == 30
             else dt.date(d.year + 1, 1, 1))
        lab = {30: f"{d:%b}", 365: str(d.year)}.get(step, f"{d.day} {d:%b}")
        if step == 1 and (b - a).days < 8:
            lab = f"{d:%a}"
        out.append(dict(l=lab, v=round(value(max(a, d), min(b, e - ONE)), 2)))
        d = e
    return out


def _say_ask(api, text, today):
    """A question about the log, the plan or the races, answered from the database."""
    w = Words(text)
    if not w.see(_ASKS):
        return None
    ans = lambda head, sub="", **k: dict(
        dict(kind="answer", icon="search", title=head, sub=sub, chips=[], do=None, score=0.9, rows=[], asks=[]), **k)
    rows, low = api._workouts(), w.low
    iso = lambda d: d.isoformat()
    sess = lambda s: dict(sport=s[1], title=sess_name(s), sub=f"{_up(_d(s[0], today))} · {_hm(s[2])}", ref=s[5],
                          date=iso(s[0]), go="plan")

    # the last time
    if w.see(r"when did i last|last time|how long (?:since|ago)|days since|when was my last|^(?:my )?last (?:run|ride|"
              "swim|walk|workout)"):
        sport, _ = say_sport(w)
        r = next((r for r in rows if not sport or r["sport"] == sport), None)
        what = _IN_SPORT.get(sport, "workout")
        if not r:
            return ans(f"No {what} logged yet", asks=[])
        d = dt.date.fromisoformat(r["date"])
        k = (today - d).days
        return ans("Today" if k == 0 else "Yesterday" if k == 1 else f"{k} days ago",
                   f"Your last {what}, {d:%A} {d.day} {d:%B}", rows=[r["id"]], sport=r["sport"])

    # how a week went
    if w.see(r"how (?:was|is|did|has|am i doing|are things)\b(?: (?:my|the|this|last|past))* week|week in review|"
             r"\brecap\b|\bsummary\b"):
        days = say_days(w, today, ahead=False)
        a = days[0][0] if days else today
        return week_recap(api, a - ONE * a.weekday(), today)

    # the readiness of the athlete
    if w.see(r"should i (?:train|run|ride|swim|rest|work ?out|go)|am i (?:ready|recovered|ok|overtrain\w*|tired)|how "
              "(?:am i|ready am i|"
             r"recovered)|why am i (?:so )?(?:tired|slow)|how do i look"):
        c = api.coach()
        a = c["advice"]
        r = c["readiness"]
        return ans(a["label"], ". ".join(_up(x) for x in a["reasons"][:3]) + ".",
                   chips=([dict(k="r", t=f"Readiness {r}")] if r is not None else [])
                   + [dict(k="f", t=f"Form {c['load']['tsb']:+.0f}"),
                      dict(k="h", t=f"Recovery {c['recovery']['hours']:g} h")],
                   go="coach", asks=["What's today?", "What is readiness?"], icon="gauge")

    if w.see(r"\beat\b|\bfuel(?:l?ing)?\b|calories (?:today|do i need)"):
        f = api.dashboard()["fuel"]
        return ans(f"{f['kcal']} kcal", "Today's target, with the training in it", icon="apple", go="nutrition",
                   chips=[dict(k=k, t=f"{f[k]} g {k}") for k in ("carbs", "protein", "fat")], asks=["What's today?"])

    races = [r for r in api._races(forecast=False) if r["date"] >= iso(today)]
    named = next((r for r in races if any(len(x) > 3 and x in low for x in r["name"].lower().split())), None)
    if w.see(r"\b(?:days|weeks|long|time) (?:to|until|till|left)\b|when(?:'s| is) (?:my |the )?(?:next )?(?:a |b |c "
              ")?(?:race|goal)|next race") or (
            named and w.see(r"^when|how (?:long|many)")):
        r = named or (races[0] if races else None)
        if not r:
            return ans("No race ahead", "Add one: “Berlin marathon on 26 Sep, goal 3:30”.", icon="flag")
        k = (dt.date.fromisoformat(r["date"]) - today).days
        return ans("Race day!" if k == 0 else f"{k} days",
                   f"to {r['name']}, {_d(dt.date.fromisoformat(r['date']), today)}",
                   icon="flag", race=r["id"], asks=["What's this week?", "How was last week?"])

    # what could I run
    if w.see(r"predict|estimate|how fast (?:could|can|would)|(?:what|which) (?:time|pace)|could i (?:run|race|ride|"
              "swim)|can i (?:run|race) a"):
        sport, _ = say_sport(w)
        a = say_amounts(w, sport)
        if a["km"]:
            sport = sport or "Run"
            r = api.estimate(dict(legs=[dict(sport=sport, dist=leg_dist_ui(sport, a["km"]))]))
            if r.get("ok") and r["total"]:
                pace = r["segs"][0]["pace"] if r["segs"] else ""
                return ans(r["total"], f"for {_far(sport, a['km'])} at today's fitness"
                           + (f", {pace}" if pace else ""), sport=sport,
                           chips=[dict(k="lo", t=f"Likely {r['lo']} to {r['hi']}")] + (
                               [dict(k="rank", t=r["rank"]["name"])] if r.get("rank") and r["rank"].get("name")
                               else []),
                           icon="flag", go="ranks", asks=["What is VDOT?", "What's my fastest 5K?"])

    # a personal best at a distance
    if w.see(r"fastest|quickest|\bpbs?\b|\bprs?\b|personal (?:best|record)|\bbest\b|\brecord\b"):
        w2 = Words(text)
        w2.take(r"\b(?:fastest|quickest|best)\b")
        sport, _ = say_sport(w2)
        a = say_amounts(w2, sport)
        km = a["km"] or (1.609344 if w2.see(r"\bmile\b") else None)
        if km:
            near_ = [(abs(k - km) / k, s, key, lab) for s, key, lab, k in RECORD_EVENTS if not sport or s == sport]
            gap, s, key, lab = min(near_)
            if gap < 0.03:
                e = api._bests().get(f"{s}:{key}")
                if not e:
                    return ans(f"No {lab} yet", "Log or record one and it counts. You can leave out any you don't trust.",
                               sport=s, icon="medal", go="ranks")
                d = dt.date.fromisoformat(e["date"]) if e.get("date") else None
                return ans(e["time"], f"Your best {lab}" + (f", {d.day} {d:%B %Y}" if d else ""), sport=s,
                           icon="medal", go="ranks",
                           chips=[dict(k="rank", t=f"{e['tier']} {e['div']}".strip())]
                           + ([dict(k="next", t=f"{e['to_next']} to the next rank")] if e.get("to_next") else []),
                           rows=[e["wid"]] if e.get("wid") else [], asks=[f"Predict my {lab}", "What is a rank?"])

    compare = bool(w.take(r"\b(?:compare[d]?|versus|vs)\b"))
    ahead = bool(w.see(
        r"^(?:what(?:'s| is| do i have| am i doing)?|next|show(?: me)?(?: the)? (?:plan|schedule)|today|tomorrow|this "
         "week|"
        r"[a-z]+day$|when(?:'s| is)(?: my| the)? next)\b")) and not w.see(
        r"\b(?:did|was|were|last|average|total|longest|have i|since|per)\b")
    keep = Words(text)  # say_days eats the words the metric needs ("this month"), so read the metric from a second copy
    days = say_days(w, today, ahead=ahead)

    # what is planned
    if ahead:
        plan = [s for x in api._plan()[1] for s in x["sessions"] if s[0] >= today and s[1] not in ("Rest",)]
        nxt = w.take(r"\bnext\b")
        if w.see(r"\b(?:rest|off) ?day\b|day off"):
            busy = {s[0] for s in plan if s[1] != "Mobility"}
            d = next((today + ONE * k for k in range(0, 60) if today + ONE * k not in busy), None)
            return ans(_up(_d(d, today)) if d else "None in sight", "Your next day without training",
                       icon="leaf") if d else None
        sport, _ = say_sport(w)
        if nxt and not days:
            got = [s for s in _say_target(w, api._plan()[1], None, sport, today)] or [s for s in plan
                if s[1] != "Race"][:1]
            if got:
                return ans(_up(_d(got[0][0], today)), " and ".join(sess_name(s) for s in got[:2]), icon="cal",
                           sess=[sess(s) for s in got[:4]], sport=got[0][1])
        if days or w.see(r"\b(?:plan|schedule|planned|today)\b"):
            a, b, _ = days[0] if days else (today, today + 6 * ONE, 0)
            got = [s for s in plan if a <= s[0] <= b and (not sport or s[1] == sport)]
            when = _span(a, b, today)
            if not got:
                return ans("Nothing planned", _up(when), icon="leaf", asks=["What's this week?"])
            hrs = sum(s[2] for s in got if s[1] != "Race")
            return ans(_names(got) if a == b else f"{len(got)} sessions, {_hm(hrs)}", _up(when), icon="cal", go="plan",
                       sess=[sess(s) for s in got[:14]], asks=["What's next week?", "When is my next long run?"])

    # my own settings by name
    m = keep.see(r"^(?:what(?:'s| is)|show(?: me)?) my (.+?)\??$")
    if m:
        for k, t in TERMS.items():
            if re.fullmatch(rf"(?:{t[0]})", m[1]):
                x = explain_term(api, k)
                return dict(kind="explain", icon="info", title=x["name"], chips=[], explain=x, do=None, score=0.97)

    # totals, averages, the longest and the biggest, over any stretch of time
    sport, _ = say_sport(w)
    top = keep.see(r"\b(longest|furthest|farthest|biggest|hardest)\b")
    metric = next((k for k, rx in _METRIC if keep.see(rf"\b(?:{rx})\b")), None)
    if metric == "dur" and keep.see(r"\bhow much (?:did|have|do) i (?:run|ran|ride|swim|swum|walk|bike|cycle)|how "
                                     "much (?:running|swimming)"):
        metric = "dist"
    if top and metric not in ("dist", "dur"):
        metric = "tss" if top[1] in ("hardest", "biggest") else "dist" if top[1] != "longest" or sport in ("Run",
            "Bike", "Swim") else "dur"
    if not metric and not top and not compare:
        return None
    metric = metric or "dur"
    first = dt.date.fromisoformat(rows[-1]["date"]) if rows else today
    if days and "since " in keep.low[max(0, days[0][2] - 6):days[0][2]]:
        days = [(days[0][0], today, -1)]
    if days:
        a, b = days[0][:2]
        named_ = f"since {a.day} {a:%B}" if days[0][2] < 0 else _span(a, b, today)
    elif top or keep.see(r"\b(?:ever|all[ -]time|in total|lifetime|altogether)\b"):
        a, b, named_ = first, today, "all time"
    elif metric in ("sleep_h", "hrv", "rhr", "weight_kg"):
        a, b, named_ = today - 6 * ONE, today, "the last 7 days"
    else:
        a, b, named_ = dt.date(today.year, 1, 1), today, str(today.year)
    b = max(a, min(b, today))
    if (b - a).days > 62:
        a = max(a, min(first, b))  # empty months before the first entry are not training that was missed
    if metric in ("sleep_h", "hrv", "rhr", "weight_kg"):
        well = [r for r in api._wellness() if r[metric]]
        mean = lambda x, y: (lambda g: sum(g) / len(g) if g
                             else 0)([r[metric] for r in well if iso(x) <= r["date"] <= iso(y)])
        v = mean(a, b)
        name = {"sleep_h": "sleep", "hrv": "HRV", "rhr": "resting heart rate", "weight_kg": "weight"}[metric]
        if not v:
            return ans("No check-ins there", _up(named_), icon="heart", go="wellness")
        show = lambda v: {"sleep_h": _hm(v * 3600), "hrv": f"{v:.0f} ms",
                          "rhr": f"{v:.0f} bpm"}.get(metric) or fd("weight", v)
        n = (b - a).days + 1
        was = mean(a - n * ONE, a - ONE)
        return ans(show(v), f"Average {name} {_when(named_)}", icon="heart", go="wellness",
                   bars=_bars(a, b, today, mean) if n > 2 else None,
                   chips=[dict(k="was", t=f"{show(was)} the {n} days before")] if was else [])
    inside = lambda x, y: [r for r in rows if iso(x) <= r["date"] <= iso(y) and (not sport or r["sport"] == sport)]
    if metric == "pace" and not sport:
        sport = "Run" if "Run" in P["sports"] else P["sports"][0]
    verb = _DID_SPORT.get(sport, "trained")
    if top:
        k = {"dist": "dist_km", "dur": "dur_s", "tss": "tss"}[metric]
        got = sorted((r for r in inside(a, b) if r[k]), key=lambda r: -r[k])[:5]
        if not got:
            return ans("Nothing there yet", _up(named_), icon="search")
        r = got[0]
        d = dt.date.fromisoformat(r["date"])
        head = (_far(r["sport"], r["dist_km"]) if metric == "dist" else
                f"Load {r['tss']:.0f}" if metric == "tss" else _hm(r["dur_s"]))
        return ans(head, f"Your {top[1]} {_IN_SPORT.get(r['sport'], 'session')}, {d.day} {d:%B %Y}", sport=r["sport"],
                   rows=[x["id"] for x in got], when=named_, asks=_asks(metric, sport, True))
    got = inside(a, b)
    v, head = _agg(metric, got, sport)
    word = {"dist": verb, "dur": verb, "count": _IN_SPORT.get(sport, "session") + ("" if len(got) == 1 else "s"),
            "tss": "of training load", "kcal": "burned", "avg_hr": "average heart rate", "avg_w": "average power",
            "pace": "average " + ("speed" if sport == "Bike" else "pace")}[metric]
    sub = f"{word} {_when(named_)}"
    chips = []
    if metric != "count" and got:
        chips.append(dict(k="n", t=f"{len(got)} {_IN_SPORT.get(sport, 'session')}{'' if len(got) == 1 else 's'}"))
    # against the same stretch before it, as far into it as we are now
    if len(days) >= 2 and compare:
        x, y = days[1][0], min(days[1][1], today)
        prev = (x, y, _span(days[1][0], days[1][1], today))
    elif named_ == "all time":
        prev = None
    else:
        n = (b - a).days
        if a.day == 1 and days and _month_span(a.year, a.month)[1] == days[0][1]:
            x = _month_span(*((a.year, a.month - 1) if a.month > 1 else (a.year - 1, 12)))
            prev = (x[0], x[1] if b == days[0][1] else min(x[1], x[0] + n * ONE),
                    f"{x[0]:%B}" + ("" if b == days[0][1] else " by this day"))
        elif (a.month, a.day) == (1, 1) and n > 40:
            whole = (b.month, b.day) == (12, 31)
            y = b.replace(year=b.year - 1) if (b.month, b.day) != (2, 29) else b - 366 * ONE
            prev = (a.replace(year=a.year - 1), y, f"{a.year - 1}" + ("" if whole else " by this day"))
        elif n == 0:
            prev = None
        elif a.weekday() == 0 and n < 7:
            prev = (a - 7 * ONE, b - 7 * ONE, "the week before")
        else:
            prev = (a - (n + 1) * ONE, a - ONE, f"the {n + 1} days before")
    if prev and prev[0] >= first - 6 * ONE:
        v0, h0 = _agg(metric, inside(prev[0], prev[1]), sport)
        if v0 and v:
            pct = (v / v0 - 1) * 100
            chips.append(dict(k="was", t=f"{h0} {prev[2] if 'before' in prev[2] else 'in ' + prev[2]}"
                              + (f", {pct:+.0f}%" if abs(pct) >= 1 and metric != "pace" else "")))
    show = (b - a).days >= 2 and metric in ("dist", "dur", "count", "tss", "kcal")
    k = {"dist": lambda r: (r["dist_km"] or 0) / (KM_MI if imp() else 1), "dur": lambda r: (r["dur_s"] or 0) / 3600,
         "count": lambda r: 1,
         "tss": lambda r: r["tss"] or 0, "kcal": lambda r: r["kcal"] or 0}.get(metric)
    return ans(head if got else "Nothing logged", sub, sport=sport, chips=chips, rows=[r["id"] for r in got[:5]],
               n=len(got), go="log",
               bars=_bars(a, b, today, lambda x, y: sum(k(r) for r in inside(x, y))) if show and got else None,
               asks=_asks(metric, sport, False))


def _asks(metric, sport, top):
    """The same question over other stretches, to tap."""
    did = {"Run": "run", "Bike": "ride", "Swim": "swim"}.get(sport)
    if top:
        what = f"My longest {_IN_SPORT.get(sport, 'workout')}"
        return [f"{what} this month", f"{what} this year", what]
    if metric == "dist":
        q = f"How far did I {did or 'go'}"
    elif metric == "count":
        q = f"How many {_IN_SPORT.get(sport, 'session')}s"
    elif metric in ("avg_hr", "avg_w", "pace"):
        q = "Average " + (f"{_IN_SPORT[sport]} " if sport else "") + dict(avg_hr="heart rate",
            avg_w="power").get(metric, "pace")
    else:
        q = dict(tss="Training load", kcal="Calories").get(metric, f"How long did I {did or 'train'}")
    return [f"{q} {x}" for x in ("this week", "this month", "last month", "this year")]


def week_recap(api, mon, today):
    """A finished (or running) week in a handful of facts, each one from the log."""
    sun = min(mon + 6 * ONE, today)
    iso = lambda d: d.isoformat()
    rows = api._workouts()
    got = [r for r in rows if iso(mon) <= r["date"] <= iso(sun)]
    before = [r for r in rows if iso(mon - 28 * ONE) <= r["date"] < iso(mon)]
    hours = sum(r["dur_s"] or 0 for r in got) / 3600
    wk = next((x for x in api._plan()[1] if x["start"] == mon), None)
    due = [s for s in wk["sessions"] if s[1] not in ("Race", "Rest", "Mobility") and s[0] <= sun] if wk else []
    planned = sum(s[2] for s in due) / 3600
    facts, name = [], _span(mon, mon + 6 * ONE, today)
    if planned and mon >= dt.date.fromisoformat(P["plan_start"]) - 6 * ONE:
        facts.append(dict(icon="cal", t=f"{hours / planned:.0%} of the {_hm(planned * 3600)} planned so far"
                          if sun < mon + 6 * ONE
                          else f"{hours / planned:.0%} of the {_hm(planned * 3600)} planned"))
    if before and hours and sun == mon + 6 * ONE:
        usual = sum(r["dur_s"] or 0 for r in before) / 4
        pct = hours * 3600 / usual - 1 if usual else 0
        facts.append(dict(icon="pulse", t="About a normal week for you" if abs(pct) < 0.1 else
                          f"{abs(pct):.0%} {'more' if pct > 0 else 'less'} than your last four weeks"))
    if got:
        r = max(got, key=lambda r: r["dur_s"] or 0)
        far = f", {_far(r['sport'], r['dist_km'])}" if r["dist_km"] else ""
        facts.append(dict(icon="flag", t=f"Longest: {_hm(r['dur_s'])} {_IN_SPORT.get(r['sport'], 'session')}{far}",
                          wid=r["id"]))
    pbs = [e for e in api._bests().values() if e.get("date") and iso(mon) <= e["date"] <= iso(sun)]
    for e in pbs[:2]:
        facts.append(dict(icon="medal", t=f"New best {e['label']}: {e['time']}", wid=e.get("wid") or 0))
    nights = [r["sleep_h"] for r in api._wellness() if r["sleep_h"] and iso(mon) <= r["date"] <= iso(sun)]
    if len(nights) >= 3:
        facts.append(dict(icon="moon", t=f"{_hm(sum(nights) / len(nights) * 3600)} of sleep a night"))
    series = {x[0]: x for x in api._series()}
    a, b = series.get(mon - ONE), series.get(sun)
    if a and b:
        facts.append(dict(icon="trend", t=f"Fitness {a[1]:.0f} → {b[1]:.0f}"))
    nxt = next((x for x in api._plan()[1] if x["start"] == mon + 7 * ONE), None)
    key = next((s for s in nxt["sessions"] if is_hard(s)), None) if nxt else None
    by = {}
    for r in got:
        by[r["sport"]] = by.get(r["sport"], 0) + (r["dur_s"] or 0)
    return dict(kind="answer", icon="cal", title=_hm(hours * 3600) if got else "No training logged", chips=[], do=None,
                score=0.95,
                sub=f"{len(got)} session{'' if len(got) == 1 else 's'}, {name}", rows=[], go="log", facts=facts,
                recap=iso(mon),
                split=[dict(sport=s, s=round(v)) for s, v in sorted(by.items(), key=lambda x: -x[1])],
                bars=_bars(mon, mon + 6 * ONE, today, lambda x,
                           y: sum((r["dur_s"] or 0) / 3600 for r in got if iso(x) <= r["date"] <= iso(y))),
                next=f"Next week's key session: {sess_name(key)}, {key[0]:%A}." if key else "",
                asks=["How was last week?", "What's next week?"])


SAY_READERS = (_say_undo, _say_set, _say_explain, _say_done, _say_race, _say_plan, _say_checkin, _say_issue, _say_log,
               _say_ask)


class Api:
    """Every public method is callable from JS as window.pywebview.api.<name>(...)."""

    def __init__(self, db_path=DB_PATH):
        self._est_seen = {}  # workout id -> the inputs its power estimate was last worked out from
        self._path = db_path
        self._lock = threading.RLock()
        self._anchor_key = None
        self._wx = None  # latest forecast (Open-Meteo hourly, last ~3 months + next 10 days), handed over by the UI
        self._hub = None
        self._drive_gen, self._drive_access, self._drive_wait = None, "", False
        self._drive_asked, self._drive_wanted = None, set()  # the login under way; hubs that would like to join
        self._drive_busy, self._drive_http = threading.Lock(), drive_http
        self._window = None
        self._backup = backup_db(db_path) if db_path != ":memory:" else None
        self._db = open_db(db_path)
        with self._lock:
            load_profile(self._db)
            # power rides follow FTP wherever it changes; rides scored before that rule get caught up once
            if not kv_get(self._db, "power_rescored"):
                self._rescore_power("Re-scored rides to your FTP")
                self._db.execute("INSERT OR REPLACE INTO kv VALUES('power_rescored', '1')")
                self._db.commit()
            self._estimate_rides()
            if not kv_get(self._db, "recorded_rescored"):
                self._rescore_recorded()
                self._db.execute("INSERT OR REPLACE INTO kv VALUES('recorded_rescored', '1')")
                self._db.commit()

    # ---- internals
    def _workouts(self):
        rows = self._db.execute("SELECT * FROM workouts ORDER BY date DESC, id DESC").fetchall()
        key = (
            tuple((w["id"], w["date"], w["dur_s"], w["dist_km"], w["sport"], w["avg_w"]) for w in rows),
            P["recent_race_km"],
            tuple(P["pr_skip"]),
            dt.date.today(),
        )
        if key != self._anchor_key:  # predictions read the run anchor, so it has to follow the log
            self._anchor_key = key
            found = {(s, k): _kept(P, f"{s}:{k}", hits)
                     for (s, k), hits in _efforts(rows, self._races(forecast=False), P)[0].items()}
            _RUN_ANCHORS[:] = best_run_anchors(found)
            _CURVE[0], _RUN_WEEK[0] = endurance_curve(_RUN_ANCHORS), run_week_km(rows)
            _ANCHOR_WHEN.clear()
            for (sport, key), hits in found.items():
                for h in hits if sport == "Run" else ():
                    if h[1]:
                        _ANCHOR_WHEN[(next(e[3] for e in RECORD_EVENTS if e[:2] == (sport, key)), h[0])] = (h[1], h[2])
            _ANCHOR_CTL.clear()
            _ANCHOR_TSB.clear()
            for k, (c, t) in anchor_ctls(found, rows, P).items():
                _ANCHOR_CTL[k], _ANCHOR_TSB[k] = c, t
            _FTP_FLOOR[0] = recent_ftp_floor(rows)
        return rows

    def _wellness(self):
        return self._db.execute("SELECT * FROM wellness ORDER BY date DESC").fetchall()

    def _issues(self):
        rows = [issue_from_row(r) for r in self._db.execute("SELECT * FROM issues ORDER BY start DESC, id DESC")]
        return [dict(i, effect=issue_effect(i)) for i in rows]

    def _gear(self):
        return [gear_from_row(r) for r in self._db.execute("SELECT * FROM gear ORDER BY active DESC, name")]

    def _gear_totals(self):
        """dist_km/dur_s accrued per gear item, summed straight off the workout log."""
        rows = self._db.execute(
            "SELECT gear_id, SUM(dist_km) dist_km, SUM(dur_s) dur_s FROM workouts "
            "WHERE gear_id IS NOT NULL GROUP BY gear_id"
        )
        return {r["gear_id"]: (r["dist_km"] or 0, r["dur_s"] or 0) for r in rows}

    def _default_gear_id(self, sport):
        return next((g["id"] for g in self._gear() if g["active"] and g["is_default"] and sport in g["sports"]), None)

    def _resolve_gear_id(self, sport, raw):
        """"" (no override) follows the default for the sport; "none" opts out of auto-assignment entirely."""
        if raw in (None, ""):
            return self._default_gear_id(sport)
        if raw == "none":
            return None
        try:
            return int(raw)
        except (TypeError, ValueError):
            return self._default_gear_id(sport)

    def _races(self, forecast=True):
        rs = [race_from_row(r) for r in self._db.execute("SELECT * FROM races ORDER BY date, id")]
        for r in (
            rs if forecast and self._wx else []
        ):  # the forecast replaces the typed-in temperature once it covers race day
            start = at(dt.date.fromisoformat(r["date"]), r["start"])
            w = wx_during(self._wx, start, start + dt.timedelta(seconds=min(r["goal_s"] or 10800, 21600)))
            if w and w["dew"] is not None:
                r.update(temp_c=w["temp_max"], dew_c=w["dew"], wx=w)
        return rs

    def _series(self):
        return load_series(self._workouts(), P)

    def _scheduled(self):
        return [sched_from_row(r) for r in self._db.execute("SELECT * FROM scheduled ORDER BY date, time")]

    def _edits(self):
        return [dict(r) for r in self._db.execute("SELECT * FROM plan_edits ORDER BY id")]

    def _goals(self):
        return [dict(r) for r in self._db.execute("SELECT * FROM goals ORDER BY id")]

    def _goal_now(self, g, rows, series):
        k = g["kind"]
        if k in GOAL_SPORT:
            return float(P[k])
        if k == "volume":
            cut = (dt.date.today() - dt.timedelta(days=28)).isoformat()
            return sum(w["dur_s"] or 0 for w in rows if w["date"] >= cut) / 3600 / 4
        race = dict(legs=[dict(sport=g["sport"], km=g["dist_km"], elev=0.0)], temp_c=15.0)
        return predict(P, race, series[-1][1])["total"]

    @_locked
    def goals(self):
        rows, series, today = self._workouts(), self._series(), dt.date.today()
        out = []
        for g in self._goals():
            cur = self._goal_now(g, rows, series)
            out.append(
                dict(
                    goal_progress(g, cur, today),
                    uid=g["uid"],
                    building=g["uid"] in goal_uids(P),
                    title=f"{goal_title(g)} {goal_fmt(g, g['target'])}",
                    now=goal_fmt(g, cur),
                    start=goal_fmt(g, g["start_val"]),
                    by_date=g["by_date"],
                    note_text=g["note"],
                )
            )
        return dict(ok=True, items=out)

    @_locked
    def save_goal(self, f):
        try:
            kind = f.get("kind")
            sport, km = f.get("sport") or GOAL_SPORT.get(kind), None
            raw = str(f.get("target", "")).strip()
            if kind == "ftp":
                target = float(raw)
                ok = 50 <= target <= 600
            elif kind == "volume":
                target = float(raw)
                ok = 1 <= target <= 40
            elif kind in ("run_thr_pace", "css"):
                target = from_ui("pace" if kind == "run_thr_pace" else "swim", raw)
                ok = target and (120 <= target <= 900 if kind == "run_thr_pace" else 40 <= target <= 300)
            elif kind == "time":
                km, target = from_ui("dist", f.get("dist")), parse_clock(raw)
                ok = sport in ("Run", "Bike") and km and 0.4 <= km <= 500 and target and 60 <= target <= 86400
            else:
                ok = False
            by = f.get("by_date") or None
            if by and dt.date.fromisoformat(by) < dt.date.today():
                ok = False
        except (ValueError, TypeError, ZeroDivisionError):
            ok = False
        if not ok or kind not in GOAL_KINDS:
            return dict(ok=False, error="Check the target: a sensible value, and a date that hasn't passed")
        g = dict(kind=kind, sport=sport if kind == "time" else GOAL_SPORT.get(kind), dist_km=km, target=target)
        start = self._goal_now(g, self._workouts(), self._series())
        if start is None:
            return dict(ok=False, error="That can't be modelled yet, so there is nothing to measure progress from")
        uid = uuid.uuid4().hex
        self._db.execute(
            "INSERT INTO goals(uid, kind, sport, dist_km, target, start_val, start_date, by_date, note) "
            "VALUES(?,?,?,?,?,?,?,?,?)",
            (uid, kind, g["sport"], km, target, start, dt.date.today().isoformat(), by, (f.get("note") or "")[:200]),
        )
        self._db.commit()
        return dict(ok=True, uid=uid, undo=self._remember("goals", [], [uid]))

    @_locked
    def delete_goal(self, uid):
        was = uid in goal_uids(P)
        out = self._take("goals", "uid", [uid], profile={"plan_goal": P.get("plan_goal") or ""} if was else None)
        if was:
            P["plan_goal"] = ",".join(u for u in goal_uids(P) if u != uid)
            self._save()
        return out

    def _locks(self):
        return [dict(r) for r in self._db.execute("SELECT * FROM day_locks ORDER BY date, id")]

    def _weeks_cfg(self):
        return [dict(r) for r in self._db.execute("SELECT * FROM plan_weeks ORDER BY start")]

    def _plan(self, series=None, p=None, **over):
        """The plan as it stands. `over` swaps in hypothetical races, scheduled, edits or locks (see what_if). A screen
        asks for it several times over, so the real one is built once and kept until something it reads changes."""
        series = series or self._series()
        if p is None and not over:
            # total_changes, not the sync rev: rows a phone receives from a PC are written without stamping a new one
            key = (self._db.total_changes, dt.date.today(), json.dumps(P, default=str), id(self._wx), series[-1][1])
            if getattr(self, "_plan_key", None) != key:
                self._plan_now = self._make_plan(series, P)
                self._plan_key = key
            return self._plan_now
        return self._make_plan(series, p or P, **over)

    def _make_plan(self, series, p, **over):
        kw = dict(
            races=self._races(),
            issues=self._issues(),
            scheduled=self._scheduled(),
            edits=self._edits(),
            locks=self._locks(),
            weeks_cfg=self._weeks_cfg(),
        )
        kw.update(over)
        gs = sorted({g["sport"] or GOAL_SPORT.get(g["kind"]) for g in self._goals()} - {None})
        pp = dict(p, goal_sports=gs)
        gl = self._plan_goals()
        if gl:
            def goal_target(g):
                sport = g["sport"] or GOAL_SPORT.get(g["kind"])
                dist = f"{leg_dist_ui(sport, g['dist_km'])} {'km' if not imp() else 'mi'}" if g["dist_km"] else ""
                return dict(kind=g["kind"], sport=sport, end=g["by_date"] or "", target=g["target"], uid=g["uid"],
                            fmt_dist=dist)

            gts = [goal_target(g) for g in gl]
            main = max(gts, key=lambda t: t["end"])  # the latest date closes the block (no dates: the first goal)
            sports = sorted({t["sport"] for t in gts if t["sport"]})
            # a goal you are not building toward must not ride along, so only these goals' sports are leaned on
            pp.update(goal_target=main, goal_extra=[t for t in gts if t is not main], goal_boost=1.6,
                      goal_sports=sports or gs)
            vols = [float(g["target"]) for g in gl if g["kind"] == "volume"]
            if vols:  # a weekly-hours goal is the top of the ramp
                pp["peak_hours"] = max(*vols, float(pp["weekly_hours"]))
        cut = (dt.date.today() - dt.timedelta(days=56)).isoformat()
        hist = {}
        for r in self._workouts():
            if r["date"] >= cut and r["dur_s"]:
                hist[r["sport"]] = max(hist.get(r["sport"], 0), r["dur_s"])
        pp["long_hist"] = hist
        races, info = kw.pop("races"), kw.pop("adapt_info", None)
        if pp.get("auto_adapt", True):
            base = build_plan(pp, races, ctl=series[-1][1], **dict(kw, orphans=None, shelved=None))[1]
            pp["held"] = held_steps(base, self._workouts(), dt.date.today(),
                                    dt.date.fromisoformat(pp["plan_start"]))
            ad = adapt_for(base, self._workouts(), dt.date.today(), kw["issues"], kw["weeks_cfg"])
            if ad:
                pp["adapt"] = ad
                if info is not None:
                    info.update(ad)
        return build_plan(pp, races, ctl=series[-1][1], **kw)

    def _plan_goals(self):
        """The goals the plan builds toward, in the order they were added, while they still can (a date that has
        passed no longer anchors a plan)."""
        have = {g["uid"]: g for g in self._goals()}
        today = dt.date.today().isoformat()
        return [g for g in map(have.get, goal_uids(P)) if g and (not g["by_date"] or g["by_date"] >= today)]

    def _projection(self, target, weeks, series, until=None):
        """CTL/ATL from today to the target's race morning (or `until`'s, for the campaign), following the plan."""
        today = dt.date.today()
        if not target:
            return []
        end = (until or dt.date.fromisoformat(target["date"])) - ONE  # race morning: exclude the race's own TSS
        planned = {}
        for w in weeks:
            for s in w["sessions"]:
                if s[0] > today:
                    planned[s[0]] = planned.get(s[0], 0) + s[3]
        return pmc(planned, today + ONE, end, series[-1][1], series[-1][2]) if end > today else []

    def _save(self):
        note_thresholds(P)
        save_profile(self._db)

    def _sports(self):
        return [s for s in ALL_SPORTS if s in P["sports"]] or ["Run"]

    @staticmethod
    def _est_note(w):
        """How the estimated power was arrived at, for the workout detail."""
        e = w["est_w"] and ride_power(P, w)
        if not e:
            return ""
        pr = e["parts"]
        split = ", ".join(f"{n} {pr[k]} W" for k, n in (("aero", "air"), ("roll", "rolling"), ("climb", "climbing"))
                          if pr[k] > 0)
        return (f"Estimated from the {e['basis']}: {split}. Air {e['rho']} kg/m³"
                + (f", wind {e['wind_kmh']} km/h" if e["wind_kmh"] else "")
                + f". CdA {P['cda']}, Crr {P['crr']}, {P['weight_kg'] + P['bike_kg']:.0f} kg with bike.")

    def _wrow(self, w):
        d, dur, s = w["dist_km"] or 0, w["dur_s"] or 0, w["sport"]
        if d and s == "Swim":
            dist, pace = swim_dist_ui(d), fd("swim", dur / (d * 10))
        elif d:
            dist = fd("dist", d)
            pace = fd("pace", dur / d) if s in ("Run", "Hike", "Walk") else speed_ui(d / (dur / 3600)) if dur else ""
        else:
            dist = pace = ""
        h, r = divmod(int(round(dur)), 3600)
        cond, adj = ("Indoors", "") if w["indoor"] else ("", "")
        if w["wx_temp"] is not None and not w["indoor"]:
            cond = fd("temp", w["wx_temp"]) + (f" · dew {fd('temp', w['wx_dew'])}" if w["wx_dew"] is not None else "")
            pct = heat_slowdown(w["wx_temp"], w["wx_dew"])[0] if w["wx_dew"] is not None else 0
            if d and dur and s in ("Run", "Hike", "Walk") and pct >= 1:
                adj = fd("pace", dur / d / (1 + pct / 100))  # what the effort is worth in cool weather
        splits = json.loads(w["splits"]) if w["splits"] else None
        if splits:
            for sp in splits:
                sp["pace"] = (
                    fd("swim", sp["dur_s"] / (sp["dist_m"] / 100))
                    if s == "Swim"
                    else fd("pace", sp["dur_s"] / (sp["dist_m"] / 1000))
                )
        return dict(
            id=w["id"],
            date=w["date"],
            at=(w["start"] or "")[11:16],
            nice=_nice_date(dt.date.fromisoformat(w["date"])),
            sport=s,
            cond=cond,
            adj=adj,
            dur=hms(dur),
            dist=dist,
            pace=pace,
            hr=_f(w["avg_hr"]),
            w=_f(w["avg_w"]),
            np=_f(w["np_w"]) if w["np_w"] and w["avg_w"] and w["np_w"] > w["avg_w"] * 1.02 else "",
            bands=json.loads(w["bands"]) if w["bands"] else None,
            est_w=_f(w["est_w"]),
            est_note=self._est_note(w),
            rpe=_f(w["rpe"]),
            tss=_f(w["tss"]),
            kcal=_f(w["kcal"]),
            notes=w["notes"] or "",
            splits=splits,
            has_track=bool(w["track"]),
            edit=dict(
                date=w["date"],
                sport=s,
                h=h,
                m=r // 60,
                s=r % 60,
                dist=leg_dist_ui(s, d) if d else "",
                rpe=_f(w["rpe"]),
                hr=_f(w["avg_hr"]),
                w=_f(w["avg_w"]),
                notes=w["notes"] or "",
                indoor=bool(w["indoor"]),
                gear_id=w["gear_id"] or "",
            ),
        )

    def _parse_workout(self, f):
        sport = f.get("sport") or "Run"
        date = dt.date.fromisoformat(f.get("date") or "").isoformat()
        dur = float(f.get("h") or 0) * 3600 + float(f.get("m") or 0) * 60 + float(f.get("s") or 0)
        if dur <= 0:
            raise ValueError("Enter a duration")
        dist = leg_dist_from(sport, f.get("dist") or 0)
        g = lambda k: float(f[k]) if str(f.get(k) or "").strip() else None
        rpe, hr, w = g("rpe"), g("hr"), g("w")
        tss, np_w, bands = self._measure(date, sport, dur, dist, rpe, hr, w)
        kcal = estimate_kcal(P, sport, dur, dist, w, tss)
        return (date, sport, dur, dist, rpe, hr, w, tss, kcal, (f.get("notes") or "").strip()), np_w, bands

    def _planned_match(self, date, sport, dur):
        """The work in the planned session this workout looks like: same day, same sport, about the length. None when
        there is none, or when the plan had only easy running or riding that day."""
        d, best = dt.date.fromisoformat(date), None
        if not dur or abs((dt.date.today() - d).days) > 21:
            return None
        for w in self._plan()[1]:
            if not w["start"] <= d < w["start"] + 7 * ONE:
                continue
            for s in w["sessions"]:
                k = w["work"].get(s[5])
                same = SPORT_FAMILY.get(s[1], s[1]) == SPORT_FAMILY.get(sport, sport)
                if k and s[0] == d and same and k["text"][:16] in s[4] and 0.7 <= dur / max(1, s[2]) <= 1.4:
                    gap = abs(dur - s[2])
                    best = (gap, k) if best is None or gap < best[0] else best
        return best and best[1]

    def _measure(self, date, sport, dur, dist, rpe=None, hr=None, w=None, track=None, np_w=None, work_s=None):
        """(TSS, normalised power, time in each band as JSON) of a workout about to be stored. A recording says it all.
        Without one, the planned session it matches says how much of it was hard: an average cannot, and "done as
        planned" is how most sessions get logged. `work_s` is the interval timer's own count of time in the reps."""
        tss, np_w = score_workout(P, sport, dur, dist, rpe, hr, w, track, np_w)
        bands = track_bands(P, sport, track) if track else None
        if not bands and sport not in ("Strength", "Mobility", "Rest") and not (rpe and rpe <= 3):
            k = dict(min=work_s / 60, r=1.0) if work_s else self._planned_match(date, sport, dur)
            if k:
                lo, hi = BAND_EDGE.get(sport, (0.76, 0.86))
                work, i = min(dur, k["min"] * 60), 2 if k["r"] >= hi else 1 if k["r"] >= lo else 0
                bands = [round(dur - work), 0, 0]
                bands[i] += round(work)
                if sport in ("Bike", "Brick") and w and not np_w and P["ftp"] and work < dur:
                    easy = max(0.35, (w / P["ftp"] * dur - k["r"] * work) / (dur - work))
                    np_w = P["ftp"] * ((work * k["r"] ** 4 + (dur - work) * easy**4) / dur) ** 0.25
                    np_w = w * min(1.15, max(1.0, np_w / w))  # the usual spread for intervals, never a wild guess
                    tss = estimate_tss(P, sport, dur, dist, rpe, hr, np_w)
        return tss, np_w and round(np_w, 1), json.dumps(bands) if bands else None

    def _race_form(self, r, series, target, weeks):
        """Fitness and form on race morning: the plan's projection for the race it builds to, today's for any other.
        Every predicted finish goes through this, so a race shows one time wherever it appears."""
        if target and target["id"] == r["id"] and r["date"] >= dt.date.today().isoformat():
            proj = self._projection(target, weeks, series)
            if proj:
                return proj[-1][1], proj[-1][3]
        return series[-1][1], series[-1][3]

    def _race_summary(self, r, ctl, tsb, target_id):
        today = dt.date.today()
        d = dt.date.fromisoformat(r["date"])
        pr = predict(P, r, ctl, tsb)
        return dict(
            id=r["id"],
            name=r["name"],
            date=r["date"],
            nice=f"{d:%a, %b} {d.day}, {d.year}",
            short=f"{d:%b} {d.day}",
            days=(d - today).days,
            past=d < today,
            priority=r["priority"],
            kind=race_kind(r),
            preset=r["preset"],
            target=r["id"] == target_id,
            dist=" · ".join(leg_label(l["sport"], l["km"]) for l in r["legs"]),
            sports=[l["sport"] for l in r["legs"]],
            predicted=hms(pr["total"]) if pr["total"] else "",
            modelled=pr["modelled"],
            goal=hms(r["goal_s"]) if r["goal_s"] else "",
            result=hms(r["result_s"]) if r["result_s"] else "",
        )

    def _prediction_basis(self, r, pr, ctl):
        """Where a predicted time comes from, a line per ingredient, so it can be argued with."""
        out = []
        say_ = lambda label, value, detail: out.append(dict(label=label, value=value, detail=detail))
        for s in pr["segs"]:
            if s["kind"] != "leg" or not s["secs"]:
                continue
            if s["sport"] == "Swim":
                more = f"{s['pace_s'] - P['css']:.0f}"
                say_("Swim", fd("swim", P["css"]), f"Your CSS, plus {more} s per 100 for the distance.")
            elif s["sport"] == "Bike":
                lifted = eff_ftp(P) > P["ftp"] + 1
                say_("Bike", f"{eff_ftp(P):.0f} W FTP",
                     f"Held at {s['IF'] * 100:.0f}%, what this distance allows"
                     + (". Recent rides prove more than the FTP in your settings, so that is used" if lifted else "")
                     + ".")
            elif s["sport"] == "Run" and s.get("basis"):
                (votes, c0), km = s["basis"], s["km"]
                d1, t1 = votes[0][1]
                known = [(w, a, _ANCHOR_WHEN[a]) for w, a in votes if a in _ANCHOR_WHEN and w >= 0.08][:3]
                for w, a, when in known:
                    say_(f"{leg_label('Run', a[0])} in {hms(a[1])}", f"{w * 100:.0f}%",
                         f"{_nice_date(dt.date.fromisoformat(when[0]))}. "
                         + ("The effort that says most about this distance." if a == (d1, t1) else "Also counted."))
                if not known:
                    say_("Run", fd("pace", P["run_thr_pace"]), "Your threshold pace: no race or hard run is logged in "
                         "the last year. Log one and this gets much sharper.")
                k = _CURVE[0]
                if len(_RUN_ANCHORS) >= 2 and abs(math.log(km / d1)) > 0.2:
                    kind = ("you hold pace well" if k < 1.052 else "you are quicker short than long" if k > 1.072
                            else "typical")
                    say_("Endurance", f"{(2 ** (k - 1) - 1) * 100:.1f}% per doubling",
                         f"How much your own pace drops as distance doubles: {kind}.")
                gap = (1 + durability(km, _RUN_WEEK[0])) / (1 + durability(d1, _RUN_WEEK[0])) - 1
                if gap > 0.004:
                    wk = f"{fd('dist', _RUN_WEEK[0])} a week" if _RUN_WEEK[0] else "Mileage not known yet"
                    say_("Mileage", f"+{gap * 100:.0f}%",
                         f"{wk}. Past a half marathon, speed needs mileage behind it, and more would shrink this.")
                if c0 is not None and abs(ctl - c0) >= 3:
                    way = "fitter" if ctl > c0 else "less fit"
                    say_("Fitness", f"{c0:.0f} → {ctl:.0f}", f"You will be {way} on the day than when you ran that.")
        return out

    # ---- shell
    @_locked
    def boot(self):
        races = self._races()
        today = dt.date.today()
        nxt = next((r for r in races if dt.date.fromisoformat(r["date"]) >= today), None)
        target = pick_target(P, races, today)
        return dict(
            name=P["name"],
            feels={k: v for k, (_, v) in FEELS.items()},
            theme=P.get("theme", "light"),
            map_tiles=bool(P.get("map_tiles")),
            units=P["units"],
            version=VERSION,
            dist_unit=unit("dist"),
            swim_unit="yd" if imp() else "m",
            weight_unit=unit("weight"),
            vol_unit=unit("vol"),
            elev_unit=unit("elev"),
            temp_unit=unit("temp"),
            sports=self._sports(),
            all_sports=ALL_SPORTS,
            leg_sports=LEG_SPORTS,
            run_thr_pace=P["run_thr_pace"],
            ftp=P["ftp"],
            hr_zones=[(n, round(a), round(b)) for n, a, b in hr_zones(P)],
            next_race=dict(name=nxt["name"], date=nxt["date"], priority=nxt["priority"]) if nxt else None,
            target=dict(name=target["name"], date=target["date"]) if target else None,
            plan_start=P["plan_start"],
            today=today.isoformat(),
            tiers=TIER_LIST,
            setup_done=P.get("setup_done", False),
            paired=any(p["code"] for p in P["sync_peers"]),
            sync_host=next((p["host"] for p in P["sync_peers"] if p["code"]), ""),
            sync_last=max((p["last"] for p in P["sync_peers"] if p["code"]), default=""),
            peers=self._peer_view(),
            drive=bool(self._drive().get("code")),
            loc=dict(place=P["home_place"], lat=P["home_lat"], lon=P["home_lon"]) if P["home_place"] else None,
        )

    @_locked
    def set_theme(self, theme):
        P["theme"] = theme if theme in ("system", "light", "dark") else "system"
        self._save()

    # ---- dashboard
    @_locked
    def dashboard(self, weeks_back=12):
        weeks_back = max(4, min(52, int(weeks_back or 12)))
        today = dt.date.today()
        series = self._series()
        _, ctl, atl, tsb = series[-1]
        target, weeks = self._plan(series)
        proj = self._projection(target, weeks, series)
        races = self._races()
        upcoming = [r for r in races if dt.date.fromisoformat(r["date"]) >= today]
        nxt = upcoming[0] if upcoming else None
        pr = predict(P, nxt, *self._race_form(nxt, series, target, weeks)) if nxt else None
        hist = series[-max(90, weeks_back * 7) :]
        last_race = max((s[0] for w in weeks for s in w["sessions"] if s[1] == "Race" and s[0] > today), default=None)
        wide = self._projection(target, weeks, series, last_race + ONE) if target and last_race else proj
        both = hist + wide[:400]  # the chart follows the plan past the target to the last race it builds toward
        rows = self._workouts()
        mon = today - ONE * today.weekday()
        present = [s for s in ALL_SPORTS if s in P["sports"] or any(w["sport"] == s for w in rows[:400])]
        groups = [s for s in present if s not in ("Mobility",)][:6] or ["Run"]
        grp = lambda s: s if s in groups else "Other"
        if "Other" not in groups and any(grp(w["sport"]) == "Other" for w in rows[:400]):
            groups.append("Other")
        wlabels, wstarts, wdata = [], [], {k: [] for k in groups}
        for i in range(weeks_back - 1, -1, -1):
            ws = mon - dt.timedelta(weeks=i)
            st = dict.fromkeys(wdata, 0.0)
            for w in rows:
                if ws.isoformat() <= w["date"] < (ws + 7 * ONE).isoformat() and grp(w["sport"]) in st:
                    st[grp(w["sport"])] += (w["dur_s"] or 0) / 3600
            wlabels.append(f"{ws:%b} {ws.day}")
            wstarts.append(ws.isoformat())
            for k in wdata:
                wdata[k].append(round(st[k], 2))
        split = dict.fromkeys(groups, 0.0)
        for w in rows:
            if (today - dt.date.fromisoformat(w["date"])).days < 28 and grp(w["sport"]) in split:
                split[grp(w["sport"])] += (w["dur_s"] or 0) / 3600
        todays = [s for w in weeks for s in w["sessions"] if s[0] == today]
        began = max(mon, dt.date.fromisoformat(P["plan_start"]))  # days before the plan began owe nothing
        plan_h = sum(s[2] for w in weeks for s in w["sessions"] if began <= s[0] < mon + 7 * ONE and s[1] != "Race")
        done_h = sum(w["dur_s"] or 0 for w in rows if mon.isoformat() <= w["date"] < (mon + 7 * ONE).isoformat())
        phase = next((w["phase"] for w in weeks if w["start"] <= today < w["start"] + 7 * ONE), None)
        active = active_on(self._issues(), today)
        score, notes = readiness(self._wellness(), tsb, active)
        state = load_state(rows, series, P, today, before=load_history(rows, P, today))
        ctx = advice_context(rows, weeks, self._races(forecast=False), today)
        advice = daily_advice(state, score, active, today, ctx)
        open_today = not_done(todays, rows, today)
        coached = coached_today(P, open_today, advice, state, today)
        work_of = work_info(weeks)
        nut = daily_nutrition(
            P,
            self._nut_sess(today, [], weeks)[0], P["goal"], self._nut_sess(today + ONE, [], weeks)[0],
        )
        ramp = ctl - series[-8][1] if len(series) > 8 else 0
        # ACWR (state["acwr"]) is the sharper read on the same "loading too fast" risk; once it has already
        # flagged the week, the coarser CTL-ramp check stays quiet instead of raising a second, redundant alarm.
        ramp_warn = ramp > 8 and (state["acwr"] is None or state["acwr"] < 1.35)
        labels = [d.isoformat() for d, *_ in both]
        at = {d: i for i, d in enumerate(labels)}
        focus = target["id"] if target else None
        markers = [
            dict(i=at[r["date"]], name=r["name"], p=r["priority"], kind="race", focus=r["id"] == focus,
                 days=(dt.date.fromisoformat(r["date"]) - today).days)
            for r in races
            if r["date"] in at
        ] + [
            dict(i=at[g["by_date"]], p="G", kind="goal", focus=False, name=f"{goal_title(g)} {goal_fmt(g, g['target'])}",
                 days=(dt.date.fromisoformat(g["by_date"]) - today).days)
            for g in self._goals()
            if g.get("by_date") in at
        ]
        phases = []  # the plan's phases laid over the chart's dates, consecutive weeks of one phase merged
        for w in weeks:
            i0, i1 = at.get(w["start"].isoformat()), at.get((w["start"] + 6 * ONE).isoformat())
            i0 = i0 if i0 is not None else (0 if w["start"] < today else None)
            if i0 is None or (i1 is None and w["start"] + 6 * ONE < today):
                continue
            i1 = i1 if i1 is not None else len(labels) - 1
            if phases and phases[-1]["phase"] == w["phase"] and phases[-1]["i1"] >= i0 - 1:
                phases[-1]["i1"] = i1
            else:
                phases.append(dict(i0=i0, i1=i1, phase=w["phase"]))
        return dict(
            name=P["name"],
            ctl=round(ctl),
            atl=round(atl),
            tsb=round(tsb),
            form=form_label(tsb),
            ramp=round(ramp, 1),
            ramp_warn=ramp_warn,
            next_race=(
                dict(
                    id=nxt["id"],
                    name=nxt["name"],
                    priority=nxt["priority"],
                    date=f"{dt.date.fromisoformat(nxt['date']):%b} {dt.date.fromisoformat(nxt['date']).day}",
                    days=(dt.date.fromisoformat(nxt["date"]) - today).days,
                    predicted=hms(pr["total"]) if pr and pr["total"] else "—",
                    splits=[
                        dict(sport=s["sport"], time=hms(s["secs"]))
                        for s in pr["segs"]
                        if s["kind"] == "leg" and s["secs"]
                    ],
                )
                if nxt
                else None
            ),
            more_races=max(0, len(upcoming) - 1),
            target=dict(name=target["name"]) if target else None,
            ctl_race=round(proj[-1][1]) if proj else None,
            tsb_race=round(proj[-1][3]) if proj else None,
            form_race=form_label(proj[-1][3]) if proj else "",
            vo2=self._vo2_now(races, today),
            spark_ctl=[round(x[1], 1) for x in series[-42:]],
            spark_tsb=[round(x[3], 1) for x in series[-42:]],
            spark_atl=[round(x[2], 1) for x in series[-42:]],
            pmc=dict(
                labels=labels,
                split=len(hist),
                ctl=[round(x[1], 1) for x in both],
                atl=[round(x[2], 1) for x in both],
                tsb=[round(x[3], 1) for x in both],
                markers=markers,
                phases=phases,
            ),
            weekly=dict(labels=wlabels, starts=wstarts, series=wdata),
            sport_split={k: round(v, 1) for k, v in split.items()},
            today=[
                dict(
                    sport=s[1],
                    dur=hms(s[2]),
                    tss=round(s[3]),
                    desc=s[4],
                    **sess_ref(s),
                    k=todays.index(open_today[i]) if i < len(open_today) else 0,
                    timer=session_timer(s[4], s[1]) if s[2] else None,
                    work=work_of(s),
                    wx=self._wx_line(s),
                    fuel=fuel_session(P, s[1], s[2]),
                )
                for i, s in enumerate(coached)
            ],
            advice=dict(
                **advice,
                trained_today=state["trained_today"],
                recovery_h=state["recovery"]["hours"],
                changed=[s[1] for s in open_today] != [s[1] for s in coached]
                or any(abs(a[2] - b[2]) > 60 for a, b in zip(open_today, coached)),
            ),
            status=training_status(
                rows, series, state, (dt.date.fromisoformat(nxt["date"]) - today).days if nxt else None,
                planned_drop(active, weeks, today),
            ),
            done_today=[self._wrow(w) for w in rows if w["date"] == today.isoformat()],
            # how much of today's plan the logged sessions covered, and what's next once today is done
            plan_today_s=round(sum(s[2] for s in todays if s[1] not in ("Rest", "Race"))),
            done_today_s=round(sum(w["dur_s"] or 0 for w in rows if w["date"] == today.isoformat())),
            tomorrow=[dict(sport=s[1], dur=hms(s[2]), desc=s[4]) for w in weeks for s in w["sessions"]
                      if s[0] == today + ONE and s[1] not in ("Rest",)][:2],
            phase=phase,
            checked_in=any(r["date"] == today.isoformat() for r in self._wellness()[:3]),
            week_done=round(done_h / 3600, 1),
            week_plan=round(plan_h / 3600, 1),
            readiness=score,
            readiness_notes=notes,
            fuel=dict(
                kcal=round(nut["kcal"]), carbs=round(nut["carbs"]), protein=round(nut["protein"]), fat=round(nut["fat"])
            ),
            recent=[self._wrow(w) for w in rows[:6]],
            doubles=sum(len(g["rows"]) - 1 for g in self._doubles(rows)),
            suggestions=self._suggestions(),
            habits=[
                dict(uid=h["uid"], name=h["name"], done=today.isoformat() in self._done_dates(h["uid"]))
                for h in self._habits()
                if today.weekday() in json.loads(h["days"])
            ],
            quote=self._quote_for(today),
            issues=[
                dict(
                    id=i["id"],
                    name=i["name"],
                    kind=i["kind"],
                    severity=i["severity"],
                    sev_label=SEVERITY[i["severity"]],
                    days=(today - dt.date.fromisoformat(i["start"])).days + 1,
                    sports=i["sports"],
                    effect=i["effect"],
                )
                for i in active
            ],
        )

    # ---- updates
    def update_check(self):
        """Ask GitHub whether there is a newer release. Reads only; not @_locked, it waits on the network."""
        return check_for_update()

    def update_install(self, url, size=None):
        """Download and swap in a newer build. Only ever called from a button the athlete pressed."""
        return install_update(url, size)

    # ---- coach: today's verdict and the evidence behind it
    @_locked
    def coach(self):
        today = dt.date.today()
        rows, series = self._workouts(), self._series()
        active = active_on(self._issues(), today)
        score, notes = readiness(self._wellness(), series[-1][3], active)
        state = load_state(rows, series, P, today, before=load_history(rows, P, today))
        _, weeks = self._plan(series)
        advice = daily_advice(state, score, active, today,
                              advice_context(rows, weeks, self._races(forecast=False), today))
        todays = [s for w in weeks for s in w["sessions"] if s[0] == today]
        open_today = not_done(todays, rows, today)
        coached = adapt_for_load(P, open_today, advice, state)  # the coach page always shows the rewrite
        races = [r for r in self._races(forecast=False) if r["date"] >= today.isoformat()]
        drift = threshold_drift(P, records(rows, self._races(forecast=False), P), _FTP_FLOOR[0], rows) if rows else []
        status = training_status(
            rows, series, state, (dt.date.fromisoformat(races[0]["date"]) - today).days if races else None,
            planned_drop(active, weeks, today),
        )
        mp = mental_profile(rows, P, self._vo2(), run_race_dates(self._races(forecast=False)), today)
        if mp and mp["limiter"] == "mind":
            status["detail"] += (f" You race at VDOT {mp['engine'] + mp['m']:.1f} on an engine of {mp['engine']}, "
                                 "so the cheapest seconds are in how you race, not more fitness: see Mental on Ranks.")
        return dict(
            advice=dict(**advice, trained_today=state["trained_today"]),
            planned=[dict(sport=s[1], dur=hms(s[2]), tss=round(s[3]), desc=s[4]) for s in open_today],
            coached=[dict(sport=s[1], dur=hms(s[2]), tss=round(s[3]), desc=s[4]) for s in coached],
            kept=P.get("coach_keep") == today.isoformat(),
            readiness=score,
            readiness_notes=notes,
            ready=readiness_detail(self._wellness(), series[-1][3], active, P, today),
            signals=fatigue_signals(self._wellness(), series, today),
            status=status,
            mix=intensity_mix(rows, today),
            drift=drift,
            load=dict(
                acwr=state["acwr"],
                monotony=state["monotony"],
                strain=state["strain"],
                week_tss=state["week_tss"],
                last48=state["last48"],
                last72=state["last72"],
                hard_streak=state["hard_streak"],
                since_rest=state["since_rest"],
                tsb=state["tsb"],
                ctl=state["ctl"],
                days=[dict(date=(today - ONE * i).isoformat(), tss=round(state["by_day"].get(today - ONE * i, 0)))
                      for i in range(27, -1, -1)],
            ),
            recovery=state["recovery"],
            done_today=[self._wrow(w) for w in rows if w["date"] == today.isoformat()],
            suggestions=self._suggestions(),
        )

    @_locked
    def coach_keep(self, on=True):
        """Ignore the coach's rewrite for today and show what was planned."""
        was = P.get("coach_keep", "")
        P["coach_keep"] = dt.date.today().isoformat() if on else ""
        self._save()
        return dict(ok=True, undo=self._stash("profile", [], {"coach_keep": was}, [], "Kept today as planned"))

    @_locked
    def coach_apply(self):
        """Write the coach's rewrite of today into the plan, as one undoable change."""
        today = dt.date.today()
        rows, series = self._workouts(), self._series()
        state = load_state(rows, series, P, today, before=load_history(rows, P, today))
        score, _ = readiness(self._wellness(), series[-1][3], active_on(self._issues(), today))
        _, weeks = self._plan(series)
        advice = daily_advice(state, score, active_on(self._issues(), today), today,
                              advice_context(rows, weeks, self._races(forecast=False), today))
        open_today = [s for s in not_done([s for w in weeks for s in w["sessions"] if s[0] == today], rows, today)
                      if isinstance(s[5], str)]
        if advice["level"] in ("normal", "push") or not open_today:
            return dict(ok=False, error="The plan already matches today's advice")
        if advice["level"] == "rest":
            edits = [dict(ref=s[5], date=None) for s in open_today if s[1] not in ("Rest", "Mobility") and s[5]]
        else:
            edits = [dict(ref=a[5], dur_s=round(a[2]), tss=a[3], desc=a[4])
                     for a in adapt_for_load(P, open_today, advice, state) if a[1] not in ("Rest", "Race")]
        return self.apply_change(dict(edits=edits), "Used the coach's rewrite of today")

    @_locked
    @_bests_after
    def apply_drift(self, key, value):
        """Accept a suggested threshold change. Only ever on the athlete's say-so."""
        if key not in ("run_thr_pace", "ftp", "css", "lthr", "max_hr") or not float(value) > 0:
            return dict(ok=False, error="Unknown setting")
        upd = {key: float(value)}
        follow_lthr(upd)
        P.update(upd)
        self._save()
        self._estimate_rides()  # weight, CdA and Crr move the estimate
        done = self._rescore_power() if key == "ftp" else None
        return dict(ok=True, rescored=done["n"] if done else 0, undo=done["undo"] if done else None)

    # ---- log
    @_locked
    def workouts(self):
        rows = self._workouts()
        today = dt.date.today()
        mon = today - ONE * today.weekday()
        wk = [w for w in rows if w["date"] >= mon.isoformat()]
        d28 = [w for w in rows if (today - dt.date.fromisoformat(w["date"])).days < 28]
        return dict(
            rows=[self._wrow(w) for w in rows],
            doubles=self._doubles(rows),
            sports=[s for s in ALL_SPORTS if s in P["sports"] or any(w["sport"] == s for w in rows)],
            gear=[dict(id=g["id"], name=g["name"], sports=g["sports"]) for g in self._gear() if g["active"]],
            stats=dict(
                week_h=round(sum(w["dur_s"] or 0 for w in wk) / 3600, 1),
                week_n=len(wk),
                d28_h=round(sum(w["dur_s"] or 0 for w in d28) / 3600, 1),
                d28_tss=round(sum(w["tss"] or 0 for w in d28) / 4),
                total=len(rows),
                total_h=round(sum(w["dur_s"] or 0 for w in rows) / 3600),
            ),
        )

    @_locked
    def preview_workout(self, f):
        try:
            (date, sport, dur, dist, rpe, hr, w, tss, kcal, _), *_ = self._parse_workout(f)
        except (ValueError, TypeError):
            return None
        pace = ""
        if dist and sport == "Swim":
            pace = fd("swim", dur / (dist * 10))
        elif dist and sport in ("Run", "Hike", "Walk"):
            pace = fd("pace", dur / dist)
        elif dist:
            pace = speed_ui(dist / (dur / 3600))
        src = (
            "power"
            if w and sport in ("Bike", "Brick")
            else (
                "pace"
                if dist and sport in ("Run", "Swim")
                else "heart rate" if hr else "RPE" if rpe else "default effort"
            )
        )
        return dict(tss=round(tss), kcal=round(kcal), dur=hms(dur), pace=pace, src=src)

    @_locked
    @_bests_after
    def save_workout(self, f):
        try:
            rec, np_w, bands = self._parse_workout(f)
        except (ValueError, TypeError) as e:
            return dict(ok=False, error=str(e) or "Check the form")
        indoor = 1 if f.get("indoor") not in (None, "", False, "false", "0") else 0
        gear_id, undo = self._resolve_gear_id(rec[1], f.get("gear_id")), None
        if f.get("id"):
            # GPS splits describe the session that was recorded. Correcting a note or a heart rate leaves them
            # true; changing how far or how long it was does not, and stale splits would go on feeding best
            # efforts for a workout that no longer exists.
            was = self._db.execute("SELECT date, indoor, dur_s, dist_km, track, np_w, est_w FROM workouts WHERE id=?",
                                   (int(f["id"]),)).fetchone()
            if was and leg_dist_ui(rec[1], was["dist_km"] or 0) == str(f.get("dist") or "").strip():
                # the box still holds the number we put in it, rounded for display. Re-parsing that would shave
                # a few metres off every time the notes were touched, so keep what was actually recorded.
                rec = rec[:3] + (was["dist_km"],) + rec[4:]
            reshaped = was and (abs((was["dur_s"] or 0) - rec[2]) > 1 or abs((was["dist_km"] or 0) - rec[3]) > 0.005)
            track = json.loads(was["track"]) if was and was["track"] and not reshaped else None
            if track and was["est_w"] is not None:
                track = [{k: v for k, v in q.items() if k not in ("w", "est")} for q in track]
            tss, np_w, bands = self._measure(rec[0], rec[1], rec[2], rec[3], rec[4], rec[5], rec[6], track,
                                             np_w=None if reshaped or not track else was["np_w"])
            rec = rec[:7] + (tss,) + rec[8:]
            # another day, or no longer outside, is other weather; anything else keeps what it has: a Watch noted it, or
            # the forecast of that day, and neither can be asked for again
            other = not was or was["date"] != rec[0] or bool(was["indoor"]) != bool(indoor)
            self._db.execute(
                "UPDATE workouts SET date=?,sport=?,dur_s=?,dist_km=?,rpe=?,avg_hr=?,avg_w=?,tss=?,kcal=?,"
                "notes=?,indoor=?,gear_id=?,np_w=?,bands=?"
                + (",wx_temp=NULL,wx_dew=NULL,wx_code=NULL,wx_wind=NULL" if other else "")
                + (",splits=NULL" if reshaped else "")
                # the power box still showing the estimate keeps it an estimate; anything else typed there is real
                + (",est_w=NULL" if was and was["est_w"] is not None and _f(was["est_w"]) != _f(rec[6]) else "")
                + " WHERE id=?",
                rec + (indoor, gear_id, np_w, bands, int(f["id"])),
            )
        else:
            self._db.execute(
                "INSERT INTO workouts(date,sport,dur_s,dist_km,rpe,avg_hr,avg_w,tss,kcal,notes,indoor,gear_id,np_w,"
                "bands) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                rec + (indoor, gear_id, np_w, bands),
            )
            uid = self._db.execute("SELECT uid FROM workouts ORDER BY id DESC LIMIT 1").fetchone()[0]
            undo = self._remember("workouts", [], [uid], label=f"Logged a {_IN_SPORT.get(rec[1], 'session')}")
        if self._wx:
            self._stamp_weather()
        self._db.commit()
        return dict(ok=True, undo=undo)

    @_locked
    @_bests_after
    def save_live_workout(self, f):
        """Finish of the phone's live-tracking screen: dur_s/dist_km/avg_hr/splits already computed natively
        (GPS + HealthKit), unlike save_workout's hand-typed h/m/s form. dur_s is moving time (what pace/TSS
        should use); elapsed_s is the wall clock including any auto-paused stretches, and is only ever >=
        dur_s - it's kept purely as a record, never fed into training-load math."""
        sport = f.get("sport") or "Run"
        date = dt.date.fromisoformat(f.get("date") or dt.date.today().isoformat()).isoformat()
        dur, dist, hr = float(f.get("dur_s") or 0), float(f.get("dist_km") or 0), f.get("avg_hr")
        w = float(f["avg_w"]) if str(f.get("avg_w") or "").strip() else None
        if dur <= 0:
            return dict(ok=False, error="No recorded time")
        elapsed = float(f["elapsed_s"]) if str(f.get("elapsed_s") or "").strip() else None
        if elapsed is not None and elapsed < dur:
            elapsed = dur
        track = downsample_track(f["track"]) if f.get("track") else None
        tss, np_w, bands = self._measure(date, sport, dur, dist, None, hr, w, track, work_s=float(f.get("work_s") or 0))
        kcal = estimate_kcal(P, sport, dur, dist, w, tss)
        splits = json.dumps(f["splits"]) if f.get("splits") else None
        track = json.dumps(track) if track else None
        indoor = 1 if f.get("indoor") not in (None, "", False, "false", "0") else 0
        gear_id = self._resolve_gear_id(sport, f.get("gear_id"))
        try:  # the native side stamps UTC ("...Z"); everything downstream compares against naive local times
            start = _stamp(_local(dt.datetime.fromisoformat(str(f["start"]).strip()))) if f.get("start") else None
        except ValueError:
            start = None
        self._db.execute(
            "INSERT INTO workouts(date,start,sport,dur_s,dist_km,rpe,avg_hr,avg_w,tss,kcal,notes,indoor,splits"
            ",gear_id,track,elapsed_s,np_w,bands) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (
                date,
                start,
                sport,
                dur,
                dist,
                None,
                hr,
                w,
                tss,
                kcal,
                (f.get("notes") or "").strip(),
                indoor,
                splits,
                gear_id,
                track,
                elapsed,
                np_w,
                bands,
            ),
        )
        if self._wx and not indoor:
            self._stamp_weather()
        self._db.commit()
        return dict(ok=True)

    @_locked
    def workout_profile(self, id):
        """Pace (or speed, for Bike), heart rate, power and elevation against distance, for the profile charts - built
        from the stored track via workout_track, the shared accessor other features should use too. An indoor session
        recorded off sensors went nowhere, so its charts run over minutes instead."""
        w = self._db.execute("SELECT * FROM workouts WHERE id=?", (int(id),)).fetchone()
        track = downsample_track(workout_track(w) or [], VIEW_POINTS) if w else None
        if not track or len(track) < 2:
            return None
        sport = w["sport"]
        scale = LIN["dist"][0] if imp() else 1
        have_ele = any(p.get("ele_m") is not None for p in track)
        still = track[-1]["dist_m"] <= 0
        labels = [round(p["t_s"] / 60, 1) if still else round(p["dist_m"] / 1000 * scale, 3) for p in track]
        elev = (
            [round(p["ele_m"] * (LIN["elev"][0] if imp() else 1), 1) if p.get("ele_m") is not None else None
             for p in track]
            if have_ele
            else None
        )
        pace = [None]
        for prev, cur in zip(track, track[1:]):
            dd = (cur["dist_m"] - prev["dist_m"]) / 1000
            dtm = cur["t_s"] - prev["t_s"]
            if dtm <= 0 or dd <= 0:
                pace.append(None)
            elif sport == "Bike":
                pace.append(round((dd / (dtm / 3600)) * scale, 1))
            else:
                pace.append(round((dtm / dd) * (KM_MI if imp() else 1), 1))
        # a GPS stall (standing at a light, a watch barely moving) turns a few metres into a 3-hour/mile "pace" that
        # flattens the whole chart under it. Like Strava, slow pace is pinned at a ceiling the chart labels ">cap", so
        # the stop still shows; a pace too fast to be real (or a bike speed spike) is a GPS jump, and becomes a gap.
        seen, cap = sorted(x for x in pace if x), None
        if seen:
            med = seen[len(seen) // 2]
            walk = 900 * (KM_MI if imp() else 1)  # 15 min/km: a run/walk session's walking breaks stay unpinned
            if sport == "Bike":
                pace = [x if x is not None and x <= med * 2.5 else None for x in pace]
            else:
                cap = round(max(med * 2.5, walk))
                pace = [None if x is None or x < med / 2.5 else min(x, cap) for x in pace]
        return dict(
            labels=labels,
            pace=pace,
            elev=elev,
            x_unit="min" if still else unit("dist"),
            power=[p.get("w") for p in track] if any(p.get("w") is not None for p in track) else None,
            hr=[p.get("hr") for p in track] if any(p.get("hr") for p in track) else None,
            power_est=w["est_w"] is not None,
            pace_label="Speed" if sport == "Bike" else "Pace",
            pace_unit=unit("dist") + "/h" if sport == "Bike" else "/" + unit("dist"),
            pace_cap=cap,
            elev_unit=unit("elev"),
            decoupling=workout_decoupling(w),
            route=[[p["lat"], p["lon"]] for p in track] if all("lat" in p for p in track) else None,
        )

    @_locked
    def best_efforts(self, sport):
        """Feature 46: the all-time best-efforts curve for `sport`, with the most recent qualifying session
        overlaid so the athlete can see how it stacks up without hunting for a specific workout first."""
        rows = self._workouts()
        highlight = next(
            (
                w["id"]
                for w in rows
                if SPORT_FAMILY.get(w["sport"], w["sport"]) == sport
                and ((sport == "Bike" and w["avg_w"] and w["dur_s"]) or (sport != "Bike" and w["splits"]))
            ),
            None,
        )
        pts = best_efforts_curve(rows, sport, highlight)
        if sport == "Bike":
            return dict(
                sport=sport,
                metric="power",
                unit="W",
                points=[
                    dict(
                        label=p["label"],
                        value=round(p["value"]) if p["value"] else None,
                        mine=round(p["mine"]) if p["mine"] else None,
                        date=p["date"],
                    )
                    for p in pts
                ],
            )
        km_scale = KM_MI if imp() else 1
        return dict(
            sport=sport,
            metric="pace",
            pace_unit="/" + unit("dist"),
            points=[
                dict(
                    label=p["label"],
                    value=round(p["value"] / p["km"] * km_scale, 1) if p["value"] else None,
                    time=hms(p["value"]) if p["value"] else None,
                    mine=round(p["mine"] / p["km"] * km_scale, 1) if p["mine"] else None,
                    mine_time=hms(p["mine"]) if p["mine"] else None,
                    date=p["date"],
                )
                for p in pts
            ],
        )

    def _rescore_power(self, label="Re-scored rides for the new FTP"):
        """Bike/Brick TSS is stored when a ride is saved, so a changed FTP leaves old rides scored against the old
        one. Recompute the ones scored from power. Returns dict(n, undo), or None if nothing moved."""
        self._estimate_rides()
        return self._rescore("sport IN ('Bike','Brick') AND avg_w>0 AND dur_s>0", label)

    def _rescore_recorded(self):
        """Once, for workouts stored before the app read their recordings: rides with power get normalised power, hilly
        runs their flat equivalent, and sessions known only by heart rate the reserve-based load. One undo entry."""
        return self._rescore(
            "dur_s>0 AND (track IS NOT NULL AND (sport='Run' OR (sport IN ('Bike','Brick') AND avg_w>0)) "
            "OR avg_hr>0 AND COALESCE(avg_w,0)=0 AND (sport NOT IN ('Run','Swim') OR COALESCE(dist_km,0)=0))",
            "Re-scored workouts from their recordings",
        )

    def _rescore(self, where, label):
        moved = []
        for r in [dict(r) for r in self._db.execute(f"SELECT * FROM workouts WHERE {where}")]:
            track = json.loads(r["track"]) if r.get("track") else None
            if r["est_w"] is not None:
                track = None  # its power is worked out from the track already, and _estimate_rides sorts its bands
            tss, np_w = score_workout(P, r["sport"], r["dur_s"], r["dist_km"] or 0, r["rpe"], r["avg_hr"], r["avg_w"],
                                      track, None if r["est_w"] is not None else r["np_w"])
            bands = track_bands(P, r["sport"], track) if track else None
            bands = json.dumps(bands) if bands else r["bands"]
            if abs(tss - (r["tss"] or 0)) >= 0.05 or bands != r["bands"]:
                moved.append((r, tss, np_w and round(np_w, 1), bands))
        if not moved:
            return None
        token = self._remember("workouts", [r for r, *_ in moved], label=label)
        self._db.executemany("UPDATE workouts SET tss=?, np_w=?, bands=? WHERE id=?",
                             [(tss, np_w, bands, r["id"]) for r, tss, np_w, bands in moved])
        self._db.commit()
        return dict(n=len(moved), undo=token)

    def _estimate_rides(self):
        """Fill the power slot - avg_w and every track point's "w" - on each outdoor ride with no power meter,
        from ride_power, and score it from that power like any other ride. est_w holds the same number and
        marks avg_w as an estimate, so real power arriving later (an edit, a FIT import) replaces it and a
        changed CdA, weight or forecast re-estimates it. Re-run after anything its inputs depend on."""
        kit = tuple(P[k] for k in ("weight_kg", "bike_kg", "cda", "crr", "ftp", "lthr"))
        for row in self._db.execute("SELECT * FROM workouts WHERE sport='Bike' OR est_w IS NOT NULL").fetchall():
            r = row
            # this runs after every save, and a long ride's physics are slow: only when something it reads has moved
            seen = (kit, *(row[k] for k in ("sport", "indoor", "dur_s", "dist_km", "avg_w", "est_w", "avg_hr", "rpe",
                                            "tss", "wx_temp", "wx_dew", "wx_wind")), len(row["track"] or ""))
            if self._est_seen.get(row["id"]) == seen:
                continue
            self._est_seen[row["id"]] = seen
            if r["avg_w"] and r["est_w"] is None and r["sport"] == "Bike":
                # a device on an engine from before est_w keeps the estimate but not the column, and its edits sync
                # back without it, so an estimate turns up looking like a meter's. Recognise our own number.
                guesses = (ride_power(P, dict(r, track=None), shape=True), ride_power(P, r, shape=True))
                if any(g and abs(g["watts"] - r["avg_w"]) <= 1 for g in guesses):
                    r = dict(r, est_w=r["avg_w"])
            if r["avg_w"] and r["est_w"] is None:  # a meter's average with no stream: the estimate gives it a shape
                t = workout_track(r)
                e = t and not any(q.get("w") is not None for q in t) and ride_power(P, r, shape=True)
                if e and e["track"]:
                    k = r["avg_w"] / e["watts"]
                    for q in e["track"]:
                        q["w"] = round(q["w"] * k) if q.get("w") is not None else None
                    mark_guess(e["track"])  # the average is a meter's, the shape is ours
                    self._db.execute("UPDATE workouts SET track=? WHERE id=?", (json.dumps(e["track"]), r["id"]))
                continue
            e = ride_power(P, r)
            if not e and r["est_w"] is None:
                continue
            est = e["watts"] if e else None
            track = e["track"] if e else [{k: v for k, v in q.items() if k != "w"} for q in workout_track(r) or []]
            if track and e:
                mark_guess(track)
            elif track:
                track[0].pop("est", None)
            upd = dict(est_w=est, avg_w=est, np_w=None, track=json.dumps(track) if track else r["track"])
            upd["tss"] = estimate_tss(P, r["sport"], r["dur_s"], r["dist_km"] or 0, r["rpe"], r["avg_hr"], est)
            upd["kcal"] = estimate_kcal(P, r["sport"], r["dur_s"], r["dist_km"] or 0, est, upd["tss"])
            bands = track_bands(P, r["sport"], track) if track else None
            upd["bands"] = json.dumps(bands) if bands else r["bands"]
            if all(row[k] == v for k, v in upd.items()):
                continue
            self._db.execute(
                f"UPDATE workouts SET {', '.join(k + '=?' for k in upd)} WHERE id=?", (*upd.values(), r["id"])
            )
        self._db.commit()

    @_locked
    def delete_workouts(self, ids):
        return self._take("workouts", "id", [int(i) for i in ids])

    # ---- undo: deletes stash the removed rows so the UI can put them back
    def _stash(self, table, rows, profile, created, label):
        """Write an undo entry. It lives in the database, so Undo outlasts the session; the last UNDO_KEEP stay."""
        noun = UNDO_NOUN.get(table, table)
        cur = self._db.execute(
            "INSERT INTO undo_log(label, ts, tbl, rows_json, profile_json, created_json) VALUES(?,?,?,?,?,?)",
            (label or noun, now_ms(), table, json.dumps(rows, default=str), json.dumps(profile), json.dumps(created)),
        )
        self._db.execute("DELETE FROM undo_log WHERE seq<=?", (cur.lastrowid - UNDO_KEEP,))
        self._db.commit()
        return cur.lastrowid

    def _take(self, table, key, values, profile=None, label=""):
        rows = [dict(r) for v in values for r in self._db.execute(f"SELECT * FROM {table} WHERE {key}=?", (v,))]
        self._db.executemany(f"DELETE FROM {table} WHERE {key}=?", [(v,) for v in values])
        token = self._stash(table, rows, profile, [], label or f"Deleted {UNDO_NOUN.get(table, table)}")
        return dict(ok=True, undo=token, n=len(rows))

    @_locked
    def undo(self, token):
        if isinstance(token, (list, tuple)):
            done = [self.undo(t) for t in reversed(token)]
            return dict(ok=all(r["ok"] for r in done), n=sum(r.get("n", 0) for r in done))
        entry = self._db.execute("SELECT * FROM undo_log WHERE seq=?", (int(token),)).fetchone()
        if not entry:
            return dict(ok=False, error="That can no longer be undone")
        table, rows = entry["tbl"], json.loads(entry["rows_json"])
        profile, created = json.loads(entry["profile_json"]), json.loads(entry["created_json"])
        with self._db:
            self._db.execute("DELETE FROM undo_log WHERE seq=?", (entry["seq"],))
            parts = rows if table == "*" else [dict(tbl=table, rows=rows, profile=profile, created=created)]
            for part in reversed(parts):
                for uid in part["created"]:  # rows the change added: undoing it removes them
                    self._db.execute(f"DELETE FROM {part['tbl']} WHERE {SYNC_TABLES.get(part['tbl'], 'uid')}=?", (uid,))
                for r in part["rows"]:
                    cols = ",".join(f'"{c}"' for c in r)
                    self._db.execute(
                        f"INSERT OR REPLACE INTO {part['tbl']}({cols}) VALUES({','.join('?' * len(r))})",
                        list(r.values()),
                    )
                if part["profile"]:
                    P.update(part["profile"])
        if any(p["profile"] for p in parts):
            self._save()
        return dict(ok=True, n=sum(len(p["rows"]) for p in parts))

    def _group(self, tokens, label):
        """Fold several undo entries into one, so a swap or a bulk change comes back in a single step."""
        tokens = [t for t in tokens if t]
        if len(tokens) < 2:
            return tokens[0] if tokens else None
        marks = ",".join("?" * len(tokens))
        parts = [
            dict(tbl=r["tbl"], rows=json.loads(r["rows_json"]), profile=json.loads(r["profile_json"]),
                 created=json.loads(r["created_json"]))
            for r in self._db.execute(f"SELECT * FROM undo_log WHERE seq IN ({marks}) ORDER BY seq", tokens)
        ]
        self._db.execute(f"DELETE FROM undo_log WHERE seq IN ({marks})", tokens)
        return self._stash("*", parts, None, [], label)

    @_locked
    def history(self):
        """Read-only: the changes that can still be taken back, newest first."""
        rows = self._db.execute("SELECT seq, label, ts FROM undo_log ORDER BY seq DESC").fetchall()
        return dict(ok=True, items=[dict(seq=r["seq"], label=r["label"], ts=r["ts"]) for r in rows])

    def import_files(self):
        import webview

        paths = self._window.create_file_dialog(
            webview.FileDialog.OPEN,
            allow_multiple=True,
            file_types=(
                "Activity files and exports (*.csv;*.tcx;*.gpx;*.fit;*.zip;*.xml)",
                "Strava or Apple Health export (*.zip;*.xml)",
                "All files (*.*)",
            ),
        )
        with self._lock:
            return dict(self._import_paths(paths or []), cancelled=not paths)

    def _import_paths(self, paths):
        import zipfile

        acts, bad, health = [], [], None
        for p in paths:
            try:
                low = p.lower()
                names = zipfile.ZipFile(p).namelist() if low.endswith(".zip") else []
                if any(n.endswith("activities.csv") for n in names):
                    rows, n_bad, problems = parse_strava_zip(p)
                    acts += rows
                    bad += problems[:5] + ([f"…and {len(problems) - 5} more files"] if len(problems) > 5 else [])
                    if n_bad:
                        bad.append(f"{os.path.basename(p)}: {n_bad} unreadable row(s) skipped")
                elif any(n.endswith("export.xml") for n in names) or low.endswith(".xml"):
                    wos, samples = parse_health_export(*open_health_export(p))
                    acts += wos
                    health = self._health_daily(samples)
                elif names:
                    rows, other = parse_archive(p)
                    if not rows:
                        raise ValueError("no workouts found inside")
                    acts += rows
                elif low.endswith(".csv"):
                    with open(p, encoding="utf-8-sig", errors="replace") as fh:
                        strava = "Activity Date" in fh.readline()
                    rows, n_bad = parse_strava_csv(p) if strava else parse_table(p)[:2]
                    acts += rows
                    if n_bad:
                        bad.append(f"{os.path.basename(p)}: {n_bad} unreadable row(s) skipped")
                else:
                    acts.append(parse_activity(p))
            except Exception as e:  # one bad file shouldn't stop the batch
                bad.append(f"{os.path.basename(p)}: {e}")
        added, dups, filled = self._import_activities(acts)
        if filled:  # a file that only completed an existing ride (its GPS track, say) still moves its power
            self._estimate_rides()
        return dict(ok=added, skipped=len(dups), dups=dups[:8], bad=bad, filled=filled, **(health or {}))

    def _import_activities(self, acts):
        """Insert activities. One that duplicates an existing workout (or one earlier in this batch) isn't added
        again, but it does fill whatever that workout is missing - its track, per-point heart rate and power,
        averages, elapsed time - so the same run arriving from Strava and from Apple Health ends up complete."""
        added, dups, filled = 0, [], 0
        for a in sorted(acts, key=lambda x: x.get("start") or x["date"]):
            same_day = [dict(r) for r in self._db.execute("SELECT * FROM workouts WHERE date=?", (a["date"],))]
            twin = next((b for b in same_day if is_duplicate(a, b) or a.get("uid") and a["uid"] == b["uid"]), None)
            if twin:
                filled += self._fill_missing(twin, a)
            else:
                twin = max((b for b in same_day if same_session(a, b)), key=lambda b: b["dur_s"], default=None)
                filled += self._other_copy(twin, a) if twin else 0
            if twin:
                dups.append(
                    f"{a['date']} {a['sport']} {leg_label(a['sport'], a['dist_km']) if a['dist_km'] else hms(a['dur_s'])}"
                )
                continue
            rpe = a.get("rpe")
            tss, np_w, bands = self._measure(a["date"], a["sport"], a["dur_s"], a["dist_km"], rpe, a["avg_hr"],
                                             a["avg_w"], a.get("track"), np_w=a.get("np_w"))
            kcal = a.get("kcal") or estimate_kcal(P, a["sport"], a["dur_s"], a["dist_km"], a["avg_w"], tss)
            splits = self._take_watch_splits(a.get("start")) if a.get("start") else None
            self._db.execute(
                "INSERT INTO workouts(date,start,sport,dur_s,dist_km,rpe,avg_hr,avg_w,tss,kcal,notes,indoor,splits"
                ",track,elapsed_s,np_w,bands,wx_temp,wx_dew,uid) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (
                    a["date"],
                    a.get("start"),
                    a["sport"],
                    a["dur_s"],
                    a["dist_km"],
                    rpe,
                    a["avg_hr"],
                    a["avg_w"],
                    tss,
                    kcal,
                    a.get("notes") or "Imported",
                    1 if a.get("indoor") else 0,
                    splits,
                    json.dumps(a["track"]) if a.get("track") else None,
                    a.get("elapsed_s"),
                    np_w,
                    bands,
                    a.get("wx_temp"),
                    a.get("wx_dew"),
                    a["uid"] if a.get("uid") and not self._db.execute(
                        "SELECT 1 FROM workouts WHERE uid=?", (a["uid"],)).fetchone() else None,
                ),
            )
            added += 1
        self._db.commit()
        return added, dups, filled

    def _race_legs(self, date, sport):
        return [leg["km"] for r in self._races(False) if r["date"] == date for leg in r["legs"]
                if leg["sport"] == sport and leg.get("km")]

    def _other_copy(self, w, a, decided=False):
        """`a` is another recording of workout `w`, longer or shorter. It is never counted a second time. Where `w` is an
        untouched import and `a` has the whole session, `w` becomes that; otherwise, or when the athlete has `decided`
        which one stays, it only fills gaps."""
        if a.get("t0") and a.get("start") and w.get("start"):  # the readings of `a`, on the clock of `w`
            late = dt.datetime.fromisoformat(a["start"]) - dt.datetime.fromisoformat(w["start"])
            if abs(late) >= dt.timedelta(minutes=2):
                a = dict(a, t0=a["t0"] - late.total_seconds())
        auto = (w.get("notes") or "").startswith(("Apple Health", "Imported"))
        longer = a["dur_s"] > w["dur_s"] * 1.02
        same = a.get("notes") == w["notes"] and a.get("start") == w["start"]  # the very same one, and `w` was corrected
        if longer and auto and not (decided or same or w.get("rpe")):
            if whole(w, a, self._race_legs(w["date"], w["sport"])) is a:
                now = dict(w, **{k: a[k] for k in ("dur_s", "dist_km", "start", "kcal", "avg_hr", "avg_w") if a.get(k)})
                now.update(elapsed_s=a.get("elapsed_s"), est_w=None if a.get("avg_w") else w.get("est_w"))
                if w["notes"].startswith("Apple Health") and not a["notes"].startswith("Apple Health") and w["start"]:
                    if _same_spot(json.loads(w["track"] or "[]"), a.get("track")):
                        now["start"] = w["start"]  # a file was put together later: the Watch knows when it began
                now["track"] = json.dumps(a["track"]) if a.get("track") else w.get("track")
                now["tss"], now["np_w"], now["bands"] = self._measure(
                    w["date"], w["sport"], now["dur_s"], now["dist_km"], None, now["avg_hr"], now["avg_w"],
                    json.loads(now["track"]) if now["track"] else None, np_w=a.get("np_w"))
                keys = [k for k in now if now[k] != w[k]]
                self._db.execute(f"UPDATE workouts SET {', '.join(k + '=?' for k in keys)} WHERE id=?",
                                 (*(now[k] for k in keys), w["id"]))
                return 1
        # a piece of the route is better than none, but never instead of the whole one
        if a.get("track") and (w.get("track") or a["dur_s"] < 0.6 * w["dur_s"]):
            a = dict(a, track=None)
        return self._fill_missing(w, a)

    def _doubles(self, rows):
        """Sessions that are in the log more than once: they came in before the app could tell. Read-only; the athlete
        decides (join_doubles, keep_apart). Each group: its recordings, and which one looks like the whole session."""
        days, apart, out = {}, set(P.get("twice_ok") or []), []
        for w in rows:
            days.setdefault((w["date"], w["sport"]), []).append(w)
        for (date, sport), found in days.items():
            if len(found) < 2:
                continue
            left = sorted((dict(w) for w in found), key=lambda w: -(w["dur_s"] or 0))
            while left:
                group, n = [left.pop(0)], 0
                while n != len(group):
                    n = len(group)
                    for w in left[:]:
                        if any(same_session(w, x) and _pair(w, x) not in apart for x in group):
                            group.append(w)
                            left.remove(w)
                if n < 2:
                    continue
                legs, keep = self._race_legs(date, sport), group[0]
                for w in group[1:]:
                    keep = whole(keep, w, legs)
                timed = all(w["start"] for w in group)
                out.append(dict(
                    date=date, nice=_nice_date(dt.date.fromisoformat(date)), sport=sport, keep=keep["id"],
                    why="Recorded at the same time" if timed else f"Both took exactly {hms(keep['dur_s'])}",
                    rows=[dict(id=w["id"], at=fmt12(dt.datetime.fromisoformat(w["start"])) if w["start"] else "",
                               dur=hms(w["dur_s"]), dist=leg_label(sport, w["dist_km"]) if w["dist_km"] else "",
                               tss=round(w["tss"] or 0),
                               src=re.sub(r"^Apple Health · ", "", w["notes"] or "") or "No name") for w in group],
                ))
        return sorted(out, key=lambda g: g["date"], reverse=True)

    @_locked
    def join_doubles(self, picks):
        """picks: [[the id that stays, [the ids that go]]]. What stays first takes over what only the others have: heart rate,
        a route, how it felt, a name. One undo brings all of it back."""
        before, gone = [], []
        for keep, drop in picks:
            rows = {r["id"]: dict(r) for i in (keep, *drop)
                    for r in self._db.execute("SELECT * FROM workouts WHERE id=?", (int(i),))}
            if len(rows) != 1 + len(drop) or int(keep) in map(int, drop) or len(
                    {(r["date"], r["sport"]) for r in rows.values()}) != 1:
                return dict(ok=False, error="These workouts have changed. Open the list again.")
            before += rows.values()
            gone += [int(i) for i in drop]
        for keep, drop in picks:
            for i in drop:
                a = next(r for r in before if r["id"] == int(i))
                w = dict(self._db.execute("SELECT * FROM workouts WHERE id=?", (int(keep),)).fetchone())
                track = json.loads(a["track"]) if a["track"] else None
                metered = a["est_w"] is None and any(q.get("w") is not None for q in track or [])
                self._other_copy(w, dict(a, track=track, avg_w=a["avg_w"] if metered or not track else None), True)
                mine = {k: a[k] for k in ("rpe", "gear_id") if w[k] is None and a[k] is not None}
                for k, v in mine.items():
                    self._db.execute(f"UPDATE workouts SET {k}=? WHERE id=?", (v, int(keep)))
        self._db.executemany("DELETE FROM workouts WHERE id=?", [(i,) for i in gone])
        n = len(gone)
        token = self._stash("workouts", before, None, [], f"Took out {n} double workout{'s' * (n != 1)}")
        return dict(ok=True, undo=token, n=n)

    @_locked
    def keep_apart(self, ids):
        """The athlete says these really are different sessions: they are not asked about again."""
        rows = [dict(r) for i in ids for r in self._db.execute("SELECT id, uid FROM workouts WHERE id=?", (int(i),))]
        was = list(P.get("twice_ok") or [])
        P["twice_ok"] = sorted({*was, *(_pair(a, b) for a in rows for b in rows if a["id"] < b["id"])})
        self._save()
        return dict(ok=True, undo=self._stash("workouts", [], dict(twice_ok=was), [], "Kept workouts apart"))

    def _fill_missing(self, w, a):
        """Copy onto workout row `w` what incoming activity `a` has and it lacks. Returns 1 if anything changed."""
        fill = {}
        if w.get("est_w") is not None and a.get("avg_w"):  # a real power meter replaces the estimate
            bare = [{k: v for k, v in q.items() if k != "w"} for q in json.loads(w["track"] or "[]")]
            keep = a.get("track") or bare
            fill = dict(est_w=None, track=json.dumps(keep) if keep else None)
            w = dict(w, avg_w=None, track=fill["track"])
        fill.update({k: a[k] for k in ("avg_hr", "avg_w", "elapsed_s") if w.get(k) is None and a.get(k)})
        if w.get("wx_temp") is None and not w.get("indoor"):
            fill.update({k: a[k] for k in ("wx_temp", "wx_dew") if a.get(k) is not None})
        auto = (w.get("notes") or "").startswith(("Apple Health", "Imported"))
        if auto and a.get("notes") and not a["notes"].startswith(("Apple Health", "Imported")):
            fill["notes"] = a["notes"]  # a Strava name ("Gobble Wobble") beats a generated one
        track = json.loads(w["track"]) if w.get("track") else None
        metered = track and w.get("est_w") is None and any(p.get("w") is not None for p in track)
        if track and not metered and len(a.get("track") or []) > len(track) * 1.5:
            fill["track"] = json.dumps(a["track"])  # a track stored thin by an older version, now sent in full
        elif a.get("stream") and track and any(p.get(k) is None for p in track for k in ("hr", "w")):
            # ponytail: a stored track has no absolute clock, so the Apple workout's own start anchors it; devices
            # usually start within seconds of each other. Store an epoch on tracks if HR must line up to the second.
            before = json.dumps(track)
            if json.dumps(stream_onto(track, a["stream"], a["t0"])) != before:
                fill["track"] = json.dumps(track)
        elif not track and a.get("track"):
            fill["track"] = json.dumps(a["track"])
        if not fill:
            return 0
        if "avg_hr" in fill or "avg_w" in fill or "track" in fill:
            now = {**w, **fill}
            fill["tss"], fill["np_w"], fill["bands"] = self._measure(
                w["date"], w["sport"], w["dur_s"], w["dist_km"], w.get("rpe"), now.get("avg_hr"), now.get("avg_w"),
                json.loads(now["track"]) if now.get("track") else None, np_w=a.get("np_w"),
            )
        sets = ", ".join(f"{k}=?" for k in fill)
        self._db.execute(f"UPDATE workouts SET {sets} WHERE id=?", (*fill.values(), w["id"]))
        return 1

    def _take_watch_splits(self, start):
        """Consume a splits payload the watch delivered for this workout's start time, if one arrived."""
        row = self._db.execute("SELECT v FROM kv WHERE k=?", (f"wsplits:{start}",)).fetchone()
        if not row:
            return None
        self._db.execute("DELETE FROM kv WHERE k=?", (f"wsplits:{start}",))
        return row[0]

    @_locked
    def save_watch_splits(self, start, splits):
        """The watch app delivers splits (via WatchConnectivity) keyed by the workout's start time. The matching
        workout usually arrives later through the normal Health import, so stash it until then; but if that
        workout is already here (Health synced first), attach it immediately."""
        row = self._db.execute("SELECT id FROM workouts WHERE start=?", (start,)).fetchone()
        if row:
            self._db.execute("UPDATE workouts SET splits=? WHERE id=?", (json.dumps(splits), row[0]))
            self._db.commit()
        else:
            self._db.execute("INSERT OR REPLACE INTO kv VALUES(?, ?)", (f"wsplits:{start}", json.dumps(splits)))
            self._db.commit()
        return dict(ok=True)

    # ---- watch folder (desktop): Garmin Express/Wahoo drop .fit/.tcx/.gpx into a folder on the PC
    @_locked
    def watchfolder_state(self):
        return dict(on=P["watchfolder_on"], path=P["watchfolder_path"], last=P["watchfolder_last"])

    def watchfolder_choose(self):
        import webview

        paths = self._window.create_file_dialog(webview.FileDialog.FOLDER)
        if not paths:
            return dict(cancelled=True)
        with self._lock:
            P["watchfolder_path"] = paths[0] if isinstance(paths, (list, tuple)) else paths
            P["watchfolder_on"] = True
            self._save()
            return dict(self.watchfolder_scan(), cancelled=False)

    @_locked
    def watchfolder_enable(self, on):
        P["watchfolder_on"] = bool(on)
        self._save()
        return dict(ok=True)

    @_locked
    def watchfolder_scan(self):
        """Pick up new .fit/.gpx/.tcx/.csv files a watch-sync tool dropped in the watched folder. There's no
        separate "already seen" ledger: every file in the folder is re-parsed on each scan and handed to the same
        is_duplicate check manual import uses, so a file imported last time is silently skipped, not re-added.
        That trades a little repeated parsing for one duplicate mechanism instead of two."""
        path = P["watchfolder_path"]
        if not P["watchfolder_on"] or not path:
            return dict(ok=0, skipped=0, dups=[], bad=[], disabled=True)
        try:
            names = os.listdir(path)
        except OSError as e:
            return dict(ok=0, skipped=0, dups=[], bad=[f"Watch folder unavailable: {e.strerror or e}"], disabled=False)
        paths = [os.path.join(path, n) for n in names if n.lower().endswith((".fit", ".gpx", ".tcx", ".csv"))]
        result = self._import_paths(paths)
        P["watchfolder_last"] = dt.datetime.now().isoformat(timespec="seconds")
        self._save()
        return dict(result, disabled=False)

    def _save_dialog(self, name, types):
        import webview

        path = self._window.create_file_dialog(webview.FileDialog.SAVE, save_filename=name, file_types=types)
        return (path[0] if path else None) if isinstance(path, (list, tuple)) else path

    def save_image(self, name, data):
        """A picture the screen drew (a PNG as base64), written where the athlete says."""
        import base64

        raw = base64.b64decode(data)
        if not raw.startswith(b"\x89PNG"):
            return dict(ok=False, error="That is not a picture")
        path = self._save_dialog(os.path.basename(name), ("PNG image (*.png)",))
        if not path:
            return dict(cancelled=True)
        with open(path, "wb") as fh:
            fh.write(raw)
        return dict(ok=True, path=path)

    def export_csv(self):
        path = self._save_dialog("workouts.csv", ("CSV (*.csv)",))
        if not path:
            return dict(cancelled=True)
        out = self.export_csv_text()
        with open(path, "w", newline="", encoding="utf-8") as fh:
            fh.write(out["text"])
        return dict(n=out["n"], path=path)

    @_locked
    def export_csv_text(self):
        import io

        rows = self._workouts()
        buf = io.StringIO()
        wr = csv.writer(buf)
        wr.writerow(rows[0].keys() if rows else ["date"])
        wr.writerows([tuple(r) for r in rows])
        return dict(n=len(rows), text=buf.getvalue())

    @_locked
    def export_fit_data(self, id):
        """One workout as a FIT file, base64 so it crosses the bridge. An estimated power stream is left out."""
        import base64

        w = self._db.execute("SELECT * FROM workouts WHERE id=?", (int(id),)).fetchone()
        if not w:
            return dict(ok=False, error="No such workout")
        data = write_fit(w, workout_track(w), power=w["est_w"] is None)
        return dict(ok=True, name=f"{w['date']}-{w['sport'].lower()}.fit", b64=base64.b64encode(data).decode())

    def export_fit(self, id):
        import base64

        r = self.export_fit_data(id)
        if not r["ok"]:
            return r
        path = self._save_dialog(r["name"], ("FIT activity (*.fit)",))
        if not path:
            return dict(ok=True, cancelled=True)
        with open(path, "wb") as fh:
            fh.write(base64.b64decode(r["b64"]))
        return dict(ok=True, path=path)

    # ---- plan
    @_locked
    def plan(self):
        orphans, adapt, shelved = [], {}, []
        target, weeks = self._plan(orphans=orphans, adapt_info=adapt, shelved=shelved)
        rows = self._workouts()
        done_by_day, sports_by_day = {}, {}
        for w in rows:
            done_by_day[w["date"]] = done_by_day.get(w["date"], 0) + (w["dur_s"] or 0)
            sports_by_day.setdefault(w["date"], set()).add(w["sport"])
        today = dt.date.today()
        edits = {e["uid"]: e for e in self._edits()}
        locks = {l["date"]: l for l in self._locks()}
        wcfg = {c["start"]: c for c in self._weeks_cfg()}
        out, work_of = [], work_info(weeks)
        for i, w in enumerate(weeks):
            end = w["start"] + 6 * ONE
            dh = sum(v for d, v in done_by_day.items() if w["start"].isoformat() <= d <= end.isoformat())
            days = []
            for k in range(7):
                d = w["start"] + k * ONE
                sess = [
                    dict(
                        sport=s[1],
                        dur=hms(s[2]),
                        dur_s=s[2],
                        tss=round(s[3]),
                        desc=s[4],
                        parts=set_rows(s[4], s[1]) if s[2] else None,
                        timer=session_timer(s[4], s[1]) if s[2] else None,
                        work=work_of(s),
                        **sess_ref(s),
                        edited=str(s[5]).startswith("e:"),
                        # survives a move (p: becomes e:), so the page can slide the card instead of redrawing it
                        key=(edits.get(str(s[5])[2:], {}).get("src") or s[5]) if isinstance(s[5], str) else None,
                        pinned=bool(edits.get(str(s[5])[2:], {}).get("pinned")),
                        done=s[1] in sports_by_day.get(d.isoformat(), ()),
                        fuel=fuel_session(P, s[1], s[2]),
                    )
                    for s in w["sessions"]
                    if s[0] == d
                ]
                lk = locks.get(d.isoformat())
                days.append(
                    dict(
                        date=d.isoformat(),
                        dow=f"{d:%a}",
                        day=d.day,
                        today=d == today,
                        past=d < today,
                        sessions=sess,
                        lock=dict(kind=lk["kind"], label=LOCK_KINDS.get(lk["kind"], "Blocked"), note=lk["note"] or "")
                        if lk
                        else None,
                    )
                )
            out.append(
                dict(
                    i=i,
                    start=w["start"].isoformat(),
                    label=f"{w['start']:%b} {w['start'].day}",
                    range=f"{w['start']:%b} {w['start'].day} – {end:%b} {end.day}",
                    phase=w["phase"],
                    hours=round(w["hours"], 1),
                    done=round(dh / 3600, 1),
                    races=[s[4].split(" (")[0] for s in w["sessions"] if s[1] == "Race"],
                    tss=round(sum(s[3] for s in w["sessions"])),
                    focus=week_why(w),
                    mode=(wcfg.get(w["start"].isoformat()) or {}).get("mode", "Normal"),
                    budget_h=(wcfg.get(w["start"].isoformat()) or {}).get("budget_h"),
                    current=w["start"] <= today <= end,
                    past=end < today,
                    days=days,
                )
            )
        races = [r for r in self._races() if dt.date.fromisoformat(r["date"]) >= today]
        return dict(
            weeks=out,
            target=(
                dict(id=target["id"], name=target["name"], date=target["date"], kind=race_kind(target))
                if target
                else None
            ),
            weekly=P["weekly_hours"],
            peak=P["peak_hours"],
            days=P["days_per_week"],
            long_day=DOW[int(P["long_day"])],
            recovery=P["recovery_every"],
            availability=P["availability"],
            build_frac=P["build_frac"],
            peak_weeks=P["peak_weeks"],
            races=[dict(id=r["id"], name=r["name"], priority=r["priority"]) for r in races],
            plan_race=next((r["id"] for r in races if r["uid"] == P.get("plan_race")), 0),
            plan_goal=P.get("plan_goal") or "",
            orphans=[orphan_row(e) for e in orphans],
            shelf=shelf_rows(shelved, today),
            adapt=dict(
                adapt,
                note=f"You've averaged {adapt['actual_h']} of {adapt['planned_h']} planned hours over the last "
                f"{adapt['weeks']} weeks, so the coming weeks start at {round(adapt['factor'] * 100)}% and climb back "
                "to the plan by the peak.",
            )
            if adapt
            else None,
            shape=self._shape_now(target),
            shape_custom=bool(valid_shape(P["week_shape"])),
            minutes={str(k): v for k, v in (P["availability"] or {}).items()},
            tune={k: P[k] for k in TUNING_KEYS if k not in ("availability", "week_shape")},
            fields=self._fields(TUNING_FIELDS),
            goal_options=[dict(uid=g["uid"], title=f"{goal_title(g)} {goal_fmt(g, g['target'])}")
                          for g in self._goals()],
            building=self._building(target),
        )

    def _shape_now(self, target):
        roles = derive_shape(P, [l["sport"] for l in target["legs"]] if target else P["sports"])
        return {str(d): r for d, r in roles.items()}

    def _building(self, target):
        """What the plan is for, in a line: a race, a goal or neither."""
        gl = self._plan_goals()
        if gl:
            label = " + ".join(f"{goal_title(g)} {goal_fmt(g, g['target'])}" for g in gl)
            return dict(kind="goal", label=label, date=max(g["by_date"] or "" for g in gl))
        if target:
            return dict(kind="race", label=target["name"], date=target["date"])
        return dict(kind="open", label="", date="")

    @_locked
    def restart_plan(self):
        P["plan_start"] = dt.date.today().isoformat()
        self._save()
        return dict(ok=True)

    @_locked
    def set_plan_race(self, rid):
        was = {k: P[k] for k in ("plan_race", "plan_goal")}
        P.update(plan_race=next((r["uid"] for r in self._races() if r["id"] == int(rid or 0)), ""), plan_goal="")
        self._save()
        return dict(ok=True, undo=self._remember("plan_weeks", [], profile=was, label="Changed the plan target"))

    @_locked
    def set_plan_goal(self, uid):
        """Build the plan toward a goal instead of a race ("" goes back to the race)."""
        if uid and not any(g["uid"] == uid for g in self._goals()):
            return dict(ok=False, error="That goal no longer exists")
        was = {k: P[k] for k in ("plan_race", "plan_goal")}
        P.update(plan_goal=uid or "", plan_race="" if uid else P["plan_race"])
        self._save()
        return dict(ok=True, undo=self._remember("plan_weeks", [], profile=was, label="Changed the plan target"))

    @_locked
    def toggle_plan_goal(self, uid):
        """Add a goal to the ones the plan builds toward, or take it off again. Several can be built toward at once:
        the plan leans on all their sports and gives each its own test."""
        if not any(g["uid"] == uid for g in self._goals()):
            return dict(ok=False, error="That goal no longer exists")
        was = {k: P[k] for k in ("plan_race", "plan_goal")}
        have = goal_uids(P)
        now = [u for u in have if u != uid] if uid in have else [*have, uid]
        P.update(plan_goal=",".join(now), plan_race="" if now else P["plan_race"])
        self._save()
        label = "Added a goal to the plan" if uid in now else "Took a goal off the plan"
        undo = self._remember("plan_weeks", [], profile=was, label=label)
        return dict(ok=True, on=uid in now, count=len(now), undo=undo)

    # ---- plan edits: the athlete moves, pins, skips and adds sessions; the generator rebuilds around them
    def _remember(self, table, before, created=(), profile=None, label=""):
        """Undo token for a change that is not a delete: `before` rows are put back, `created` uids removed,
        and `profile` keys restored."""
        return self._stash(
            table, before, profile, list(created), label or f"Changed {UNDO_NOUN.get(table, table)}"
        )

    def _find(self, ref):
        weeks = self._plan()[1]
        sess = next((s for w in weeks for s in w["sessions"] if isinstance(ref, str) and s[5] == ref), None)
        return sess, weeks

    def _put_edit(self, ref, sess, label="", **f):
        """Change the edit behind `ref`, or start one over the generated session `sess`. Returns an undo token."""
        mine = ref.startswith("e:")
        old = self._db.execute(
            f"SELECT * FROM plan_edits WHERE {'uid' if mine else 'src'}=?", (ref[2:] if mine else ref,)
        ).fetchone()
        if old:
            self._db.execute(
                f"UPDATE plan_edits SET {', '.join(k + '=?' for k in f)} WHERE uid=?", [*f.values(), old["uid"]]
            )
            token = self._remember("plan_edits", [dict(old)], label=label)
        else:
            uid = uuid.uuid4().hex
            row = {**dict(uid=uid, src=ref, date=sess[0].isoformat(), pinned=0), **f}
            self._db.execute(
                f"INSERT INTO plan_edits({','.join(row)}) VALUES({','.join('?' * len(row))})", list(row.values())
            )
            token = self._remember("plan_edits", [], [uid], label=label)
        self._db.commit()
        return token

    @_locked
    def resolve_orphan(self, uid):
        """Drop an edit that no longer matches any session in the plan (undoable)."""
        return self._take("plan_edits", "uid", [uid])

    @_locked
    def move_session(self, ref, date):
        try:
            day = dt.date.fromisoformat(date)
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick a day")
        sess, weeks = self._find(ref)
        if not sess or sess[1] == "Race":
            return dict(ok=False, error="That session isn't in the plan any more")
        if any(s[1] == "Race" and s[0] == day for w in weeks for s in w["sessions"]):
            return dict(ok=False, error="That's race day")
        label = f"Moved {sess[1]} to {day:%a %b} {day.day}"
        if sched_uid(ref):
            row = self._db.execute("SELECT * FROM scheduled WHERE uid=?", (sched_uid(ref),)).fetchone()
            self._db.execute("UPDATE scheduled SET date=? WHERE uid=?", (day.isoformat(), row["uid"]))
            self._db.commit()
            return dict(ok=True, undo=self._remember("scheduled", [dict(row)], label=label))
        return dict(ok=True, undo=self._put_edit(ref, sess, label, date=day.isoformat()))

    @_locked
    def pin_session(self, ref, on=True):
        sess, _ = self._find(ref)
        if not sess or sess[1] == "Race" or sched_uid(ref):
            return dict(ok=False, error="Only the plan's own sessions can be pinned: yours already stay put")
        label = f"{'Pinned' if on else 'Unpinned'} {sess[1]}"
        return dict(ok=True, undo=self._put_edit(ref, sess, label, pinned=int(bool(on))))

    @_locked
    def skip_session(self, ref):
        sess, _ = self._find(ref)
        if not sess or sess[1] == "Race":
            return dict(ok=False, error="That session isn't in the plan any more")
        if sched_uid(ref):
            return self._take("scheduled", "uid", [sched_uid(ref)], label=f"Skipped {sess[1]}")
        return dict(ok=True, undo=self._put_edit(ref, sess, f"Skipped {sess[1]}", date=None))

    @_locked
    def unshelve(self, uid, date):
        """Put a set-aside session on `date`."""
        try:
            day = dt.date.fromisoformat(date)
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick a day")
        row = self._db.execute("SELECT * FROM plan_edits WHERE uid=? AND date IS NULL", (uid,)).fetchone()
        if not row:
            return dict(ok=False, error="That session isn't on the shelf any more")
        weeks = self._plan()[1]
        if not any(w["start"] <= day < w["start"] + 7 * ONE for w in weeks):
            return dict(ok=False, error="That day is outside the plan")
        if any(s[1] == "Race" and s[0] == day for w in weeks for s in w["sessions"]):
            return dict(ok=False, error="That's race day")
        self._db.execute("UPDATE plan_edits SET date=? WHERE uid=?", (day.isoformat(), uid))
        self._db.commit()
        label = f"Put a session back on {day:%a %b} {day.day}"
        return dict(ok=True, undo=self._remember("plan_edits", [dict(row)], label=label))

    @_locked
    def discard_shelved(self, uid):
        """Let go of a session the athlete added and then set aside. The plan's own stay on the shelf."""
        row = self._db.execute("SELECT src FROM plan_edits WHERE uid=? AND date IS NULL", (uid,)).fetchone()
        if not row or row["src"]:
            return dict(ok=False, error="Only sessions you added can be thrown away")
        return self._take("plan_edits", "uid", [uid], label="Threw away a session")

    @_locked
    def swap_sessions(self, a, b):
        """Trade the days of two sessions. One undo takes both back."""
        sa, _ = self._find(a)
        sb, _ = self._find(b)
        if not sa or not sb or "Race" in (sa[1], sb[1]):
            return dict(ok=False, error="That session isn't in the plan any more")
        if sa[0] == sb[0]:
            return dict(ok=True, undo=None)
        label = f"Swapped {sa[1]} and {sb[1]}"
        tokens = []
        for ref, day in ((b, sa[0]), (a, sb[0])):
            r = self.move_session(ref, day.isoformat())
            if not r.get("ok"):
                self.undo(tokens)
                return r
            tokens.append(r["undo"])
        return dict(ok=True, undo=self._group(tokens, label))

    @_locked
    def reset_session(self, ref):
        """Drop the edit behind an "e:" session: the plan's own session comes back, or the added one goes."""
        if not isinstance(ref, str) or not ref.startswith("e:"):
            return dict(ok=False, error="That session hasn't been changed")
        return self._take("plan_edits", "uid", [ref[2:]])

    def _insert_edit(self, day, sport, dur, tss, desc, group=None, src=None):
        uid = uuid.uuid4().hex
        self._db.execute(
            "INSERT INTO plan_edits(uid, src, date, sport, dur_s, tss, desc, pinned, group_info) "
            "VALUES(?,?,?,?,?,?,?,0,?)",
            (uid, src, day, sport, dur, tss, desc, group),
        )
        return uid

    @_locked
    def add_session(self, f):
        try:
            day = dt.date.fromisoformat(f.get("date") or "").isoformat()
            dur = float(f.get("dur_s") or float(f.get("h") or 0) * 3600 + float(f.get("m") or 0) * 60)
            tss = float(f["tss"]) if f.get("tss") not in (None, "") else None
        except (ValueError, TypeError):
            return dict(ok=False, error="Check the day, duration and load")
        sport = f.get("sport")
        if sport not in ALL_SPORTS or dur <= 0:
            return dict(ok=False, error="Pick a sport and enter a duration")
        desc, group = ((f.get(k) or "").strip() or None for k in ("desc", "group_info"))
        uid = self._insert_edit(day, sport, dur, tss, desc, group)
        self._db.commit()
        return dict(ok=True, ref="e:" + uid, undo=self._remember("plan_edits", [], [uid]))

    @_locked
    def session_variants(self, ref):
        sess, _ = self._find(ref)
        if not sess:
            return dict(ok=False, error="That session isn't in the plan any more", variants=[])
        return dict(
            ok=True,
            variants=[dict(v, dur=hms(v["dur_s"]), tss=round(v["tss"])) for v in variants_of(sess)],
        )

    @_locked
    def apply_variant(self, ref, key):
        sess, _ = self._find(ref)
        v = next((v for v in variants_of(sess) if v["key"] == key), None) if sess else None
        if not v:
            return dict(ok=False, error="That option isn't available for this session")
        return dict(ok=True, undo=self._put_edit(ref, sess, dur_s=v["dur_s"], tss=v["tss"], desc=v["desc"]))

    @_locked
    def fit_session(self, ref, minutes):
        """The session in N minutes instead, as hard as it can honestly be."""
        sess, _ = self._find(ref)
        try:
            dur = float(minutes) * 60
        except (TypeError, ValueError):
            dur = 0
        if not sess or sess[1] in ("Race", "Rest") or sess[2] <= 0:
            return dict(ok=False, error="That session isn't in the plan any more")
        if not 300 <= dur <= 6 * 3600:
            return dict(ok=False, error="Enter a time between 5 minutes and 6 hours")
        dur, tss = reshape(sess, dur)
        desc = f"Short on time: {dur / 60:.0f} min. Planned: {planned_text(sess[4])}"
        return dict(ok=True, undo=self._put_edit(ref, sess, dur_s=dur, tss=tss, desc=desc))

    @_locked
    def copy_session(self, ref, date):
        sess, weeks = self._find(ref)
        try:
            day = dt.date.fromisoformat(date)
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick a day")
        if not sess or sess[1] in ("Race", "Rest"):
            return dict(ok=False, error="That session isn't in the plan any more")
        if any(s[1] == "Race" and s[0] == day for w in weeks for s in w["sessions"]):
            return dict(ok=False, error="That's race day")
        uid = self._insert_edit(day.isoformat(), sess[1], sess[2], sess[3], sess[4])
        self._db.commit()
        return dict(ok=True, ref="e:" + uid, undo=self._remember("plan_edits", [], [uid]))

    @_locked
    def copy_week(self, src, dst):
        """Lay one week's sessions over another's: the target's own sessions step aside, races and past days stay."""
        try:
            a, b = (dt.date.fromisoformat(x) for x in (src, dst))
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick two weeks")
        weeks = self._plan()[1]
        wa = next((w for w in weeks if w["start"] == a), None)
        wb = next((w for w in weeks if w["start"] == b), None)
        if not wa or not wb or a == b:
            return dict(ok=False, error="Pick two different weeks in the plan")
        today, made = dt.date.today(), []
        races = {s[0] for s in wb["sessions"] if s[1] == "Race"}
        for s in wb["sessions"]:  # the plan's own sessions in the target week step aside
            if s[0] >= today and s[1] != "Race" and isinstance(s[5], str) and s[5].startswith("p:"):
                made.append(self._insert_edit(None, None, None, None, None, group="copy", src=s[5]))
        for s in wa["sessions"]:
            day = b + (s[0] - a)
            if s[1] not in ("Race", "Rest", "Mobility") and day >= today and day not in races:
                made.append(self._insert_edit(day.isoformat(), s[1], s[2], s[3], planned_text(s[4])))
        self._db.commit()
        return dict(ok=True, n=len(made), undo=self._remember("plan_edits", [], made))

    # ---- saved sessions (the interval builder's setups) that can be dragged onto any day
    def _templates(self):
        out = []
        for r in self._db.execute("SELECT * FROM session_templates ORDER BY name COLLATE NOCASE"):
            cfg = json.loads(r["cfg"] or "{}")
            dur, tss = template_load(cfg, P)
            out.append(
                dict(
                    uid=r["uid"], name=r["name"], sport=cfg.get("sport") or "Run", cfg=cfg, dur_s=dur, dur=hms(dur),
                    tss=round(tss), desc=template_desc(cfg),
                )
            )
        return out

    @_locked
    def templates(self):
        return dict(items=self._templates())

    @_locked
    def save_template(self, f):
        cfg, name = dict(f.get("cfg") or {}), (f.get("name") or "").strip()
        if not name:
            return dict(ok=False, error="Give the session a name")
        try:
            if cfg.get("sport") not in ALL_SPORTS or int(cfg.get("reps") or 0) < 1:
                raise ValueError
            dur, _ = template_load(cfg, P)
            if dur <= 0:
                raise ValueError
        except (ValueError, TypeError, ZeroDivisionError):
            return dict(ok=False, error="Check the sport, reps and times")
        if f.get("uid"):
            self._db.execute(
                "UPDATE session_templates SET name=?, cfg=? WHERE uid=?", (name, json.dumps(cfg), f["uid"])
            )
        else:
            self._db.execute("INSERT INTO session_templates(name, cfg) VALUES(?,?)", (name, json.dumps(cfg)))
        self._db.commit()
        return dict(ok=True)

    @_locked
    def delete_template(self, uid):
        return self._take("session_templates", "uid", [uid])

    @_locked
    def add_template(self, uid, date):
        t = next((x for x in self._templates() if x["uid"] == uid), None)
        if not t:
            return dict(ok=False, error="That saved session is gone")
        return self.add_session(
            dict(date=date, sport=t["sport"], dur_s=t["dur_s"], tss=t["tss"], desc=f"{t['name']}: {t['desc']}")
        )

    @_locked
    def set_lock(self, date, kind, note=""):
        try:
            day = dt.date.fromisoformat(date).isoformat()
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick a day")
        if kind not in LOCK_KINDS:
            return dict(ok=False, error="Pick what kind of day it is")
        old = [dict(r) for r in self._db.execute("SELECT * FROM day_locks WHERE date=?", (day,))]
        if old:
            self._db.execute("UPDATE day_locks SET kind=?, note=? WHERE date=?", (kind, (note or "").strip(), day))
            token = self._remember("day_locks", old)
        else:
            uid = uuid.uuid4().hex
            self._db.execute(
                "INSERT INTO day_locks(uid, date, kind, note) VALUES(?,?,?,?)", (uid, day, kind, (note or "").strip())
            )
            token = self._remember("day_locks", [], [uid])
        self._db.commit()
        return dict(ok=True, undo=token)

    @_locked
    def block_days(self, dates, kind, note=""):
        """Block a run of days in one go: one undo for all of them."""
        tokens = []
        for d in list(dates)[:60]:
            r = self.set_lock(d, kind, note)
            if not r.get("ok"):
                self.undo(tokens)
                return r
            tokens.append(r["undo"])
        return dict(ok=True, undo=self._group(tokens, f"Blocked {len(tokens)} days"))

    @_locked
    def delete_lock(self, date):
        return self._take("day_locks", "date", [date])

    @_locked
    def set_week(self, start, mode="Normal", budget_h=None):
        try:
            a = dt.date.fromisoformat(start)
            budget = float(budget_h) if budget_h not in (None, "") else None
            if a.weekday() != 0 or mode not in WEEK_MODES or (budget is not None and not 0.5 <= budget <= 40):
                raise ValueError
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick a week, a mode, and an hours budget between 0.5 and 40")
        key = a.isoformat()
        old = [dict(r) for r in self._db.execute("SELECT * FROM plan_weeks WHERE start=?", (key,))]
        if mode == "Normal" and budget is None:
            return self._take("plan_weeks", "start", [key]) if old else dict(ok=True, undo=None)
        if old:
            self._db.execute("UPDATE plan_weeks SET mode=?, budget_h=? WHERE start=?", (mode, budget, key))
            token = self._remember("plan_weeks", old)
        else:
            uid = uuid.uuid4().hex
            self._db.execute(
                "INSERT INTO plan_weeks(uid, start, mode, budget_h) VALUES(?,?,?,?)", (uid, key, mode, budget)
            )
            token = self._remember("plan_weeks", [], [uid])
        self._db.commit()
        return dict(ok=True, undo=token)

    @_locked
    def save_plan_tuning(self, f):
        """Any of the plan-shaping settings (see TUNING_KEYS); the ones you leave out stay as they are."""
        new, bad = clean_tuning(f)
        if bad:
            return dict(ok=False, error=bad)
        was = {k: P[k] for k in TUNING_KEYS}
        P.update(new)
        self._save()
        return dict(ok=True, undo=self._remember("plan_weeks", [], profile=was))

    @_locked
    def form_on(self, date):
        """Fitness, fatigue and form on any day from the start of the log to race eve, with what that feels like."""
        try:
            d = dt.date.fromisoformat(date)
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick a day")
        series = self._series()
        target, weeks = self._plan(series)
        known = series if d <= dt.date.today() else self._projection(target, weeks, series)
        row = next((r for r in known if r[0] == d), None)
        if not row:
            return dict(ok=False, error="There's no projection for that day: it runs to the day before your race")
        return dict(ok=True, ctl=round(row[1], 1), atl=round(row[2], 1), tsb=round(row[3], 1), label=form_label(row[3]))

    def _suggestions(self):
        """One-tap fixes the plan could use right now, each option with what it does to race day. At most four."""
        today = dt.date.today()
        rows, series = self._workouts(), self._series()
        sess = [x for w in self._plan(series)[1] for x in w["sessions"]]
        mine = lambda x: isinstance(x[5], str) and x[5][:2] in ("p:", "e:")
        train = lambda x: x[1] not in ("Race", "Rest", "Mobility", "Strength") and x[2]
        hard = lambda x: train(x) and is_hard(x)
        shut = {l["date"] for l in self._locks()} | {x[0].isoformat() for x in sess if x[1] == "Race"}
        day = lambda k: today + dt.timedelta(days=k)
        busy = lambda d: any(y[0] == d and train(y) for y in sess)
        # a day takes a session when it is open, unblocked, and has no hard session on it or next to it
        free = lambda d: d >= today and d.isoformat() not in shut
        room = lambda d: free(d) and not any(hard(y) and abs((y[0] - d).days) <= 1 for y in sess)
        move = lambda x, d: dict(edits=[dict(ref=x[5], date=d.isoformat())])
        label = lambda d: f"{d:%a} {d:%b} {d.day}"
        wd = lambda i: dt.date(2024, 1, 1 + i).strftime("%A")  # 2024-01-01 is a Monday
        out = []

        def card(kind, title, why, *opts):
            options = []
            for text, change in opts:
                wi = self.what_if(change)
                options.append(dict(label=text, change=change, delta=wi["delta"], warnings=wi["warnings"]))
            out.append(dict(kind=kind, title=title, why=why, options=options))

        began = dt.date.fromisoformat(P["plan_start"])
        # sessions missed while hurt or ill were meant to be missed; offering to make them up undoes the plan's caution
        hurt = bool(active_on(self._issues(), today))
        for back in () if hurt else (1, 2, 3):  # the most recent key session that went unlogged, since the plan began
            d = day(-back)
            if d < began:
                break
            miss = [x for x in not_done([x for x in sess if x[0] == d], rows, d) if mine(x) and train(x) and x[3] >= 40]
            if miss:
                x = max(miss, key=lambda m: m[3])
                spare = next((day(k) for k in range(7) if free(day(k)) and not busy(day(k))), None)
                opts = [("Skip it", dict(edits=[dict(ref=x[5], date=None)]))]
                if spare:  # the what-if warns when that lands next to another hard day
                    opts.insert(0, (f"Move to {label(spare)}", move(x, spare)))
                why = f"A load of {round(x[3])} planned, nothing recorded."
                card("missed", f"{x[1]} on {d:%a} wasn't logged", why, *opts)
                break

        by = {}
        for r in self._wellness()[:56]:
            v = [r[k] for k in ("soreness", "stress", "fatigue") if r[k]]
            if v:
                by.setdefault(dt.date.fromisoformat(r["date"]).weekday(), []).append(sum(v) / len(v))
        avg = {k: sum(v) / len(v) for k, v in by.items() if len(v) >= 3}
        if len(avg) >= 5 and max(avg.values()) - min(avg.values()) >= 0.7:
            worst = max(avg, key=avg.get)
            ahead = [x for x in sess if today < x[0] <= day(14) and x[0].weekday() == worst and mine(x) and hard(x)]
            x = ahead[0] if ahead else None
            monday = x[0] - dt.timedelta(days=x[0].weekday()) if x else None
            better = lambda d: d > today and d.weekday() in avg and avg[d.weekday()] < avg[worst] - 0.4 and room(d)
            cand = [d for d in (monday + dt.timedelta(days=k) for k in range(7)) if better(d)] if x else []
            if cand:
                to = min(cand, key=lambda d: avg[d.weekday()])
                why = f"Your check-ins run worst on {wd(worst)}s. {wd(to.weekday())} is usually better."
                card("energy", f"{wd(worst)}s are your flattest day", why, (f"Move {x[1]} to {label(to)}", move(x, to)))

        if self._wx:  # the outdoor session with the worst weather this week, and a clearly better day for it
            worst = None
            for x in sess:
                if today <= x[0] <= day(5) and mine(x) and train(x) and x[1] in OUTDOOR and not_done([x], rows, x[0]):
                    start = at(x[0], self._scheduled_time(x))
                    w = wx_during(self._wx, start, start + dt.timedelta(seconds=x[2]))
                    if w and (not worst or wx_score(w) > worst[0]):
                        worst = (wx_score(w), x, w)
            if worst and worst[0] >= 6:
                _, x, w = worst
                tries = []  # a spare day, or an easy session on a clearer day to trade places with
                for d in (d for d in map(day, range(6)) if d != x[0] and free(d)):
                    b, there = best_window(self._wx, d, x[2]), [y for y in sess if y[0] == d and train(y)]
                    if not b or b[0] > worst[0] - 6:
                        continue
                    if not there:
                        tries.append((b[0], d, b, None))
                    elif len(there) == 1 and d > today and mine(there[0]) and not hard(there[0]):
                        tries.append((b[0] + 1, d, b, there[0]))
                if tries:
                    _, d, b, y = min(tries, key=lambda t: t[0])
                    change = move(x, d)
                    if y:
                        change["edits"] += move(y, x[0])["edits"]
                    text = f"Swap with {d:%a}'s {y[1]}" if y else f"Move to {label(d)}"
                    why = f"{wx_short(w)} then; {d:%a} is {wx_short(b[2])}."
                    card("weather", f"{x[1]} on {x[0]:%a} looks rough", why, (text, change))

        cur = today - dt.timedelta(days=today.weekday())
        tgt, all_w = self._plan(series)
        weeks_ = [w for w in all_w if w["start"] < cur][-6:]
        first = weeks_[0]["start"].isoformat() if weeks_ else ""
        logging = first and any(r["date"] >= first for r in rows)  # no logging at all isn't a pattern
        if len(weeks_) >= 5 and logging and not self._weeks_cfg():
            miss, plan_n = {}, {}
            for w in weeks_:
                for k in range(7):
                    d = w["start"] + dt.timedelta(days=k)
                    day_s = [x for x in w["sessions"] if x[0] == d and mine(x) and train(x)]
                    if day_s:
                        plan_n[k] = plan_n.get(k, 0) + 1
                        miss[k] = miss.get(k, 0) + (1 if not_done(day_s, rows, d) == day_s else 0)
            bad = [k for k in plan_n if plan_n[k] >= 4 and miss.get(k, 0) >= plan_n[k] - 1 and miss.get(k, 0) >= 4]
            if bad:
                k = max(bad, key=lambda x: miss[x])
                shape = self._shape_now(tgt)
                if sum(1 for r in shape.values() if r != "rest") > 3 and shape[str(k)] not in ("rest", "long"):
                    new = dict(shape, **{str(k): "rest"})
                    why = f"{miss[k]} of the last {plan_n[k]} {wd(k)} sessions went unlogged."
                    card("rhythm", f"{wd(k)} isn't working for you", why,
                         (f"Make {wd(k)} a rest day", dict(profile=dict(week_shape=new))))
        night = next((r for r in self._wellness()[:2] if r["sleep_h"] and r["date"] >= (today - ONE).isoformat()), None)
        if night and night["sleep_h"] < sleep_goal(P) - 1.5:
            todo = [x for x in not_done([x for x in sess if x[0] == today], rows, today) if mine(x) and hard(x)]
            x = todo[0] if todo else None
            if x:
                tss = round(x[2] / 3600 * 0.65**2 * 100, 1)
                easy = dict(edits=[dict(ref=x[5], tss=tss, desc="Easy aerobic, Z2 only: short sleep last night.")])
                title = f"You slept {night['sleep_h']:.1f} h"
                card("sleep", title, f"Today's {x[1]} is a hard one.", ("Make it easy", easy))
        return out[:4]

    @_locked
    def status_now(self):
        """Read-only: what the athlete's body and kit are asking for right now, one short item each, for the chips in
        the header of every page. Each item says where to go to deal with it."""
        today = dt.date.today()
        rows, items = self._workouts(), []
        rec = recovery_clock(rows, P, ctl=self._series()[-1][1])
        if rec["hours"] >= 1:
            big = rec["items"][0] if rec["items"] else None
            more = f" The biggest part is your {big['sport']} from {big['date']}." if big else ""
            items.append(dict(kind="recovery", text=f"Recovery {rec['hours']:g} h", go="coach", level=(
                "bad" if rec["hours"] >= 24 else "warn" if rec["hours"] >= 8 else "ok"), until=rec["until"],
                tip=f"Recent sessions still owe you this much.{more}"))
        for i in active_on(self._issues(), today):
            day = (today - dt.date.fromisoformat(i["start"])).days + 1
            tip = i["effect"][0].upper() + i["effect"][1:] + "."
            items.append(dict(kind="issue", text=f"{i['name']} · day {day}", go="issues", level="warn", tip=tip,
                              issue=i["kind"]))
        totals = self._gear_totals()
        for g in self._gear():
            v = self._gear_view(g, totals) if g["active"] else None
            if v and v["warn"]:
                left = "past" if v["warn"] == "bad" else "close to"
                items.append(dict(kind="gear", text=f"{g['name']} {v['pct']}%", go="profile", level=v["warn"],
                                  tip=f"{g['name']} is {left} its retire-at distance ({v['dist']} of {v['retire']})."))
        key = (len(rows), rows[0]["id"] if rows else 0, P["run_thr_pace"], P["ftp"], P["css"], P["lthr"])
        if key != getattr(self, "_drift_key", None):  # records() is not cheap and this runs on every page
            self._drift_key = key
            self._drift = (
                threshold_drift(P, records(rows, self._races(forecast=False), P), _FTP_FLOOR[0], rows) if rows else []
            )
        for x in self._drift:
            items.append(dict(kind="drift", text=f"{x['what']} may be low", go="coach", level="info",
                              tip=f"{x['why']} Suggested: {x['suggested']} (now {x['now']})."))
        return dict(ok=True, items=items)

    # ---- plain words
    @_locked
    def say(self, text):
        """Read-only: what a plain sentence means, best reading first. Each reading is a card: `do` is the call that
        carries it out ([button, method, *args]), `open` the form to finish it in; an answer has neither."""
        text = str(text or "").strip()
        out, today = [], dt.date.today()
        for read in SAY_READERS if text else ():
            try:
                c = read(self, text, today)
            except (ValueError, KeyError, IndexError, OverflowError, ZeroDivisionError, TypeError):
                c = None  # an odd sentence is not an error: the other readers still get their turn
            if c:
                out += [c] + ([c.pop("also")] if c.get("also") else [])
        out.sort(key=lambda c: -c["score"])
        # a second reading is only worth showing when it is a real contender
        out = [c for c in out if c["score"] >= max(0.5, out[0]["score"] - 0.36)][:3] if out else []
        if out and out[0]["kind"] == "explain":
            out = out[:1]
        by = {w["id"]: w for w in self._workouts()} if any(c.get("rows") for c in out) else {}
        for c in out:
            if c.get("rows"):
                c["rows"] = [self._wrow(by[i]) for i in c["rows"] if i in by]
        return dict(ok=True, cards=out, found=self._found(text))

    def _found(self, text, limit=5):
        """Races, workouts, saved sessions and gear whose own words contain the search."""
        q = [x for x in re.split(r"\W+", text.lower()) if len(x) > 2]
        if not q:
            return []
        hit = lambda *s: all(x in " ".join(str(y or "") for y in s).lower() for x in q)
        out = [dict(kind="race", id=r["id"], title=r["name"], sub=_nice_date(dt.date.fromisoformat(r["date"])))
               for r in self._races(forecast=False) if hit(r["name"], r["preset"])]
        out += [dict(kind="template", id=t["uid"], title=t["name"], sub="Saved session")
                for t in self.templates()["items"] if hit(t["name"])]
        out += [dict(kind="gear", id=g["id"], title=g["name"], sub="Gear") for g in self._gear() if hit(g["name"])]
        for w in self._workouts():
            if len(out) >= limit:
                break
            if w["notes"] and hit(w["notes"]):
                note = w["notes"]
                at = max(0, note.lower().find(q[0]) - 20)
                out.append(dict(kind="workout", id=w["id"], sport=w["sport"],
                                title=("…" if at else "") + note[at:at + 60],
                                sub=f"{w['sport']} · {_nice_date(dt.date.fromisoformat(w['date']))}"))
        return out[:limit]

    @_locked
    def say_hints(self):
        """Read-only: what the box offers before anything is typed: the things this athlete most likely came to do."""
        today, rows, now = dt.date.today(), self._workouts(), []
        todo = not_done([s for x in self._plan()[1] for s in x["sessions"]
                         if s[0] == today and s[1] not in ("Race", "Rest", "Mobility")], rows, today)
        for s in todo[:2]:
            now.append(dict(icon="check", sport=s[1], label=f"I did today's {sess_name(s)}", sub=_hm(s[2]),
                            say=f"done today's {_IN_SPORT.get(s[1], 'session')}"))
        if not any(r["date"] == today.isoformat() for r in self._wellness()[:3]):
            now.append(dict(icon="heart", label="Morning check-in", sub="Ten seconds", open=["checkin", {}]))
        if today.weekday() in (0, 6) and rows:
            now.append(dict(icon="cal", label="How did the week go?", sub="",
                            say="how was this week" if today.weekday() == 6 else "how was last week"))
        done = {r["sport"] for r in rows if r["date"] == today.isoformat()}
        same = next((r for k in (7, 14, 21) for r in rows if r["date"] == (today - k * ONE).isoformat()
                     and r["sport"] not in done and r["dur_s"] and r["sport"] not in {s[1] for s in todo}), None)
        if same:
            e = dict(date=today.isoformat(), sport=same["sport"], h=int(same["dur_s"] // 3600) or "",
                     m=int(same["dur_s"] % 3600 // 60), s="", indoor=bool(same["indoor"]),
                     dist=leg_dist_ui(same["sport"], round(same["dist_km"], 2)) if same["dist_km"] else "")
            d = dt.date.fromisoformat(same["date"])
            now.append(dict(icon="refresh", sport=same["sport"], open=["workout", e], sub=_hm(same["dur_s"]),
                            label=f"Same {_IN_SPORT.get(same['sport'], 'session')} as {d:%A} {d.day} {d:%b}"))
        km = lambda k: f"{k / KM_MI:.0f} miles" if imp() else f"{k}k"
        first = next((s for s in ("Run", "Bike", "Swim") if s in P["sports"]), "Run")
        eg = [{"Run": f"Ran {km(8)} in 42 min, felt easy", "Bike": f"Rode {km(40)} in 1h25 at 190 W",
               "Swim": "Swam 2000 m in 38 min"}[first],
              "Move tomorrow to Friday" if today.weekday() < 3 else "Skip tomorrow",
              "Slept 7.5, legs a bit sore", {"Run": "How far did I run last month?",
                                             "Bike": "How far did I ride last month?",
                                             "Swim": "How far did I swim last month?"}[first],
              "Only 40 minutes today", f"No training {(today + 9 * ONE).day} to {(today + 12 * ONE).day} "
                                       f"{today + 12 * ONE:%b}"
              if (today + 9 * ONE).month == (today + 12 * ONE).month else "No training this weekend",
              "What is form?", "Longest ride this year" if "Bike" in P["sports"] else "Longest run this year"]
        return dict(ok=True, now=now[:4], eg=eg)

    @_locked
    def settings_index(self):
        """Read-only: every setting by name with the page it is edited on. They sit on the page they affect: the right
        place to change them, and the wrong place to look for them."""
        at = dict.fromkeys(TUNING_KEYS, "plan")
        for page, keys in (("zones", THRESHOLD_KEYS), ("nutrition", NUTRITION_KEYS),
                           ("life", (*SLEEP_KEYS, *NOTIFY_KEYS)), *(("profile", keys) for _, keys in PROFILE_SECTIONS)):
            at.update(dict.fromkeys(keys, page))
        return dict(ok=True, items=[dict(key=k, label=m[0], help=m[2], page=at[k]) for k, m in PROFILE_META.items()
                                    if k in at])

    @_locked
    def watch_plan(self, days=7, alerts="auto"):
        """Read-only: the next days' open sessions as structured workouts, for the Workout app on a watch. `alerts` is
        what it buzzes about: "target" (pace or power), "hr", "none", or "auto", which is the target except on a bike
        with no power meter, where a power range could never be met."""
        today, out = dt.date.today(), []
        rows = self._workouts()
        since = (today - 90 * ONE).isoformat()
        meter = any(r["sport"] == "Bike" and r["avg_w"] and r["est_w"] is None and r["date"] >= since for r in rows)
        try:
            hh, mm = clock(P.get("train_time") or "07:00")
        except ValueError:
            hh, mm = 7, 0
        for w in self._plan()[1]:
            for s in w["sessions"]:
                if not today <= s[0] < today + ONE * int(days) or not s[2] or s[1] not in WATCH_SPORTS:
                    continue
                if s[0] == today and s not in not_done([s], rows, today):
                    continue
                mode = alerts if alerts != "auto" else "hr" if s[1] == "Bike" and not meter else "target"
                blocks = [dict(n=b["n"], steps=[dict({k: x[k] for k in ("kind", "secs", "m") if k in x},
                                                     **watch_alert(P, s[1], x, mode)) for x in b["steps"]])
                          for b in session_steps(s[4], s[1], s[2])]
                warm = blocks.pop(0)["steps"][0] if len(blocks) > 1 and blocks[0]["steps"][0]["kind"] == "warm" else None
                cool = blocks.pop()["steps"][0] if len(blocks) > 1 and blocks[-1]["steps"][0]["kind"] == "cool" else None
                body = dict(date=s[0].isoformat(), time=f"{hh:02d}:{mm:02d}", title=sess_name(s)[:40], sport=s[1],
                            indoor=s[1] == "Swim", warm=warm, blocks=blocks, cool=cool)
                body["id"] = str(uuid.uuid5(uuid.NAMESPACE_URL, f"{s[5]}|{json.dumps(body, sort_keys=True)}")).upper()
                out.append(body)
        out.sort(key=lambda x: (x["date"], x["title"]))
        return dict(ok=True, items=out, meter=meter)

    @_locked
    def widget_snapshot(self):
        """Read-only: everything the iPhone's widgets show, small enough to leave in the space they share with the app.
        They can't run this engine, so it covers a week ahead (they turn the day over by themselves) and already holds
        what readiness would be for each answer to "How did you wake up?", which they can ask with the app closed."""
        today = dt.date.today()
        series = self._series()
        _, ctl, atl, tsb = series[-1]
        target, weeks = self._plan(series)
        rows, morning = self._workouts(), self._wellness()
        issues = active_on(self._issues(), today)
        score, notes = readiness(morning, tsb, issues)
        state = load_state(rows, series, P, today, before=load_history(rows, P, today))
        ctx = advice_context(rows, weeks, self._races(forecast=False), today)
        advice = daily_advice(state, score, issues, today, ctx)
        races = {r["date"]: r["name"] for r in self._races() if r["date"] >= today.isoformat()}

        def show(s):
            shape = step_shape(session_steps(s[4], s[1], s[2]), s[1]) if s[2] and s[1] in WATCH_SPORTS else []
            return dict(sport=s[1], title=sess_name(s)[:40], mins=round(s[2] / 60), desc=planned_text(s[4] or "")[:160],
                        shape=shape[:60])

        kind = lambda v: None if v is None else "ok" if v >= 80 else "warn" if v >= 60 else "bad"
        checked = any(r["date"] == today.isoformat() for r in morning[:3])
        blank = dict.fromkeys(("rhr", "hrv", "sleep_h", "soreness", "stress", "fatigue", *NIGHT_KINDS.values()))
        days, fit, tired = [], ctl, atl
        for i in range(7):
            day = today + ONE * i
            planned = [s for w in weeks for s in w["sessions"] if s[0] == day]
            left = coached_today(P, not_done(planned, rows, day), advice, state, day) if i == 0 else planned
            done = [w for w in rows if w["date"] == day.isoformat()] if i == 0 else []
            if i:  # that morning's form, if the plan is followed until then
                _, fit, tired, _ = pmc({}, day, day, fit, tired)[-1]
            feels = []
            for key, (label, said) in FEELS.items() if i or not checked else ():
                row = blank | dict(date=day.isoformat()) | said
                d = readiness_detail([row, *morning], fit - tired, issues, today=day)
                feels.append(dict(key=key, label=label, score=d["score"], kind=kind(d["score"])))
            days.append(dict(
                date=day.isoformat(), race=races.get(day.isoformat()), planned=bool(planned), feels=feels,
                items=[show(s) for s in left if s[1] not in ("Rest", "Race")][:3],
                done=[dict(sport=w["sport"], mins=round((w["dur_s"] or 0) / 60)) for w in done][:3],
                form=dict(tsb=round(fit - tired), label=form_label(fit - tired).split(" - ")[0])))
            load = sum(s[3] for s in left)
            fit, tired = fit + load / 42, tired + load / 7
        climb = None
        end = target or next(iter(sorted(races)), None) and dict(name=races[min(races)], date=min(races))
        if end and end.get("date", "") >= today.isoformat():
            past = [x[1] for x in series[-42:]]
            ahead = [x[1] for x in self._projection(target, weeks, series)] if target else []
            step = max(1, math.ceil((len(past) + len(ahead)) / 60))
            back = past[::-1][::step][::-1]  # counted back from today, so that today is always one of the points
            climb = dict(name=end["name"], date=end["date"], pts=[round(v, 1) for v in back + ahead[step - 1::step]],
                         now=len(back) - 1, there=round(ahead[-1]) if ahead else None)
        return dict(
            v=2, date=today.isoformat(), days=days, climb=climb, fitness=round(ctl),
            ready=dict(score=score, kind=kind(score), note=notes[0].split(": ", 1)[-1]) if score is not None else None,
        )

    @_locked
    def explain(self, key):
        """Read-only: one of the app's numbers in plain words, with the athlete's own value."""
        x = explain_term(self, key)
        return dict(ok=True, **x) if x else dict(ok=False, error="Nothing written about that yet")

    @_locked
    def save_checkin(self, f):
        """A check-in that only carries what was said: the rest of that morning's row stays as it is. Undoable."""
        date = str(f.get("date") or dt.date.today().isoformat())
        old = self._db.execute("SELECT * FROM wellness WHERE date=?", (date,)).fetchone()
        was = P["weight_kg"]
        if f.get("feel") in FEELS:
            f = {**FEELS[f["feel"]][1], **f}
        if f.get("fill") and old:  # tapped on a widget hours ago: whatever was written down since is the better answer
            f = {k: v for k, v in f.items() if k not in old.keys() or old[k] is None}
        cols = ("weight_kg", "sleep_h", "rhr", "hrv", "soreness", "stress", "fatigue", "mood", "notes")
        # the form shows the whole morning, so what it leaves empty was emptied; a sentence only says what it changes
        full = {} if f.get("whole") or not old else {
            c: to_ui("weight", old[c]) if c == "weight_kg" else old[c] for c in cols if old[c] is not None}
        said = {k: v for k, v in f.items() if k in cols and str(v if v is not None else "").strip()}
        if not said:
            return dict(ok=False, error="Nothing to save yet")
        r = self.save_wellness({**full, **said, "date": date})
        if not r["ok"]:
            return r
        keep = dict(weight_kg=was) if P["weight_kg"] != was else None
        label = "Checked in" if not old else "Changed a check-in"
        # a new row has no earlier version to put back, so undo removes it by its key, the date
        r["undo"] = self._stash("wellness", [dict(old)] if old else [], keep, [] if old else [date], label)
        return r

    @_locked
    def set_value(self, key, value):
        """One profile setting, with an undo (which also takes back the re-scoring a new FTP sets off)."""
        if key not in PROFILE_META:
            return dict(ok=False, error="There is no such setting")
        was, model = P[key], P["hr_model"]
        r = self.save_profile({key: value, "units": value} if key == "units" else {key: value})
        if not r["ok"]:
            return r
        label = f"Set {PROFILE_META[key][0]} to {value}"
        old = {key: was} if P["hr_model"] == model else {key: was, "hr_model": model}
        r["undo"] = self._group([r.get("undo"), self._remember("plan_weeks", [], profile=old, label=label)], label)
        return r

    @_locked
    def export_ics_text(self, weeks=12):
        """The plan for the next `weeks` weeks as an iCalendar file. A session's UID comes from its plan ref, so
        importing it again updates the calendar entry instead of duplicating it."""
        today = dt.date.today()
        last = today + dt.timedelta(weeks=max(1, min(int(weeks), 52)))
        rows = self._db.execute("SELECT uid, src, group_info FROM plan_edits").fetchall()
        groups = {"e:" + r["uid"]: r["group_info"] for r in rows if r["group_info"]}
        origin = {"e:" + r["uid"]: r["src"] for r in rows if r["src"]}  # a moved session keeps its calendar entry
        events = []
        for w in self._plan()[1]:
            for x in w["sessions"]:
                if x[1] in ("Race", "Rest") or not today <= x[0] <= last or not x[2]:
                    continue
                at_ = at(x[0], self._scheduled_time(x))
                text = f"{x[4]}\nLoad {round(x[3])}" if x[4] else f"Load {round(x[3])}"
                where = groups.get(x[5])
                events.append(
                    dict(
                        uid=hashlib.sha1(str(origin.get(x[5]) or x[5] or f"{x[0]}|{x[1]}").encode()).hexdigest()[:20],
                        summary=f"{x[1]} {hms(x[2])}" + (" (group)" if where else ""),
                        time=at_,
                        dur_s=x[2],
                        desc=text + (f"\nGroup: {where}" if where else ""),
                        where=where,
                    )
                )
        for r in self._races():
            if today.isoformat() <= r["date"] <= last.isoformat():
                day = dt.date.fromisoformat(r["date"])
                events.append(dict(uid="race-" + str(r["uid"]), summary=f"Race: {r['name']}", day=day))
        for l in self._locks():
            if today.isoformat() <= l["date"] <= last.isoformat():
                note = f": {l['note']}" if l["note"] else ""
                day = dt.date.fromisoformat(l["date"])
                events.append(dict(uid="lock-" + l["date"], summary=LOCK_KINDS[l["kind"]] + note, day=day))
        return build_ics(events)

    def export_ics(self, weeks=12):
        path = self._save_dialog("training-plan.ics", ("Calendar (*.ics)",))
        if not path:
            return dict(cancelled=True)
        with open(path, "w", newline="", encoding="utf-8") as fh:
            fh.write(self.export_ics_text(weeks))
        return dict(path=path)

    @_locked
    def reset_ics_token(self):
        """A fresh subscribe link; the old one stops working at once."""
        P["ics_token"] = secrets.token_urlsafe(12)
        save_profile(self._db, touch=False)
        return self.hub_status()

    @_locked
    def export_plan_text(self):
        """Everything you've bent the plan with, as a file someone else can import as a scenario."""
        keep = lambda e, k: e[k] is not None or (k == "date" and e["src"])  # a NULL date on a hidden slot is a skip
        change = dict(
            edits=[dict(ref=e["src"] or "", **{k: e[k] for k in EDIT_FIELDS if keep(e, k)}) for e in self._edits()],
            locks=[dict(date=l["date"], kind=l["kind"]) for l in self._locks()],
            weeks=[dict(start=c["start"], mode=c["mode"], budget_h=c["budget_h"]) for c in self._weeks_cfg()],
            # when and with whom you train is yours, not part of a plan you hand someone
            profile={k: P[k] for k in TUNING_KEYS if k not in TUNING_FIELDS and P[k] != DEFAULTS[k]},
        )
        rows = self._db.execute("SELECT name, cfg FROM session_templates")
        tpls = [dict(name=t["name"], cfg=json.loads(t["cfg"])) for t in rows]
        return json.dumps(dict(app=APP_ID, kind="plan", v=1, change=change, templates=tpls), indent=1)

    def export_plan(self):
        path = self._save_dialog("training-plan.json", ("JSON (*.json)",))
        if not path:
            return dict(cancelled=True)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(self.export_plan_text())
        return dict(path=path)

    @_locked
    def import_plan_text(self, text):
        """A plan file arrives as a scenario to review, never straight into the plan. Its sessions' templates are
        added by name when you don't have them."""
        try:
            data = json.loads(text) if len(text) < 2_000_000 else None
            ok = isinstance(data, dict) and data.get("kind") == "plan" and clean_change(data.get("change"))
        except ValueError:
            ok = False
        if not ok:
            return dict(ok=False, error="That isn't a plan file from Massif, or it has nothing in it")
        r = self.save_scenario("Shared plan " + dt.date.today().isoformat(), data["change"])
        have = {t["name"] for t in self._db.execute("SELECT name FROM session_templates")}
        added = 0
        for t in data.get("templates") or []:
            if isinstance(t, dict) and t.get("name") not in have:
                added += bool(self.save_template(dict(name=t.get("name"), cfg=t.get("cfg"))).get("ok"))
        return dict(ok=True, uid=r["uid"], templates=added, undo=r["undo"])

    def import_plan(self):
        import webview

        paths = self._window.create_file_dialog(webview.FileDialog.OPEN, file_types=("JSON (*.json)",))
        if not paths:
            return dict(cancelled=True)
        with open(paths[0], encoding="utf-8") as fh:
            return self.import_plan_text(fh.read())

    @_locked
    def scenarios(self):
        """Saved what-ifs, each with what it would do to race day as the plan stands now."""
        items = []
        for r in self._db.execute("SELECT * FROM scenarios ORDER BY id"):
            try:
                c = clean_change(json.loads(r["change"]))
            except ValueError:
                c = None
            wi = self.what_if(c) if c else None
            items.append(
                dict(
                    uid=r["uid"],
                    name=r["name"],
                    summary=change_summary(c) if c else "",
                    delta=wi and wi["delta"],
                    warnings=wi["warnings"] if wi else [],
                    change=c,
                )
            )
        return dict(ok=True, items=items)

    @_locked
    def save_scenario(self, name, change):
        name, c = (name or "").strip()[:60], clean_change(change)
        if not name or not c:
            return dict(ok=False, error="Give it a name, and change something first")
        uid = uuid.uuid4().hex
        self._db.execute("INSERT INTO scenarios(uid, name, change) VALUES(?,?,?)", (uid, name, json.dumps(c)))
        self._db.commit()
        return dict(ok=True, uid=uid, undo=self._remember("scenarios", [], [uid]))

    @_locked
    def delete_scenario(self, uid):
        return self._take("scenarios", "uid", [uid])

    @_locked
    def apply_scenario(self, uid):
        """Write a scenario's changes into the plan for real. The race date is a preview only, so it is left alone."""
        row = self._db.execute("SELECT change FROM scenarios WHERE uid=?", (uid,)).fetchone()
        c = clean_change(json.loads(row["change"])) if row else None
        if not c:
            return dict(ok=False, error="That scenario isn't there any more")
        return self.apply_change(c)

    @_locked
    def apply_change(self, change, label=""):
        """Write a what-if change into the plan for real; one undo token takes the whole change back."""
        c = clean_change(change)
        if not c:
            return dict(ok=False, error="There's nothing to change")
        tokens = []
        take = lambda r: tokens.append(r["undo"]) if r.get("ok") and r.get("undo") else None
        for e in c.get("edits", []):
            f = {k: e[k] for k in EDIT_FIELDS if k in e}
            if not e["ref"]:
                take(self.add_session(dict(f, dur_s=f.get("dur_s") or 3600)))
                continue
            sess, _ = self._find(e["ref"])
            if not sess or sess[1] == "Race":
                continue
            if sched_uid(e["ref"]):
                if f.get("date"):
                    take(self.move_session(e["ref"], f["date"]))
            else:
                if f:
                    tokens.append(self._put_edit(e["ref"], sess, **f))
        for l in c.get("locks", []):
            take(self.set_lock(l["date"], l["kind"]))
        for d in c.get("unlock", []):
            take(self.delete_lock(d))
        for w in c.get("weeks", []):
            take(self.set_week(w["start"], w["mode"], w["budget_h"]))
        if c.get("profile"):
            take(self.save_plan_tuning(dict({k: P[k] for k in TUNING_KEYS}, **c["profile"])))
        undo = self._group(tokens, label or change_summary(c).capitalize())
        return dict(ok=True, undo=undo, skipped=["race_date"] if c.get("race_date") else [])

    @_locked
    def what_if(self, change=None):
        """Read-only: the plan with `change` applied, beside the plan as it stands, and what that does to race day.
        change: edits [{ref, date, sport?, dur_s?, tss?, desc?, pinned?}] (a ref of "" adds a session; date None
        skips), locks [{date, kind}], unlock [date], profile {key: value}, race_date. Nothing is written.
        `ask` [method, args] passes one of ASKS through instead. A phone gets this file from the mirror but keeps the
        bridge of its last build, and an old bridge stores the whole database after any call it doesn't know to be a
        read; this one it knows."""
        change = change or {}
        if change.get("ask"):
            name, args = change["ask"]
            return getattr(self, name)(*args) if name in ASKS else dict(ok=False, error="Not something to ask")
        prof, bad = clean_tuning(change.get("profile") or {})  # previewed exactly as it would be saved
        if bad:
            return dict(ok=False, error=bad)
        series, today = self._series(), dt.date.today()
        p = dict(P, **prof)
        races, edits, sched, locks = self._races(), self._edits(), self._scheduled(), self._locks()
        new_edits, new_sched = list(edits), sched
        for c in change.get("edits") or []:
            ref = c.get("ref") or ""
            if ref.startswith("s:"):
                new_sched = [dict(x, date=c["date"]) if x["uid"] == ref[2:] else x for x in new_sched]
                continue
            cur = next((e for e in new_edits if ref == "e:" + e["uid"] or (ref and ref == e["src"])), None)
            if cur:
                new_edits.remove(cur)
            row = dict(cur) if cur else dict(
                uid=uuid.uuid4().hex, src=ref or None, date=None, sport=None, dur_s=None, tss=None, desc=None, pinned=0
            )
            row.update({k: c[k] for k in ("date", "sport", "dur_s", "tss", "desc", "pinned") if k in c})
            new_edits.append(row)
        gone = set(change.get("unlock") or [])
        new_locks = [l for l in locks if l["date"] not in gone] + [
            dict(uid="", date=l["date"], kind=l.get("kind") or "busy", note="") for l in change.get("locks") or []
        ]
        wcfg, new_wcfg = self._weeks_cfg(), self._weeks_cfg()
        for c in change.get("weeks") or []:
            new_wcfg = [x for x in new_wcfg if x["start"] != c["start"]]
            if c.get("mode", "Normal") != "Normal" or c.get("budget_h"):
                mode = c.get("mode") or "Normal"
                new_wcfg.append(dict(uid="", start=c["start"], mode=mode, budget_h=c.get("budget_h")))
        def aim(t, rs):  # the plan's own target, else the next A race: a goal must not blind the preview to a race
            if t:
                return t
            up = [r for r in rs if r["date"] >= today.isoformat()]
            return next((r for r in up if r["priority"] == "A"), None)

        new_races = races
        if change.get("race_date"):
            tid = (pick_target(p, races, today) or aim(None, races) or {}).get("id")
            new_races = [dict(r, date=change["race_date"]) if r["id"] == tid else r for r in races]
        extra = {}
        if change.get("issues"):
            now = self._issues()
            for x in change["issues"]:
                kind = x.get("kind") if x.get("kind") in ISSUE_KINDS else "Injury"
                row = dict(
                    id=x.get("id") or -1, kind=kind, name="Preview", area=x.get("area") or "", side="",
                    severity=min(5, max(1, int(x.get("severity") or 1))),
                    sports=[z for z in ALL_SPORTS if z in (x.get("sports") or [])] if kind != "Illness" else [],
                    start=x.get("start") or today.isoformat(), end=x.get("end") or None,
                    ramp_days=x.get("ramp_days"), notes="",
                )
                now = [i for i in now if i["id"] != row["id"]] + [row]
            extra["issues"] = now
        t0, w0 = self._plan(series, races=races, scheduled=sched, edits=edits, locks=locks, weeks_cfg=wcfg)
        t1, w1 = self._plan(
            series, p=p, races=new_races, scheduled=new_sched, edits=new_edits, locks=new_locks, weeks_cfg=new_wcfg,
            **extra,
        )

        def race_day(t, w, pp):
            proj = self._projection(t, w, series)
            if not proj:
                return None
            ctl = proj[-1][1]
            return dict(
                labels=[x[0].isoformat() for x in proj],
                ctl=[round(x[1], 1) for x in proj],
                atl=[round(x[2], 1) for x in proj],
                tsb=[round(x[3], 1) for x in proj],
                ctl_race=round(ctl, 1),
                tsb_race=round(proj[-1][3], 1),
                finish_s=predict(pp, t, ctl, proj[-1][3])["total"],
            )

        a, b = race_day(aim(t0, races), w0, P), race_day(aim(t1, new_races), w1, p)
        delta = None
        if a and b:
            delta = dict(
                form=round(b["tsb_race"] - a["tsb_race"], 1),
                ctl=round(b["ctl_race"] - a["ctl_race"], 1),
                finish_s=b["finish_s"] - a["finish_s"] if a["finish_s"] and b["finish_s"] else None,
            )
        before = plan_warnings(w0, locks)
        warns = [t for k, t in plan_warnings(w1, new_locks).items() if k not in before]
        for x0, x1 in zip(w0, w1):
            if x0["start"] == x1["start"] and x1["phase"] in ("Taper", "Race week", "Checkpoint"):
                load = lambda x: sum(s[3] for s in x["sessions"] if s[1] != "Race")
                if load(x1) > load(x0) * 1.05:
                    warns.append(f"Adds load in your {x1['phase'].lower()} week of {x1['start']:%b} {x1['start'].day}")
        weekly = []
        for x0, x1 in zip(w0, w1):
            if x0["start"] != x1["start"] or x1["start"] + 6 * ONE < today:
                continue
            per_day = lambda x: [
                round(sum(s[3] for s in x["sessions"] if s[0] == x["start"] + k * ONE and s[1] != "Race"))
                for k in range(7)
            ]
            hard_days = lambda x: [
                f"{x['start'] + k * ONE:%a}"
                for k in range(7)
                if any(is_hard(s) for s in x["sessions"] if s[0] == x["start"] + k * ONE)
            ]
            if per_day(x0) != per_day(x1):
                weekly.append(
                    dict(
                        label=f"{x1['start']:%b} {x1['start'].day}",
                        base=per_day(x0),
                        new=per_day(x1),
                        hours=[round(x0["hours"], 1), round(x1["hours"], 1)],
                        hard=[hard_days(x0), hard_days(x1)],
                    )
                )
        quiet = bool(delta) and abs(delta["form"]) < 1 and abs(delta["ctl"]) < 0.5
        # the daily rehab sessions are not training, and counting them would make an injury look like extra load
        ahead = lambda w: round(
            sum(
                [sum(z[2] for z in x["sessions"] if z[1] not in ("Race", "Mobility")) / 3600
                 for x in w if x["start"] + 6 * ONE >= today][:4]
            ), 1)
        return dict(ok=True, base=a, new=b, delta=delta, warnings=warns, weekly=weekly[:3], quiet=quiet,
                    hours=[ahead(w0), ahead(w1)])

    @_locked
    def spacing_fixes(self):
        """Read-only: one-tap fixes for hard sessions on back-to-back days."""
        _, weeks = self._plan()
        return dict(ok=True, items=spacing_fixes(weeks, self._locks(), self._edits(), dt.date.today()))

    # ---- races
    @_locked
    def races(self):
        series = self._series()
        target, weeks = self._plan(series)
        tid = target and target["id"]
        rs = [self._race_summary(r, *self._race_form(r, series, target, weeks), tid) for r in self._races()]
        return dict(races=rs, upcoming=[r for r in rs if not r["past"]], past=[r for r in rs if r["past"]][::-1])

    @_locked
    def race_form(self, rid=None):
        r = next((x for x in self._races(forecast=False) if x["id"] == rid), None)
        presets = [
            dict(name=n, group=g, legs=[dict(sport=s, dist=leg_dist_ui(s, km), elev="0", time="") for s, km in legs])
            for n, (g, legs) in PRESETS.items()
        ]
        if r:
            form = dict(
                id=r["id"],
                name=r["name"],
                date=r["date"],
                preset=r["preset"],
                priority=r["priority"],
                start=r["start"],
                temp=to_ui("temp", r["temp_c"]),
                t1=hms(r["t1"]),
                t2=hms(r["t2"]),
                goal=hms(r["goal_s"]) if r["goal_s"] else "",
                result=hms(r["result_s"]) if r["result_s"] else "",
                notes=r["notes"],
                self_supported=r["self_supported"],
                legs=[
                    dict(
                        sport=l["sport"],
                        dist=leg_dist_ui(l["sport"], l["km"]),
                        elev=to_ui("elev", l.get("elev", 0)),
                        time=hms(l["secs"]) if l.get("secs") else "",
                    )
                    for l in r["legs"]
                ],
            )
        else:
            first = PRESETS["Half marathon"] if "Swim" not in P["sports"] else PRESETS["Olympic triathlon"]
            name = "Half marathon" if "Swim" not in P["sports"] else "Olympic triathlon"
            form = dict(
                id=None,
                name="",
                date=(dt.date.today() + dt.timedelta(days=84)).isoformat(),
                preset=name,
                priority="A",
                start="08:00",
                temp=to_ui("temp", 18),
                t1="3:00",
                t2="2:00",
                goal="",
                result="",
                notes="",
                self_supported=False,
                legs=[dict(sport=s, dist=leg_dist_ui(s, km), elev="0", time="") for s, km in first[1]],
            )
        logged = None
        if r and not r["result_s"] and r["date"] <= dt.date.today().isoformat():
            kind = race_kind(r)
            w = max((w for w in self._workouts() if w["date"] == r["date"] and w["sport"] == kind),
                    key=lambda w: w["dur_s"] or 0, default=None)
            if w and w["dur_s"]:
                logged = dict(time=hms(race_time(w)), what=f"your logged {kind.lower()}")
        return dict(
            form=form,
            logged=logged,
            presets=presets,
            byu_preset=BYU_PRESET,
            yard=round(YARD_KM / (KM_MI if imp() else 1), 4),
            leg_sports=LEG_SPORTS,
            dist_unit=unit("dist"),
            swim_unit="yd" if imp() else "m",
            elev_unit=unit("elev"),
            temp_unit=unit("temp"),
        )

    @_locked
    @_bests_after
    def save_race(self, f):
        try:
            name = (f.get("name") or "").strip()
            if not name:
                raise ValueError("Give the race a name")
            date = dt.date.fromisoformat(f.get("date") or "").isoformat()
            legs = [
                dict(
                    sport=l["sport"],
                    km=leg_dist_from(l["sport"], l["dist"]),
                    elev=from_ui("elev", l.get("elev") or 0),
                    **({"secs": parse_clock(l["time"])} if (l.get("time") or "").strip() else {}),
                )
                for l in f.get("legs") or []
            ]
            if not legs or any(l["km"] <= 0 for l in legs):
                raise ValueError("Every leg needs a distance")
            if any(l.get("secs", 1) <= 0 for l in legs):
                raise ValueError("A leg time has to be a real time, like 1:22:14")
            if f.get("priority") not in ("A", "B", "C"):
                raise ValueError("Pick a priority")
            rec = (
                name,
                date,
                f.get("preset") or "Custom",
                json.dumps(legs),
                f["priority"],
                from_ui("temp", f.get("temp") or to_ui("temp", 18)),
                parse_clock(f.get("t1") or 0),
                parse_clock(f.get("t2") or 0),
                parse_clock(f["goal"]) if f.get("goal") else None,
                parse_clock(f["result"]) if f.get("result") else None,
                (f.get("notes") or "").strip(),
                "%02d:%02d" % clock(f.get("start") or "08:00"),
                1 if f.get("self_supported") else 0,
            )
        except (ValueError, KeyError, TypeError) as e:
            return dict(ok=False, error=str(e) if str(e) and "HH:MM" not in str(e) else "Check the race details")
        if f.get("id"):
            self._db.execute(
                "UPDATE races SET name=?,date=?,preset=?,legs=?,priority=?,temp_c=?,t1=?,t2=?,goal_s=?,"
                "result_s=?,notes=?,start=?,self_supported=? WHERE id=?",
                rec + (int(f["id"]),),
            )
            rid = int(f["id"])
        else:
            ins = (
                "INSERT INTO races(name,date,preset,legs,priority,temp_c,t1,t2,goal_s,result_s,notes,start,"
                "self_supported) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)"
            )
            rid = self._db.execute(ins, rec).lastrowid
            if f.get("repeat_until"):  # a season of weekly meets in one go
                until, d = dt.date.fromisoformat(f["repeat_until"]), dt.date.fromisoformat(date) + dt.timedelta(weeks=1)
                n = 0
                while d <= until and n < 30:
                    self._db.execute(ins, (rec[0], d.isoformat(), *rec[2:]))
                    d += dt.timedelta(weeks=1)
                    n += 1
        self._db.commit()
        # a goal-built plan never picks up a race by itself, so an upcoming A race has to be offered as the target
        uid = self._db.execute("SELECT uid FROM races WHERE id=?", (rid,)).fetchone()
        retarget = (f["priority"] == "A" and date >= dt.date.today().isoformat() and bool(P.get("plan_goal"))
                    and (not uid or P.get("plan_race") != uid[0]))
        return dict(ok=True, id=rid, retarget=retarget)

    @_locked
    def delete_race(self, rid):
        uid = next((r["uid"] for r in self._races() if r["id"] == int(rid)), None)
        was_target = bool(uid) and P.get("plan_race") == uid
        out = self._take("races", "id", [int(rid)], profile={"plan_race": uid} if was_target else None)
        if was_target:
            P["plan_race"] = ""
            self._save()
        return out

    @_locked
    def race(self, rid):
        r = next((x for x in self._races() if x["id"] == rid), None)
        if not r:
            return None
        today = dt.date.today()
        series = self._series()
        target, weeks = self._plan(series)
        ctl_now, tsb_now = series[-1][1], series[-1][3]
        race_day = dt.date.fromisoformat(r["date"])
        ctl_race, tsb_race = self._race_form(r, series, target, weeks)
        pr, now = predict(P, r, ctl_race, tsb_race), predict(P, r, ctl_now, tsb_now)
        ftp, hz = P["ftp"], hr_zones(P)
        legs, pacing, total = [], [], pr["total"] or 1
        actual = [l.get("secs") for l in r["legs"]]  # what was actually run, when the splits were filled in
        li = 0
        for s in pr["segs"]:
            if s["kind"] == "trans":
                legs.append(
                    dict(leg=s["sport"], dist="", secs=s["secs"], time=hms(s["secs"]), pace="transition", sport="T")
                )
                continue
            was = actual[li] if li < len(actual) else None
            li += 1
            legs.append(
                dict(
                    leg=s["sport"],
                    sport=s["sport"],
                    dist=leg_label(s["sport"], s["km"]),
                    secs=s["secs"] or 0,
                    time=hms(s["secs"]) if s["secs"] else "—",
                    pace=s["pace"] or "no model — set a goal time",
                    actual=hms(was) if was else "",
                    vs=(
                        "%+d:%02d" % (int(was - s["secs"]) // 60, abs(int(was - s["secs"])) % 60)
                        if was and s["secs"]
                        else ""
                    ),
                    faster=bool(was and s["secs"] and was < s["secs"]),
                )
            )
            sp, items, tgt = s["sport"], [], ""
            if sp == "Swim":
                tgt = fd("swim", s["pace_s"])
                items = [
                    "First 100-200 slightly controlled. Don't get dragged out by the start.",
                    f"Settle at ~{tgt}. Draft if you can.",
                    "Sight every 6–8 strokes.",
                ]
            elif sp == "Bike":
                w = s["watts"]
                tgt = f"{w - ftp * .03:.0f}–{w:.0f} W"
                items = [
                    f"First 15–20 min at {ftp * (s['IF'] - .1):.0f}–{ftp * (s['IF'] - .05):.0f} W to settle.",
                    f"Hills: cap at {min(ftp * 1.05, w * 1.15):.0f} W. Surges cost more than they save.",
                    "No power meter: even effort, RPE 5–7/10 depending on length.",
                    "Cadence 85–95.",
                ]
            elif sp == "Run":
                tgt = fd("pace", s["pace_s"])
                first = max(1, round(s["km"] * 0.15 / (KM_MI if imp() else 1)))
                items = [
                    f"First {first} {unit('dist')} at {fd('pace', s['pace_s'] * 1.03)}, slower than feels right.",
                    f"Settle at {tgt}. HR cap first half ~{hz[3][1]:.0f} bpm.",
                    (
                        "Walk steep climbs and aid stations if it keeps effort even."
                        if s["km"] > 30 or s["elev"] > 300
                        else "Run the tangents; relax the shoulders."
                    ),
                    f"Final {max(1, round(s['km'] * .15 / (KM_MI if imp() else 1)))} {unit('dist')}: empty the tank.",
                ]
            else:
                tgt = "Even effort"
                items = [
                    f"Hold Z3–Z4 heart rate ({hz[2][1]:.0f}–{hz[3][2]:.0f} bpm), start conservatively.",
                    "Negative-split if you can: the second half slightly harder.",
                ]
            pacing.append(dict(leg=sp, target=tgt, items=items))
        if pr.get("byu"):
            b = pr["byu"]
            pacing = [dict(leg="Run", target=f"{b['run']} per yard", items=[
                f"{b['pace']} gets you round in {b['run']} with {b['rest']} to rest.",
                "Walk every climb from yard 1, even when it feels silly.",
                "Same routine every break. Decide things before the race, not in the chair.",
            ])]
        engine, debrief = None, None
        rows, dates = self._workouts(), run_race_dates(self._races(forecast=False))
        if all(leg["sport"] == "Run" for leg in r["legs"]) and not pr.get("byu") and pr["total"]:
            km = sum(leg["km"] for leg in r["legs"])
            mp = mental_profile(rows, P, self._vo2(), dates, today)
            pacing[0]["items"] += mental_race_plan(mp, km, r["goal_s"] or pr["total"])[1:]
            if mp:
                can = vdot_time(km * 1000, mp["engine"])
                engine = dict(time=hms(can), gap=hms(max(0, pr["total"] - can)), gap_s=round(pr["total"] - can))
        if race_day <= today:  # a race that has been run leads with how it went
            w = next((w for w in rows if w["date"] == r["date"] and looks_like_race(w, dates)), None)
            debrief = w and race_debrief(w, rows, P, series, self._wellness(), self._vo2(), dates)
        runs = []
        if [l["sport"] for l in r["legs"]] == ["Run"]:  # a standalone run race; a triathlon's run has its own split
            at_ = lambda d: run_estimate(P, d, ctl_race, tsb_race)[0]
            runs = [
                dict(name=n, time=hms(at_(d)), pace=fd("pace", at_(d) / d))
                for n, d in [("5K", 5), ("10K", 10), ("Half marathon", 21.0975), ("Marathon", 42.195), ("50K", 50)]
            ]
        needle = []
        if pr["modelled"] and not pr.get("byu"):
            sp = {l["sport"] for l in r["legs"]}
            tries = [
                ("FTP +10 W", "ftp", 10, "Bike"),
                ("CdA −0.02 (aero position)", "cda", -0.02, "Bike"),
                (f"Threshold pace −10 s{unit('pace')}", "run_thr_pace", -10 / (KM_MI if imp() else 1), "Run"),
                (f"CSS −3 s{unit('swim')}", "css", -3, "Swim"),
                (f"Body weight −2 {unit('weight')}", "weight_kg", -2 / (KG_LB if imp() else 1), None),
            ]
            for label, key, delta, need in tries:
                if need and need not in sp:
                    continue
                q = dict(P, ftp=eff_ftp(P))
                q[key] += delta
                if key == "run_thr_pace":
                    q["recent_race_km"] = 0
                    q["_no_anchor"] = True
                # a pace change drops the benchmark race, so measure it against the same un-anchored baseline
                free = dict(P, recent_race_km=0, _no_anchor=True)
                base = predict(free, r, ctl_race)["total"] if key == "run_thr_pace" else pr["total"]
                gain = base - predict(q, r, ctl_race)["total"]
                if gain > 0.5:
                    needle.append(dict(label=label, secs=round(gain), time=hms(gain)))
            needle.sort(key=lambda x: -x["secs"])
        levers = (
            [
                dict(key=k, label=lab, unit=u, lo=lo, hi=hi, step=st)
                for k, lab, u, _pk, _f, lo, hi, st, need in race_levers()
                if not need or need in {l["sport"] for l in r["legs"]}
            ]
            if pr["modelled"] and not pr.get("byu")
            else []
        )
        checked = set(r["checklist"].get("done", []))
        mine = r["checklist"].get("mine", [])
        groups = [g for g in dict.fromkeys([l["sport"] for l in r["legs"]]) if g in CHECK_ITEMS] + ["General"]
        sports = [leg["sport"] for leg in r["legs"]]
        logistics = [
            t
            for t, on in (
                ("Set a home base with a table and a cooler of pre-mixed bottles.", True),
                ("Use loops past your base so your aid station comes to you every 20–30 min.", True),
                ("Never swim open water alone — kayak/SUP spotter or a lifeguarded venue, plus a tow float.",
                 "Swim" in sports),
                ("Record one multisport file, or start/stop per leg and add the gaps as transitions.", len(sports) > 1),
                ("Tell someone your route and ETA. ID + phone with you. Pre-freeze bottles if it's hot.", True),
            )
            if on
        ] if r["self_supported"] else None
        legs_sports = {l["sport"] for l in r["legs"]}
        warnings = [
            f"{i['name']} ({SEVERITY[i['severity']].lower()}) is active"
            + (
                f" and affects {', '.join(sorted(legs_sports & set(i['sports'])))}"
                if legs_sports & set(i["sports"])
                else ""
            )
            + ". The prediction assumes you're healthy on race day."
            for i in active_on(self._issues(), today)
            if i["kind"] in ("Illness", "Fatigue") or legs_sports & set(i["sports"])
        ]
        weather = None
        if r.get("wx"):
            w, first = r["wx"], r["legs"][0]["sport"]
            pct, too_hot = heat_slowdown(w["temp_max"], w["dew"])
            adv = (
                ["Dangerous heat: slow right down from the start, drink and douse at every aid station."]
                if too_hot
                else (
                    [f"Heat and humidity cost about {pct:.0f}%: it's already in the prediction and paces."]
                    if pct >= 2
                    else []
                )
            )
            adv += ["Thunderstorms forecast: check with the organisers for delays."] if w["code"] >= 95 else []
            weather = dict(
                sky=w["sky"],
                temp=fd("temp", w["temp"]),
                temp_max=fd("temp", w["temp_max"]),
                feels=fd("temp", w["feels"]),
                dew=fd("temp", w["dew"]),
                rain=f"{w['rain']:.0f}%",
                uv=f"{w['uv']:.0f}",
                wind=f"{w['wind'] / 1.609:.0f} mph" if imp() else f"{w['wind']:.0f} km/h",
                start=fmt12(at(race_day, r["start"])),
                wear=what_to_wear(first, "Race pace", w),
                advice=adv,
            )
        goal = None
        if r["goal_s"] and pr["total"]:
            diff = r["goal_s"] - pr["total"]
            goal = dict(time=hms(r["goal_s"]), diff=hms(abs(diff)), ahead=diff >= 0)
        return dict(
            summary=self._race_summary(r, ctl_race, tsb_race, target and target["id"]),
            date=f"{race_day:%A, %B} {race_day.day}, {race_day.year}",
            total=hms(pr["total"]) if pr["total"] else "—",
            lo=hms(pr["lo"]) if pr["lo"] else "",
            hi=hms(pr["hi"]) if pr["hi"] else "",
            modelled=pr["modelled"],
            basis=self._prediction_basis(r, pr, ctl_race) if pr["modelled"] and not pr.get("byu") else [],
            today_total=hms(now["total"]) if now["total"] else "—",
            ctl_now=round(ctl_now),
            ctl_race=round(ctl_race),
            legs=legs,
            pacing=pacing,
            fueling=race_fueling(P, r, pr),
            runs=runs,
            anchor=(
                "your best recent efforts"
                if _RUN_ANCHORS
                else "your recent race" if P["recent_race_km"] > 0 else "threshold pace ≈ 1 h race pace"
            ),
            needle=needle,
            levers=levers,
            logistics=logistics,
            byu=pr.get("byu"),
            engine=engine,
            debrief=debrief,
            goal=goal,
            notes=r["notes"],
            warnings=warnings,
            weather=weather,
            start=fmt12(at(race_day, r["start"])),
            temp_src="forecast" if r.get("wx") else "typed",
            checklist=[
                dict(
                    group=g,
                    items=[
                        dict(key=f"{r['uid']}:{g}:{t}", text=t, done=f"{g}:{t}" in checked, custom=custom)
                        for t, custom in [(t, False) for t in CHECK_ITEMS.get(g, [])]
                        + [(x[1], True) for x in mine if (x[0] if x[0] in groups else "General") == g]
                    ],
                )
                for g in groups
            ],
        )

    def _race_ctl(self, r):
        """(fitness, form) on the morning of race `r`: the plan's projection when it is the target, today's otherwise."""
        series = self._series()
        target, weeks = self._plan(series)
        if target and target["id"] == r["id"]:
            proj = self._projection(target, weeks, series)
            if proj:
                return proj[-1][1], proj[-1][3]
        return series[-1][1], series[-1][3]

    @_locked
    def race_whatif(self, rid, deltas):
        """Read-only: the prediction for race `rid` if the levers in `deltas` ({key: change in display units}, keys
        from race_levers) were different. Nothing is written."""
        r = next((x for x in self._races() if x["id"] == int(rid)), None)
        if not r:
            return dict(ok=False, error="No such race")
        ctl, tsb = self._race_ctl(r)
        shown, q, anchored = predict(P, r, ctl, tsb), dict(P, ftp=eff_ftp(P)), False
        for key, _lab, _u, pk, f, *_ in race_levers():
            try:
                d = float((deltas or {}).get(key) or 0)
            except (TypeError, ValueError):
                d = 0.0
            if d:
                q[pk] += d * f
                if pk == "run_thr_pace":
                    q["recent_race_km"], q["_no_anchor"], anchored = 0, True, True
        # a pace change drops the benchmark race the prediction leans on, so the change is measured against the
        # same un-anchored baseline (as the needle list does) and applied to the prediction on screen
        base = predict(dict(P, recent_race_km=0, _no_anchor=True) if anchored else P, r, ctl, tsb)
        new = predict(q, r, ctl, tsb)
        ok = shown["total"] and base["total"] and new["total"]
        gain = round(base["total"] - new["total"]) if ok else 0
        total = shown["total"] - gain if ok else None
        k = total / new["total"] if total else 1  # legs follow the total when the baseline was un-anchored
        legs = [dict(sport=sg["sport"], time=hms(sg["secs"] * k) if sg["secs"] else "—") for sg in new["segs"]
                if sg["kind"] != "trans"]
        return dict(ok=True, total=hms(total) if total else "—", gain=gain, legs=legs)

    @_locked
    def move_race(self, rid, date):
        """Change a race's date; one undo puts it back."""
        try:
            day = dt.date.fromisoformat(str(date)).isoformat()
        except ValueError:
            return dict(ok=False, error="That isn't a date")
        before = [dict(x) for x in self._db.execute("SELECT * FROM races WHERE id=?", (int(rid),))]
        if not before:
            return dict(ok=False, error="No such race")
        self._db.execute("UPDATE races SET date=? WHERE id=?", (day, int(rid)))
        self._db.commit()
        return dict(ok=True, undo=self._remember("races", before, label=f"Moved {before[0]['name']} to {day}"))

    @_locked
    def set_race_priority(self, rid, priority):
        before = [dict(x) for x in self._db.execute("SELECT * FROM races WHERE id=?", (int(rid),))]
        if not before or priority not in ("A", "B", "C"):
            return dict(ok=False, error="Pick A, B or C")
        self._db.execute("UPDATE races SET priority=? WHERE id=?", (priority, int(rid)))
        self._db.commit()
        label = f"{before[0]['name']} is now a {priority} race"
        return dict(ok=True, undo=self._remember("races", before, label=label))

    @_locked
    def add_check(self, rid, group, text):
        """Your own checklist item for one race."""
        row = self._db.execute("SELECT * FROM races WHERE id=?", (int(rid),)).fetchone()
        text = (text or "").strip()[:80]
        if not row or not text:
            return dict(ok=False, error="Type what to pack")
        cl = race_from_row(row)["checklist"]
        if any(t.lower() == text.lower() for _, t in cl.get("mine", [])):
            return dict(ok=False, error="That's already on the list")
        cl["mine"] = cl.get("mine", []) + [[group or "General", text]]
        return dict(ok=True, undo=self._set_checklist(row, cl, f"Added {text} to the list"))

    @_locked
    def delete_check(self, rid, text):
        row = self._db.execute("SELECT * FROM races WHERE id=?", (int(rid),)).fetchone()
        cl = race_from_row(row)["checklist"] if row else {}
        now = [x for x in cl.get("mine", []) if x[1] != text]
        if not row or len(now) == len(cl.get("mine", [])):
            return dict(ok=False, error="That item isn't one of yours")
        cl["mine"] = now
        return dict(ok=True, undo=self._set_checklist(row, cl, f"Removed {text} from the list"))

    @_locked
    def toggle_check(self, key, on):
        uid, item = key.split(":", 1)
        row = self._db.execute("SELECT * FROM races WHERE uid=?", (uid,)).fetchone()
        if not row:
            return dict(ok=False, error="That race is gone")
        cl = race_from_row(row)["checklist"]
        done = set(cl.get("done", []))
        done.add(item) if on else done.discard(item)
        cl["done"] = sorted(done)
        self._set_checklist(row, cl, None)
        return dict(ok=True)

    def _set_checklist(self, row, cl, label):
        """Write a race's packing list; with a label, an undo entry for it."""
        undo = self._stash("races", [dict(row)], None, [], label) if label else None
        self._db.execute("UPDATE races SET checklist=? WHERE id=?", (json.dumps(cl), row["id"]))
        self._db.commit()
        return undo

    # ---- nutrition
    def _nut_sess(self, day, workouts, weeks, hours=None):
        """(sessions, source label, planned rows) feeding one day's targets. `hours` is a what-if: one steady session
        of that length in the athlete's first sport, instead of whatever is logged or planned."""
        planned = [s for w in weeks for s in w["sessions"] if s[0] == day]
        logged = [w for w in workouts if w["date"] == day.isoformat()]
        if hours is not None:
            sport, dur = (P["sports"] or ["Run"])[0], max(0.0, float(hours)) * 3600
            return ([(sport, dur, estimate_kcal(P, sport, dur, tss=plan_load(sport, dur)), 0.68)] if dur else []), \
                "What if", planned
        if logged:
            sess = [(w["sport"], w["dur_s"], w["kcal"] or 0, effort_of(w["sport"], w["dur_s"], w["tss"]))
                    for w in logged]
            return sess, "Logged workouts", planned
        sess = [
            (s[1], s[2], estimate_kcal(P, s[1], s[2], tss=s[3]), effort_of(s[1], s[2], s[3]))
            for s in planned
            if s[1] not in ("Race", "Rest")
        ]
        return sess, "Planned sessions" if sess else "Rest day", planned

    def _nut_why(self, n, sess, next_day):
        """What today's numbers are made of, in the order they matter."""
        out, kg = [], P["weight_kg"]
        if sess:
            big = max(sess, key=lambda s: s[2])
            hard = "hard" if big[3] >= 0.86 else "steady" if big[3] >= 0.76 else "easy"
            burnt = sum(s[2] * carb_share(s[3]) / 4 for s in sess)
            out.append(f"Training burns about {burnt:.0f} g of carbohydrate today, most of it in your {hard} "
                       f"{hms(big[1])} {big[0].lower()}.")
        else:
            out.append(f"No training, so carbohydrate drops to {n['carbs'] / kg:.1f} g/kg. Protein stays: rest days "
                       "are when you repair.")
        if n["ahead"] >= 15:
            nxt = max(next_day, key=lambda s: s[2])
            out.append(f"{n['ahead']:.0f} g of it is for tomorrow's {hms(nxt[1])} {nxt[0].lower()}: a long day is "
                       "fuelled the night before.")
        if n["guard"]:
            out.append(f"Held at {n['ea']:.0f} kcal per kg of lean mass after training. Eating less than about 30 "
                       "costs you hormones, bone and immunity, so the target won't go lower even while losing weight.")
        return out

    @_locked
    def nutrition(self, day=None, hours=None):
        try:
            day = dt.date.fromisoformat(day)
        except (TypeError, ValueError):
            day = dt.date.today()
        try:
            hours = None if hours in (None, "") else float(hours)
        except (TypeError, ValueError):
            hours = None
        _, weeks = self._plan()
        rows = self._workouts()
        sess, src, planned = self._nut_sess(day, rows, weeks, hours)
        next_day = self._nut_sess(day + ONE, rows, weeks)[0]
        n = daily_nutrition(P, sess, P["goal"], next_day)
        monday = day - dt.timedelta(days=day.weekday())
        strip = []
        for i in range(7):
            dd = monday + dt.timedelta(days=i)
            ss = self._nut_sess(dd, rows, weeks, hours if dd == day else None)[0]
            nn = daily_nutrition(P, ss, P["goal"], self._nut_sess(dd + ONE, rows, weeks)[0])
            strip.append(
                dict(date=dd.isoformat(), dow=f"{dd:%a}", kcal=round(nn["kcal"]), carbs=round(nn["carbs"]),
                     hours=round(nn["hours"], 1), sel=dd == day, bmr=round(nn["bmr"]), life=round(nn["life"]),
                     train=round(nn["train_kcal"]))
            )
        kg = P["weight_kg"]
        macros = [
            dict(name="Carbs", g=round(n["carbs"]), gkg=round(n["carbs"] / kg, 1), kcal=round(4 * n["carbs"])),
            dict(name="Protein", g=round(n["protein"]), gkg=round(n["protein"] / kg, 1), kcal=round(4 * n["protein"])),
            dict(name="Fat", g=round(n["fat"]), gkg=round(n["fat"] / kg, 1), kcal=round(9 * n["fat"])),
        ]
        race = next((s for s in planned if s[1] == "Race"), None)
        day_wx = (
            wx_during(self._wx, dt.datetime.combine(day, dt.time(11)), dt.datetime.combine(day, dt.time(18)))
            if self._wx
            else None
        )
        hot = bool(day_wx and day_wx["temp_max"] >= 24)
        heat = None
        if day_wx:
            pct = heat_slowdown(day_wx["temp_max"], day_wx["dew"])[0] if day_wx["dew"] is not None else 0
            extra = 0.75 if pct >= 4 else 0.5 if hot else 0
            heat = dict(
                temp=fd("temp", day_wx["temp_max"]),
                sky=day_wx["sky"].lower(),
                extra=fd("vol", extra) if extra else "",
                note=(
                    f"Hot day: drink about {fd('vol', extra)} more than usual, salt your food, and take electrolytes "
                    "in any session over an hour."
                    if extra
                    else "Normal fluid needs today."
                ),
            )
        key_sess = max(sess, key=lambda s: s[1], default=None)  # the day's longest session, if any
        caffeine = dict(
            habitual_mg=round(P.get("caffeine_mg") or 0), sensitivity=P.get("caffeine_sensitivity") or "normal"
        )
        if key_sess and key_sess[1] >= 2700 and key_sess[0] != "Race":  # worth a dosing strategy from ~45 min up
            dose = caffeine_dose(P, key_sess[1])
            caffeine["session"] = dict(sport=key_sess[0], dur=hms(key_sess[1]), **dose)
        return dict(
            date=day.isoformat(),
            nice=f"{day:%A, %B} {day.day}",
            fields=self._fields(NUTRITION_KEYS),
            src=src,
            goal=P["goal"],
            activity=P["activity"],
            hours=round(n["hours"], 1),
            strip=strip,
            kcal=round(n["kcal"]),
            bmr=round(n["bmr"]),
            life=round(n["life"]),
            train=round(n["train_kcal"]),
            tdee=round(n["tdee"]),
            macros=macros,
            why=self._nut_why(n, sess, next_day),
            guard=n["guard"],
            protein_meal=f"{0.3 * kg:.0f}–{0.4 * kg:.0f} g",
            fluids=fd("vol", 0.035 * kg),
            sessions=[dict(sport=s, dur=hms(d), lines=fuel_session(P, s, d, IF, hot)) for s, d, _, IF in sess],
            heat=heat,
            race=dict(id=race[5], name=race[4].split(" (")[0]) if race else None,
            sweat_rate=fd("vol", P["sweat_rate"]),
            caffeine=caffeine,
        )

    @_locked
    def sweat_test(self, f):
        try:
            pre, post = from_ui("weight", f["pre"]), from_ui("weight", f["post"])
            drank, h = from_ui("vol", f.get("drank") or 0), float(f["mins"]) / 60
            rate = (pre - post + drank) / h
            if not 0.1 < rate < 4:
                raise ValueError(f"{rate:.2f} L/h is outside a plausible range")
        except (ValueError, KeyError, ZeroDivisionError) as e:
            return dict(ok=False, error=str(e) or "Check the inputs")
        P["sweat_rate"] = round(rate, 2)
        self._save()
        lost = (pre - post) / pre * 100
        return dict(ok=True, rate=fd("vol", rate), lost=round(lost, 1), warn=lost > 2)

    # ---- wellness
    @_locked
    def wellness(self):
        rows = self._wellness()
        series = self._series()
        score, notes = readiness(rows, series[-1][3], active_on(self._issues(), dt.date.today()))
        o = lambda v, k="float": to_ui(k, v) if v is not None else ""
        asc = list(reversed(rows[:60]))
        today = dt.date.today()
        wts = [(dt.date.fromisoformat(r["date"]), r["weight_kg"]) for r in rows if r["weight_kg"]]
        a = [w for d, w in wts if (today - d).days < 7]
        b = [w for d, w in wts if 7 <= (today - d).days < 14]
        trend = None
        if a and b:
            ch = sum(a) / len(a) - sum(b) / len(b)
            pct = ch / (sum(b) / len(b)) * 100
            trend = dict(
                text=(lambda v: "Steady" if v == "0" else f"{'+' if ch >= 0 else '−'}{v} {unit('weight')}/wk")(
                    to_ui("weight", abs(ch))
                ),
                pct=round(pct, 1),
                warn=pct < -1,
            )
        val = lambda v, k=None: (float(to_ui(k, v)) if k else round(v, 1)) if v is not None else None
        temps = [r["wrist_c"] for r in rows[:30] if r["wrist_c"]]
        wrist_base = sum(temps) / len(temps) if len(temps) >= 3 else None  # the watch reports change from your norm
        return dict(
            rows=[
                dict(
                    date=r["date"],
                    nice=_nice_date(dt.date.fromisoformat(r["date"])),
                    weight=o(r["weight_kg"], "weight"),
                    sleep=o(r["sleep_h"]),
                    rhr=o(r["rhr"]),
                    hrv=o(r["hrv"]),
                    soreness=o(r["soreness"]),
                    stress=o(r["stress"]),
                    fatigue=o(r["fatigue"]),
                    mood=o(r["mood"]),
                    vo2max=o(r["vo2max"]),
                    resp=o(r["resp"]),
                    spo2=o(r["spo2"] and round(r["spo2"])),
                    wrist=o(round(r["wrist_c"] - wrist_base, 1) if r["wrist_c"] and wrist_base else None),
                    notes=r["notes"] or "",
                )
                for r in rows
            ],
            score=score,
            notes=notes,
            ready=readiness_detail(rows, series[-1][3], active_on(self._issues(), today), P, today),
            trend=trend,
            weight_unit=unit("weight"),
            charts=dict(
                labels=[r["date"] for r in asc],
                weight=[val(r["weight_kg"], "weight") for r in asc],
                rhr=[val(r["rhr"]) for r in asc],
                hrv=[val(r["hrv"]) for r in asc],
                sleep=[val(r["sleep_h"]) for r in asc],
                fatigue=[val(r["fatigue"]) for r in asc],
                vo2max=[val(r["vo2max"]) for r in asc],
                resp=[val(r["resp"]) for r in asc],
                wrist=[val(r["wrist_c"] - wrist_base) if r["wrist_c"] and wrist_base else None for r in asc],
            ),
            signals=fatigue_signals(rows, series, today),
            today=today.isoformat(),
            weight=to_ui("weight", P["weight_kg"]),
        )

    @_locked
    def save_wellness(self, f):
        kinds = dict(
            date="date",
            weight_kg="weight",
            sleep_h="float",
            rhr="float",
            hrv="float",
            soreness="int",
            stress="int",
            fatigue="int",
            mood="int",
            notes="str",
        )
        try:
            v = {k: (from_ui(kind, f.get(k)) if str(f.get(k) or "").strip() else None) for k, kind in kinds.items()}
            if not v["date"]:
                raise ValueError("Date required")
            for k in ("soreness", "stress", "fatigue", "mood"):
                if v[k] is not None and not 1 <= v[k] <= 5:
                    raise ValueError(f"{k.title()} must be 1–5")
        except ValueError as e:
            return dict(ok=False, error=str(e))
        latest = max([r["date"] for r in self._wellness()] + [""])
        old = self._db.execute("SELECT * FROM wellness WHERE date=?", (v["date"],)).fetchone()
        for k in ("vo2max", *NIGHT_KINDS.values()):  # not on the form: the watch measures them, so a save keeps them
            kinds[k] = "float"
            v[k] = old[k] if old else None
        # saving the check-in re-submits whatever the form showed; a Health value left unchanged stays Health's
        same = lambda c: old[c] is not None and v[c] is not None and abs(old[c] - v[c]) < 0.05
        keep = [c for c in (old["hsrc"] or "").split(",") if c in HEALTH_COLS and same(c)] if old else []
        self._db.execute(
            f"INSERT OR REPLACE INTO wellness({','.join(kinds)}, hsrc) VALUES({','.join('?' * (len(kinds) + 1))})",
            (*(v[k] for k in kinds), ",".join(keep) or None),
        )
        self._db.commit()
        if v["weight_kg"] and v["date"] >= latest:
            P["weight_kg"] = round(v["weight_kg"], 2)
            self._save()
        return dict(ok=True)

    @_locked
    def delete_wellness(self, date):
        return self._take("wellness", "date", [date])

    # ---- health issues
    def _issue_view(self, i, today):
        start = dt.date.fromisoformat(i["start"])
        end = dt.date.fromisoformat(i["end"]) if i["end"] else None
        area = BODY.get(i["area"], BODY["Other"]) if i["kind"] == "Injury" else None
        active = start <= today and (not end or today <= end)
        ramp_left = max(0, (i["ramp_days"] or 0) - (today - end).days) if end else 0
        return dict(
            i,
            active=active,
            days=((end or today) - start).days + 1,
            since=f"{start:%b} {start.day}",
            until=f"{end:%b} {end.day}" if end else "",
            sev_label=SEVERITY[i["severity"]],
            sev_help=SEVERITY_HELP[i["severity"]],
            log=[
                [r["date"], r["severity"]]
                for r in self._db.execute(
                    "SELECT date, severity FROM issue_log WHERE issue_id=? ORDER BY date, rowid", (i["id"],)
                )
            ]
            or [[i["start"], i["severity"]]],
            rehab=area[1] if area else "",
            red_flags=area[2] if area else "",
            guidance=KIND_GUIDANCE.get(i["kind"], KIND_GUIDANCE["Other"]),
            ramp_left=ramp_left,
        )

    @_locked
    def issues(self):
        today = dt.date.today()
        rows, issues = self._workouts(), [self._issue_view(i, today) for i in self._issues()]
        series = self._series()
        load = {}
        for r in rows:
            load[r["date"]] = load.get(r["date"], 0) + (r["tss"] or 0)
        days = lambda a, n: sum(load.get((a - ONE * k).isoformat(), 0) for k in range(1, n + 1))
        for i in issues:  # the week before it began against the four before that: the usual suspect, if it was one
            start = dt.date.fromisoformat(i["start"])
            usual = (days(start, 35) - days(start, 7)) / 4
            i["load_before"] = round(days(start, 7) / usual, 1) if i["kind"] != "Illness" and usual >= 100 else None
        mon = today - ONE * today.weekday() - dt.timedelta(weeks=51)
        weeks = [0.0] * 52
        for r in rows:
            k = (dt.date.fromisoformat(r["date"]) - mon).days // 7
            if 0 <= k < 52:
                weeks[k] += (r["dur_s"] or 0) / 3600
        ends = [i["end"] or today.isoformat() for i in issues if i["start"] <= today.isoformat()]
        return dict(
            weeks=dict(start=mon.isoformat(), hours=[round(h, 1) for h in weeks]),
            clear=max(0, (today - dt.date.fromisoformat(max(ends))).days) if ends else None,
            active=[i for i in issues if i["active"]],
            past=[i for i in issues if not i["active"]],
            signals=fatigue_signals(self._wellness(), series, today),
            kinds=ISSUE_KINDS,
            areas=list(BODY),
            severity=SEVERITY,
            severity_help=SEVERITY_HELP,
            area_sports={k: v[0] for k, v in BODY.items()},
            sports=self._sports(),
            today=today.isoformat(),
        )

    @_locked
    def save_issue(self, f):
        try:
            kind = f.get("kind")
            if kind not in ISSUE_KINDS:
                raise ValueError("Pick a type")
            sev = int(f.get("severity") or 0)
            if not 1 <= sev <= 5:
                raise ValueError("Severity must be 1-5")
            start = dt.date.fromisoformat(f.get("start") or "").isoformat()
            end = dt.date.fromisoformat(f["end"]).isoformat() if f.get("end") else None
            if end and end < start:
                raise ValueError("Resolved date is before the start date")
            area = f.get("area") if kind == "Injury" else ""
            name = (f.get("name") or "").strip() or " ".join(
                x for x in (f.get("side"), area.lower() if area else "", kind.lower()) if x
            ).capitalize()
            sports = [x for x in ALL_SPORTS if x in (f.get("sports") or [])] if kind in ("Injury", "Other") else []
            rec = (
                kind,
                name,
                area,
                f.get("side") or "",
                sev,
                json.dumps(sports),
                start,
                end,
                (f.get("notes") or "").strip(),
            )
        except (ValueError, TypeError) as e:
            return dict(ok=False, error=str(e) or "Check the form")
        if f.get("id"):
            self._db.execute(
                'UPDATE issues SET kind=?,name=?,area=?,side=?,severity=?,sports=?,start=?,"end"=?,notes=? WHERE id=?',
                rec + (int(f["id"]),),
            )
        else:
            self._db.execute(
                'INSERT INTO issues(kind,name,area,side,severity,sports,start,"end",notes) VALUES(?,?,?,?,?,?,?,?,?)',
                rec,
            )
        iid = int(f["id"]) if f.get("id") else self._db.execute("SELECT max(id) FROM issues").fetchone()[0]
        last = self._db.execute(
            "SELECT severity FROM issue_log WHERE issue_id=? ORDER BY date DESC, rowid DESC LIMIT 1", (iid,)
        ).fetchone()
        if not last or last[0] != sev:
            self._db.execute(
                "INSERT INTO issue_log(issue_id, date, severity) VALUES(?,?,?)", (iid, dt.date.today().isoformat(), sev)
            )
        self._db.commit()
        return dict(ok=True)

    @_locked
    def suggest_ramp(self, iid):
        i = next((x for x in self._issues() if x["id"] == int(iid)), None)
        if not i:
            return dict(ok=False, error="Issue not found")
        return dict(ok=True, days=suggest_ramp_days(i, dt.date.today().isoformat()))

    @_locked
    def resolve_issue(self, iid, ramp_days=None):
        i = next((x for x in self._issues() if x["id"] == int(iid)), None)
        if not i:
            return dict(ok=False, error="Issue not found")
        end = dt.date.today().isoformat()
        ramp = int(ramp_days) if ramp_days not in (None, "") else suggest_ramp_days(i, end)
        ramp = max(0, min(42, ramp))
        self._db.execute('UPDATE issues SET "end"=?,ramp_days=? WHERE id=?', (end, ramp, int(iid)))
        self._db.commit()
        return dict(ok=True, ramp_days=ramp)

    @_locked
    def delete_issue(self, iid):
        return self._take("issues", "id", [int(iid)])

    # ---- gear: shoes, bikes, chains, tyres, wetsuits - mileage/time accrue from the workout log, not hand-entry
    def _gear_view(self, g, totals):
        dist_km, dur_s = totals.get(g["id"], (0, 0))
        pct = round(dist_km / g["retire_km"] * 100) if g["retire_km"] else None
        return dict(
            g,
            dist=fd("dist", dist_km),
            dur=f"{dur_s / 3600:.0f} h" if dur_s >= 3600 else f"{dur_s // 60:.0f} min",
            retire=fd("dist", g["retire_km"]) if g["retire_km"] else "",
            retire_ui=to_ui("dist", g["retire_km"]) if g["retire_km"] else "",
            pct=pct,
            warn="" if pct is None else "bad" if pct >= 100 else "warn" if pct >= GEAR_WARN_PCT else "",
        )

    @_locked
    def set_workout_gear(self, wid, gear_id):
        """Point one workout at a different piece of kit (or none); one undo puts it back."""
        before = [dict(x) for x in self._db.execute("SELECT * FROM workouts WHERE id=?", (int(wid),))]
        if not before:
            return dict(ok=False, error="No such workout")
        gid = int(gear_id) if gear_id not in (None, "") else None
        if gid is not None and not any(g["id"] == gid and before[0]["sport"] in g["sports"] for g in self._gear()):
            return dict(ok=False, error="That gear isn't for this sport")
        self._db.execute("UPDATE workouts SET gear_id=? WHERE id=?", (gid, int(wid)))
        self._db.commit()
        return dict(ok=True, undo=self._remember("workouts", before, label="Changed a workout's gear"))

    @_locked
    def gear(self):
        totals = self._gear_totals()
        t = dt.date.today()
        idx = [t.year * 12 + t.month - 1 - k for k in range(11, -1, -1)]
        months = [f"{i // 12}-{i % 12 + 1:02d}" for i in idx]
        scale, per = (LIN["dist"][0] if imp() else 1), {}
        for r in self._db.execute(
            "SELECT gear_id, substr(date,1,7) m, SUM(dist_km) km FROM workouts WHERE gear_id IS NOT NULL GROUP BY 1, 2"
        ):
            per[(r["gear_id"], r["m"])] = r["km"] or 0
        return dict(
            items=[
                dict(self._gear_view(g, totals), monthly=[round(per.get((g["id"], m), 0) * scale) for m in months])
                for g in self._gear()  # already active-first, then by name
            ],
            sports=self._sports(),
            dist_unit=unit("dist"),
        )

    @_locked
    def save_gear(self, f):
        try:
            name = (f.get("name") or "").strip()
            if not name:
                raise ValueError("Enter a name")
            kind = (f.get("kind") or "").strip() or "Other"
            sports = [x for x in ALL_SPORTS if x in (f.get("sports") or [])]
            if not sports:
                raise ValueError("Pick at least one sport")
            purchased = dt.date.fromisoformat(f["purchased"]).isoformat() if f.get("purchased") else ""
            retire_km = from_ui("dist", f["retire"]) if str(f.get("retire") or "").strip() else None
            if retire_km is not None and not retire_km > 0:
                raise ValueError("Retire-at distance must be greater than 0")
            is_default = bool(f.get("is_default"))
            notes = (f.get("notes") or "").strip()
        except (ValueError, TypeError) as e:
            return dict(ok=False, error=str(e) or "Check the form")
        gid = int(f["id"]) if f.get("id") else None
        rec = (name, kind, json.dumps(sports), purchased, retire_km, int(is_default), notes)
        if gid:
            self._db.execute(
                "UPDATE gear SET name=?,kind=?,sports=?,purchased=?,retire_km=?,is_default=?,notes=? WHERE id=?",
                rec + (gid,),
            )
        else:
            self._db.execute(
                "INSERT INTO gear(name,kind,sports,purchased,retire_km,active,is_default,notes) "
                "VALUES(?,?,?,?,?,1,?,?)",
                rec,
            )
            gid = self._db.execute("SELECT last_insert_rowid()").fetchone()[0]
        if is_default:  # only one default per sport: unclaim it from any other item that shares one
            for g in self._gear():
                if g["id"] != gid and g["is_default"] and set(g["sports"]) & set(sports):
                    self._db.execute("UPDATE gear SET is_default=0 WHERE id=?", (g["id"],))
        self._db.commit()
        return dict(ok=True)

    @_locked
    def set_gear_active(self, gid, active):
        self._db.execute("UPDATE gear SET active=? WHERE id=?", (1 if active else 0, int(gid)))
        self._db.commit()
        return dict(ok=True)

    @_locked
    def delete_gear(self, gid):
        return self._take("gear", "id", [int(gid)])

    # ---- first-run setup
    @_locked
    def setup_info(self):
        groups = {}
        for n, (g, _) in PRESETS.items():
            if g != "Custom":
                groups.setdefault(g, []).append(n)
        return dict(
            levels=[dict(key=k, label=v["label"], sub=v["sub"], hours=v["hours"]) for k, v in LEVELS.items()],
            all_sports=ALL_SPORTS,
            presets=groups,
            done=P.get("setup_done", False),
            values=dict(
                name=P["name"],
                units=P["units"],
                sex=P["sex"],
                theme=P.get("theme", "system"),
                # fresh installs start blank so nobody keeps the placeholder body stats by accident
                age=P["age"] if P.get("setup_done") else "",
                weight=to_ui("weight", P["weight_kg"]) if P.get("setup_done") else "",
                height=to_ui("height", P["height_cm"]) if P.get("setup_done") else "",
                sports=P["sports"],
                days=P["days_per_week"],
                long_day=P["long_day"],
            ),
            today=dt.date.today().isoformat(),
        )

    @_locked
    def setup_from_log(self):
        """Read-only: the setup answers an imported history already holds, each with where it comes from."""
        today = dt.date.today()
        rows = [r for r in self._workouts() if r["dur_s"]]
        if not rows:
            return dict(ok=False, error="There are no workouts to read yet")
        last = min(today, dt.date.fromisoformat(rows[0]["date"]))
        ago = lambda n: (last - n * ONE).isoformat()
        near = [r for r in rows if r["date"] > ago(180)]
        vals, why = {}, {}
        time = {}
        for r in near:
            time[r["sport"]] = time.get(r["sport"], 0) + r["dur_s"]
        whole = sum(time.values())
        sports = [s for s in ALL_SPORTS if s != "Other" and time.get(s, 0) >= 0.04 * whole
                  and sum(r["sport"] == s for r in near) >= 3]
        if sports:
            vals["sports"] = sports
            top = max(sports, key=time.get)
            doing = dict(Run="running", Bike="riding", Swim="swimming").get(top, top.lower())
            why["sports"] = f"{time[top] / whole:.0%} of your last six months was {doing}"
        # an ordinary week: the middle one of the last eight that had any training in them
        by_week, by_day = {}, {}
        for r in near:
            d = dt.date.fromisoformat(r["date"])
            by_week.setdefault(d - ONE * d.weekday(), []).append(r)
            by_day[d] = by_day.get(d, 0) + r["dur_s"]
        weeks = sorted(by_week)[-9:-1] or sorted(by_week)
        mid = lambda xs: sorted(xs)[len(xs) // 2]
        hours = mid([sum(r["dur_s"] for r in by_week[w]) / 3600 for w in weeks])
        days = mid([len({r["date"] for r in by_week[w]}) for w in weeks])
        vals["hours"], vals["days"] = f"{max(1, round(hours * 2) / 2):g}", str(max(3, min(7, days)))
        why["hours"] = f"A typical week of yours: {_hm(hours * 3600)} over {days} day{'s' if days != 1 else ''}"
        longs = [0] * 7
        for w in weeks:
            d = max((w + ONE * k for k in range(7)), key=lambda d: by_day.get(d, 0))
            longs[d.weekday()] += 1
        vals["long_day"] = str(longs.index(max(longs)))
        why["long_day"] = f"Your longest day was {DOW[longs.index(max(longs))]} in {max(longs)} of {len(weeks)} weeks"
        vals["level"] = next((k for k in ("competitive", "experienced", "recreational")
                              if hours >= LEVELS[k]["hours"][0]), "new")
        # the run that says the most about fitness: the one that would make the fastest threshold pace
        year = [r for r in rows if r["date"] > ago(365)]
        when = lambda r: f"{dt.date.fromisoformat(r['date']):%b %Y}"
        runs = [(threshold_from_race(r["dist_km"], r["dur_s"]), r) for r in year if r["sport"] == "Run"
                and (r["dist_km"] or 0) >= 3 and SAY_SPEED["Run"][0] < r["dist_km"] / (r["dur_s"] / 3600) < 23]
        if runs:
            thr, r = min(runs, key=lambda x: x[0])
            vals.update(run_mode="pace", run_pace=to_ui("pace", thr))
            why["run_pace"] = f"From your {fd('dist', round(r['dist_km'], 1))} in {hms(r['dur_s'])}, {when(r)}"
        # what a ride of that length says at the least: nobody holds FTP for two hours, or only FTP for twenty minutes
        share = lambda s: 1.05 if s < 2400 else 1.0 if s < 4500 else 0.94 if s < 7200 else 0.87
        rides = [(max(r["np_w"] or 0, r["avg_w"]) / share(r["dur_s"]), r) for r in year
                 if r["sport"] == "Bike" and r["avg_w"] and r["est_w"] is None and 1200 <= r["dur_s"] <= 10800]
        if rides:
            ftp, r = max(rides, key=lambda x: x[0])
            vals["ftp"] = f"{ftp:.0f}"
            why["ftp"] = f"From your strongest {_hm(r['dur_s'])}, {when(r)}. It may well be higher"
        swims = [(r["dur_s"] / (r["dist_km"] * 10) - (0 if r["dist_km"] >= 1.4 else -2), r) for r in year
                 if r["sport"] == "Swim" and 0.35 <= (r["dist_km"] or 0) <= 4 and r["dur_s"] / (r["dist_km"] * 10) > 52]
        if swims:
            css, r = min(swims, key=lambda x: x[0])
            vals["css"] = to_ui("swim", css)
            why["css"] = f"From your {swim_dist_ui(r['dist_km'])} in {hms(r['dur_s'])}, {when(r)}"
        hot = sorted((r for r in year if r["track"] and r["avg_hr"]), key=lambda r: -r["avg_hr"])[:30]
        tops = [x for x in (track_top_hr(r["track"]) for r in hot) if x]
        if len(tops) >= 3 and 140 <= max(tops) <= 220:
            vals["max_hr"] = f"{max(tops):.0f}"
            why["max_hr"] = "The highest your watch has held"
        first = dt.date.fromisoformat(rows[-1]["date"])
        return dict(ok=True, values=vals, why=why, n=len(rows), since=f"{first:%B %Y}", hours=round(
            sum(r["dur_s"] for r in rows) / 3600))

    @_locked
    def complete_setup(self, f):
        """Apply the wizard in one go. Blank fitness fields are estimated from experience level, age and weight."""
        try:
            P["units"] = f.get("units") if f.get("units") in ("imperial", "metric") else P["units"]
            age = int(float(f.get("age") or 0))
            kg, cm = from_ui("weight", f.get("weight") or 0), from_ui("height", f.get("height") or 0)
            if not 10 <= age <= 100:
                raise ValueError("Enter an age between 10 and 100", 0)
            if not 30 <= kg <= 250 or not 120 <= cm <= 230:
                raise ValueError("Check your weight and height", 0)
            sports = [x for x in ALL_SPORTS if x in (f.get("sports") or [])]
            if not sports:
                raise ValueError("Pick at least one sport", 1)
            L = LEVELS.get(f.get("level"))
            if not L:
                raise ValueError("Pick your experience level", 1)
            hours = float(f.get("hours") or L["hours"][0])
            num_or = lambda k, default: float(f[k]) if str(f.get(k) or "").strip() else default
            max_hr = num_or("max_hr", round(208 - 0.7 * age))  # Tanaka
            est = {
                "ftp": not str(f.get("ftp") or "").strip(),
                "css": not str(f.get("css") or "").strip(),
                "max_hr": not str(f.get("max_hr") or "").strip(),
            }
            upd = dict(
                name=(f.get("name") or "").strip(),
                sex=f.get("sex") if f.get("sex") in ("M", "F") else "M",
                age=age,
                weight_kg=kg,
                height_cm=cm,
                sports=sports,
                theme=f.get("theme") or "system",
                ftp=num_or("ftp", round(L["wkg"] * kg / 5) * 5),
                max_hr=max_hr,
                lthr=round(max_hr * 0.89),
                rest_hr=num_or("rest_hr", 60),
                weekly_hours=hours,
                peak_hours=round(min(max(hours + 2, L["hours"][1]), hours * 1.6), 1),  # more than that is another plan
                days_per_week=int(f.get("days") or 6),
                long_day=int(f.get("long_day") or 6),
                css=from_ui("swim", f["css"]) if not est["css"] else L["css"],
                plan_start=dt.date.today().isoformat(),
                plan_race="",
                setup_done=True,
            )
            mode = f.get("run_mode")
            if mode == "race":
                km, t = float(f.get("run_race_km") or 0), parse_clock(f.get("run_race_time") or 0)
                if km <= 0 or t <= 0:
                    raise ValueError("Enter your race distance and finish time, or pick another option", 2)
                upd.update(run_thr_pace=threshold_from_race(km, t), recent_race_km=km, recent_race_s=t)
            elif mode == "pace":
                upd.update(run_thr_pace=from_ui("pace", f.get("run_pace") or ""), recent_race_km=0.0, recent_race_s=0.0)
            else:
                upd.update(run_thr_pace=L["thr"], recent_race_km=0.0, recent_race_s=0.0)
            est["run"] = mode not in ("race", "pace")
            if not 150 < upd["run_thr_pace"] < 900 or not 40 < upd["css"] < 400 or not 50 < upd["ftp"] < 600:
                raise ValueError("One of your fitness numbers looks off. Check the format (m:ss for paces)", 2)
        except (ValueError, TypeError) as e:
            msg, step = (e.args + (None, None))[:2] if e.args else ("Check the form", None)
            return dict(ok=False, error=str(msg), step=step if isinstance(step, int) else 2)
        first = not P.get("setup_done")
        P.update(upd)
        self._save()
        if first:  # history imported before these thresholds were known was scored against placeholders
            self._rescore("dur_s>0", "Scored your workouts with your own thresholds")
        race = None
        if f.get("race_preset") in PRESETS and f.get("race_date"):
            legs = [dict(sport=sp, dist=leg_dist_ui(sp, km), elev="0") for sp, km in PRESETS[f["race_preset"]][1]]
            r = self.save_race(
                dict(
                    name=(f.get("race_name") or "").strip() or f["race_preset"],
                    date=f["race_date"],
                    preset=f["race_preset"],
                    priority="A",
                    legs=legs,
                    temp=to_ui("temp", 18),
                )
            )
            if not r["ok"]:
                return dict(ok=False, error=r["error"], step=3)
            race = f.get("race_name") or f["race_preset"]
        hz = hr_zones(P)
        return dict(
            ok=True,
            race=race,
            summary=[
                dict(
                    label="Run threshold pace",
                    value=fd("pace", P["run_thr_pace"]),
                    est=est["run"],
                    show="Run" in sports,
                ),
                dict(label="Bike FTP", value=f"{P['ftp']:.0f} W", est=est["ftp"], show="Bike" in sports),
                dict(label="Swim CSS", value=fd("swim", P["css"]), est=est["css"], show="Swim" in sports),
                dict(label="Max heart rate", value=f"{P['max_hr']:.0f} bpm", est=est["max_hr"], show=True),
                dict(
                    label="Easy (Z2) heart rate",
                    value=f"{hz[1][1]:.0f}–{hz[1][2]:.0f} bpm",
                    est=est["max_hr"],
                    show=True,
                ),
                dict(
                    label="Weekly hours", value=f"{P['weekly_hours']:g} → {P['peak_hours']:g} h", est=False, show=True
                ),
            ],
        )

    # ---- sync: client side. A device can pair with any number of hubs ("peers"), each with its own progress.
    def _peer(self, pid=None):
        """A paired hub by id, or the first one. A device that never paired gets an empty placeholder so a sync
        driver can still run against it, as the engine's own tests do."""
        if not P["sync_peers"]:
            blank = dict(name="", host="", code="", remote_rev=0, pushed_rev=0, last="", echo=[])
            P["sync_peers"] = [dict(id=secrets.token_hex(4), **blank)]
        return next((p for p in P["sync_peers"] if p["id"] == pid), None) if pid else P["sync_peers"][0]

    def _peer_view(self):
        return [dict(id=p["id"], name=p["name"], host=p["host"], last=p["last"]) for p in P["sync_peers"] if p["code"]]

    @_locked
    def sync_peers(self):
        return dict(peers=self._peer_view())

    @_locked
    def sync_request(self, peer=None):
        """What this device sends to a hub. `mark` is confirmed with sync_response once the hub accepted it."""
        pr = self._peer(peer)
        if not pr:
            return dict(peer=None, host="", code="", mark=current_rev(self._db), body=None)
        skip, login = [tuple(e) for e in pr["echo"]], self._drive_pass_on()
        return dict(
            peer=pr["id"],
            host=pr["host"],
            code=pr["code"],
            mark=current_rev(self._db),
            body=dict(
                since=pr["remote_rev"],
                device=this_device(P),
                want_drive=self._drive_wants(),
                has_drive=bool(login),
                changes=collect_changes(self._db, pr["pushed_rev"], skip),
                # the login itself only goes to a hub that asked for it, which it does when it hears there is one
                **(dict(drive=login) if login and pr["id"] in self._drive_wanted else {}),
            ),
        )

    @_locked
    def sync_response(self, resp, mark, peer=None):
        """Takes in what the hub answered. `again`: the hub wants something this device has yet to send, so go once
        more."""
        pr = self._peer(peer)
        if not pr:
            return dict(ok=False, error="That PC isn't paired any more.")
        pid = pr["id"]
        # what arrives is stamped with fresh revs so the other paired PCs get it too, and those revs are noted as
        # this peer's own so they are never sent back to it
        mine = dict(pr)
        n, before, after = self._merge(resp["changes"])
        if resp.get("drive") and self._drive_wants():
            self._drive_take(resp["drive"], int(mark), before, after)
        again = bool(resp.get("want_drive") and self._drive_pass_on() and pid not in self._drive_wanted)
        (self._drive_wanted.add if again else self._drive_wanted.discard)(pid)
        pr = self._peer(pid)  # load_profile rebuilt the list; an unsaved placeholder is not in it
        if pr is None:
            pr = mine
            P["sync_peers"] = [*P["sync_peers"], pr]
        pr.update(
            name=(resp.get("device") or {}).get("name") or pr["name"],
            remote_rev=resp["changes"]["rev"],
            pushed_rev=int(mark),
            last=dt.datetime.now().isoformat(timespec="seconds"),
            echo=[[before, after]] if after > before else [],
        )
        save_profile(self._db, touch=False)
        return dict(ok=True, received=n, sent=resp.get("received", 0), hub=pr["name"] or resp.get("name", ""),
                    again=again)

    def _merge(self, ch):
        """Another device's changes into this database. Returns how many, and the revs they were stamped with."""
        ftp, before = P["ftp"], current_rev(self._db)
        n = apply_changes(self._db, ch, hub=True)
        after = current_rev(self._db)
        load_profile(self._db)
        if P["ftp"] != ftp:  # an FTP changed on another device re-scores rides here as it would have there
            self._rescore_power()
        return n, before, after

    @_locked
    def sync_pair(self, host, code, name=""):
        """Pair with a hub. The same address again re-pairs it (new code, start over); a new one is added."""
        host, code = (host or "").strip(), (code or "").strip().upper()
        peers = P["sync_peers"]
        same = next((p for p in peers if host and p["host"] == host), None)
        old = same or next((p for p in peers if not p["code"]), None)
        fresh = dict(name=(name or "").strip()[:40] or (old["name"] if old else ""), host=host, code=code)
        fresh.update(remote_rev=0, pushed_rev=0, last="", echo=[])
        pid = old["id"] if old else secrets.token_hex(4)
        kept = [dict(p, **fresh) if p is old else p for p in peers]
        P["sync_peers"] = kept if old else [*kept, dict(id=pid, **fresh)]
        save_profile(self._db, touch=False)
        return dict(ok=True, peer=pid)

    @_locked
    def sync_set_host(self, host, peer=None):
        """The PC moved to a new address (found by discovery): keep sync progress, just update where it lives."""
        pr = self._peer(peer)
        if pr:
            pr["host"] = (host or "").strip()
            save_profile(self._db, touch=False)
        return dict(ok=True)

    @_locked
    def sync_unpair(self, peer=None):
        """Leave one PC, or all of them. Whatever already synced stays here."""
        P["sync_peers"] = [p for p in P["sync_peers"] if peer and p["id"] != peer]
        save_profile(self._db, touch=False)
        return dict(ok=True)

    def sync_now(self, peer=None):
        """Sync with one paired hub, or with every one of them. The phone overrides this with its own driver in
        bridge.js (native HTTP); this is the computer's, so a laptop pairs exactly the way a phone does.
        With several hubs, what one hands over still has to reach the others, so after a first pass that received
        anything the hubs that answered get a second one. Deliberately not @_locked: it blocks on the network, and
        the pieces it calls take the lock themselves."""
        ids = [peer] if peer else [p["id"] for p in P["sync_peers"] if p["code"]]
        if not ids:
            return dict(ok=False, error="This device isn't paired with another one yet.")
        results, got, sent = {}, 0, 0
        for i in ids:
            results[i] = self._sync_one(i, budget=30 if len(ids) == 1 else 8)
            got, sent = got + results[i].get("received", 0), sent + results[i].get("sent", 0)
        if len(ids) > 1 and got:
            for i in [i for i in ids if results[i]["ok"]]:
                again = self._sync_one(i, budget=8)
                got, sent = got + again.get("received", 0), sent + again.get("sent", 0)
                results[i] = dict(again, moved=results[i].get("moved") or again.get("moved"))
        if len(ids) == 1:
            return results[ids[0]]
        label = {p["id"]: p["name"] or p["host"] for p in P["sync_peers"]}
        bad = [f"{label.get(i, i)}: {results[i]['error']}" for i in ids if not results[i]["ok"]]
        return dict(
            ok=not bad,
            received=got,
            sent=sent,
            moved=next((r["moved"] for r in results.values() if r.get("moved")), None),
            results=[dict(results[i], peer=i) for i in ids],
            error="; ".join(bad),
        )

    def _sync_one(self, pid, budget=30, more=True):
        req = self.sync_request(pid)
        if not req["code"]:
            return dict(ok=False, error="This device isn't paired with another one yet.")
        host = req["host"] and (req["host"] if ":" in req["host"] else f"{req['host']}:{SYNC_PORTS[0]}")
        status, data = post_sync(host, req["code"], req["body"]) if host else (None, {})
        moved = None
        if status is None:
            moved = host = discover_hub(host, req["code"], budget=budget)
            if not host:
                return dict(
                    ok=False,
                    error="Couldn't find that device on this network. Check both are on the same "
                    "Wi-Fi, the other one is open with Device sync on, and its firewall allows it.",
                )
            self.sync_set_host(host, pid)
            status, data = post_sync(host, req["code"], req["body"])
            if status is None:
                return dict(ok=False, error=f"Found it at {host} but the sync didn't finish. Try again.")
        if status != 200:
            return dict(ok=False, error=data.get("error") or f"The other device replied {status}")
        r = self.sync_response(data, req["mark"], pid)
        if r.get("again") and more:
            r2 = self._sync_one(pid, budget, more=False)
            r = dict(r, received=r["received"] + r2.get("received", 0), sent=r["sent"] + r2.get("sent", 0))
        return dict(r, moved=moved)

    def find_hubs(self):
        """Devices advertising a hub on this network right now. The pairing screen lists these by name so
        nobody has to read an address off one screen and type it into another.
        Not @_locked: it waits on the network for a couple of seconds and holds nothing the lock protects."""
        mine = {f"{ip}:{self._hub.server_address[1]}" for ip in lan_addresses()} if self._hub else set()
        return dict(hubs=[dict(host=h, name=n) for h, n in browse_hubs() if h not in mine])

    def _seen_device(self, dev):
        """The hub's roster of what has synced with it. Local to the hub - it is about machines, not training."""
        if not (dev or {}).get("id"):
            return
        seen = json.loads(kv_get(self._db, "devices", "{}"))
        seen[str(dev["id"])[:40]] = dict(
            name=str(dev.get("name") or "Device")[:40],
            kind=dev.get("kind") or "device",
            last=dt.datetime.now().isoformat(timespec="seconds"),
        )
        self._db.execute("INSERT OR REPLACE INTO kv VALUES('devices', ?)", (json.dumps(seen),))

    @_locked
    def devices(self):
        """Everything that has synced with this hub, newest first, plus what this device calls itself."""
        seen = json.loads(kv_get(self._db, "devices", "{}"))
        me = this_device(P)
        save_profile(self._db, touch=False)
        peers = self._peer_view()
        return dict(
            me=me,
            paired=bool(peers),
            host=peers[0]["host"] if peers else "",
            last=max((p["last"] for p in peers), default=""),
            peers=peers,
            list=sorted((dict(id=k, **v) for k, v in seen.items()), key=lambda d: d["last"], reverse=True),
        )

    @_locked
    def rename_device(self, name):
        P["device_name"] = (name or "").strip()[:40] or device_label()
        save_profile(self._db, touch=False)
        return dict(ok=True, name=P["device_name"])

    @_locked
    def forget_device(self, device_id):
        seen = json.loads(kv_get(self._db, "devices", "{}"))
        seen.pop(device_id, None)
        self._db.execute("INSERT OR REPLACE INTO kv VALUES('devices', ?)", (json.dumps(seen),))
        self._db.commit()
        return dict(ok=True)

    # ---- sync: desktop hub side
    def hub_exchange(self, body):
        """Handle one phone sync: merge its changes, return ours since its last sync."""
        with self._lock:
            # a phone is the authority: where its change and ours collide, its version is the one kept
            prefer = "incoming" if (body.get("device") or {}).get("kind") == "phone" else None
            before = current_rev(self._db)
            ftp = P["ftp"]
            n = apply_changes(self._db, body.get("changes") or {}, hub=True, prefer=prefer)
            after = current_rev(self._db)
            if n:
                load_profile(self._db)
            if P["ftp"] != ftp:
                self._rescore_power()
            P["hub_last"] = dt.datetime.now().isoformat(timespec="seconds")
            self._seen_device(body.get("device"))
            save_profile(self._db, touch=False)
            back = collect_changes(self._db, int(body.get("since") or 0), [(before, after)] if after > before else [])
            out = dict(changes=back, received=n, name=P["name"], device=this_device(P))
            joined = bool(body.get("drive") and self._drive_wants())
            if joined:
                # what lies in the mailbox came along with this sync, and the other device has all of ours up to
                # `since`: go on from there
                self._drive_take(body["drive"], int(body.get("since") or 0) or None, before, after)
            elif body.get("want_drive") and self._drive_pass_on():
                out["drive"] = self._drive_pass_on()
            elif body.get("has_drive") and self._drive_wants():
                out["want_drive"] = True
        if n and self._window:
            self._window.evaluate_js(f"window.onSynced && onSynced({n})")
        if joined and self._window:
            self._window.evaluate_js("window.onDriveJoined && onDriveJoined()")
        return out

    @_locked
    def hub_status(self):
        port = self._hub.server_address[1] if self._hub else None
        d = self.devices()
        if not P.get("ics_token"):
            P["ics_token"] = secrets.token_urlsafe(12)
            save_profile(self._db, touch=False)
        return dict(
            on=bool(self._hub),
            ics=[f"http://{ip}:{port}/plan.ics?k={P['ics_token']}" for ip in lan_addresses()] if port else [],
            code=P["hub_code"],
            port=port,
            addresses=[f"{ip}:{port}" for ip in lan_addresses()] if port else [],
            last=P["hub_last"],
            me=d["me"],
            devices=d["list"],
            paired=d["paired"],
            peers=d["peers"],
            host=d["host"],
            synced=d["last"],
            can_relay=not IS_PHONE,
            serve_assets=bool(P.get("serve_assets")),
            assets=[n for n in ASSET_FILES if os.path.exists(resource(n))],
        )

    @_locked
    def serve_assets_set(self, on):
        """Let paired devices fetch this device's ui.html and endurance.py, so the phone can run today's code."""
        P["serve_assets"] = bool(on)
        save_profile(self._db, touch=False)
        return self.hub_status()

    def hub_set(self, on):
        with self._lock:
            if on and not self._hub:
                if not P["hub_code"]:
                    P["hub_code"] = new_pairing_code()
                self._hub = start_hub(self)
            elif not on and self._hub:
                stop_advertising(getattr(self._hub, "mdns", None))
                self._hub.shutdown()
                self._hub.server_close()
                self._hub = None
            P["hub_on"] = bool(self._hub)
            save_profile(self._db, touch=False)
        return self.hub_status()

    @_locked
    def hub_new_code(self):
        P["hub_code"] = new_pairing_code()
        save_profile(self._db, touch=False)
        return self.hub_status()

    # ---- sync: through the athlete's own Google Drive (see DRIVE_API)
    def _drive(self):
        return json.loads(kv_get(self._db, "drive", "{}"))

    def _drive_save(self, st):
        self._db.execute("INSERT OR REPLACE INTO kv VALUES('drive', ?)", (json.dumps(st),))
        self._db.commit()

    def _drive_fresh(self, client, refresh, code, **more):
        """A device's own page in the mailbox: nothing sent, nothing read."""
        return dict(dict(client=client, refresh=refresh, code=code, tag=secrets.token_hex(5), seq=0, deltas=0,
                         pushed=None, echo=[], seen={}, who={}, last="", error=""), **more)

    def _drive_key(self):
        """The key a computer logs in with: the athlete's own, or the one built into the app. A phone's has no secret
        and Google takes it from a phone only."""
        own = self._drive().get("client")
        if own and own[1]:
            return own
        try:
            with open(resource(DRIVE_KEY_FILE), encoding="utf-8") as f:
                return drive_client(f.read())
        except (OSError, ValueError):
            return None

    @_locked
    def drive_state(self):
        st = self._drive()
        on = bool(st.get("refresh") and st.get("code"))
        return dict(on=on, waiting=bool(st.get("refresh")) and not on, has_client=bool(self._drive_key()),
                    can_login=bool(DRIVE_PHONE), left=bool(st.get("left")), dead=bool(st.get("dead")),
                    last=st.get("last", ""), error=st.get("error", ""), who=sorted(set(st.get("who", {}).values())),
                    code="-".join(re.findall(".{1,4}", st["code"])) if on else "",
                    paired=bool(self._peer_view() or self._hub))

    def _drive_ask(self, method, url, body=None, kind=None):
        """One request, answered: refreshes the login first when it has run out, and says in words what went wrong."""
        for attempt in (0, 1):
            if not self._drive_access or attempt:
                st = self._drive()
                code, text = yield drive_form(st["client"], refresh_token=st["refresh"], grant_type="refresh_token")
                if not code:
                    raise DriveError("offline", "No connection to Google Drive")
                if code != 200:
                    if "invalid_grant" in text:
                        raise DriveError("login", "Google asks you to connect again")
                    raise DriveError("google", f"Google refused the login ({code})")
                self._drive_access = json.loads(text)["access_token"]
            head = {"Authorization": f"Bearer {self._drive_access}", **({"Content-Type": kind} if kind else {})}
            code, text = yield dict(method=method, url=url, body=body, headers=head)
            if code != 401:
                break
        if not code:
            raise DriveError("offline", "No connection to Google Drive")
        if code == 403 and re.search("accessNotConfigured|SERVICE_DISABLED|has not been used", text):
            raise DriveError("setup", "The Google Drive API isn't switched on for this key. Switch it on in Google's "
                             "console.")
        if code == 403 and "storageQuota" in text:
            raise DriveError("google", "Your Google Drive is full")
        if code >= 400 and code != 404:
            raise DriveError("google", f"Google Drive replied {code}")
        return code, text

    def _drive_files(self):
        out, page = [], ""
        while True:
            q = dict(spaces="appDataFolder", pageSize=1000, fields="nextPageToken,files(id,name,modifiedTime)")
            _, text = yield from self._drive_ask("GET", f"{DRIVE_API}?" + urllib.parse.urlencode(
                dict(q, pageToken=page) if page else q))
            got = json.loads(text)
            for f in got.get("files", []):
                m = DRIVE_FILE.match(f["name"])
                if m:
                    out.append(dict(f, kind=m[1], tag=m[2], seq=int(m[3])))
            page = got.get("nextPageToken")
            if not page:
                return sorted(out, key=lambda f: f["seq"])

    def _drive_put(self, st, kind, ch):
        """Leave a file. The state is only moved on once Google has it."""
        name = f"massif-{kind}-{st['tag']}-{st['seq'] + 1:08d}"
        text = yield from drive_seal(st["code"], name, dict(device=this_device(P), changes=ch))
        edge = "massif" + secrets.token_hex(12)
        meta = json.dumps(dict(name=name, parents=["appDataFolder"]))
        body = (f"--{edge}\r\nContent-Type: application/json; charset=UTF-8\r\n\r\n{meta}\r\n"
                f"--{edge}\r\nContent-Type: text/plain\r\n\r\n{text}\r\n--{edge}--")
        yield from self._drive_ask("POST", DRIVE_UPLOAD, body, f"multipart/related; boundary={edge}")

    def _drive_talk(self):
        """One visit to the mailbox, as a conversation: yields requests, is sent (status, text), returns the result."""
        files = yield from self._drive_files()
        raw, files = [f for f in files if f["kind"] == "h"], [f for f in files if f["kind"] != "h"]
        st, got, sent, locked_out = self._drive(), 0, 0, 0
        mine = [f for f in files if f["tag"] == st["tag"]]
        if (mine[-1]["seq"] if mine else 0) != st["seq"]:
            # this copy and the mailbox disagree about what it last left: a backup was put back, the copy runs twice, or
            # the folder was emptied. Go on under a new name and read the old one like any other device's
            st["seen"][st["tag"]] = st["seq"]
            st.update(tag=secrets.token_hex(5), seq=0, deltas=0, pushed=st["pushed"] if mine else None)
            mine = []
        for tag in dict.fromkeys(f["tag"] for f in files if f["tag"] != st["tag"]):
            theirs, have = [f for f in files if f["tag"] == tag], st["seen"].get(tag, -1)
            base = max((f["seq"] for f in theirs if f["kind"] == "b"), default=-1)
            for f in [f for f in theirs if f["seq"] > have and f["seq"] >= base]:
                code, text = yield from self._drive_ask("GET", f"{DRIVE_API}/{f['id']}?alt=media")
                if code == 404:
                    continue  # tidied away since the list was made: the next visit finds what replaced it
                try:
                    box = yield from drive_open(st["code"], f["name"], text)
                except DriveError as e:
                    if e.kind != "key":
                        raise
                    locked_out += 1
                    break
                self._drive_save(st)
                n, before, after = self._merge(box["changes"])
                got += n
                if after > before:
                    st["echo"].append([before, after])
                st["seen"][tag] = f["seq"]
                st["who"][tag] = (box.get("device") or {}).get("name") or "Another device"
        for f in [f for f in raw if f["tag"] != st["tag"] and f["name"] not in st.setdefault("raw", [])]:
            code, text = yield from self._drive_ask("GET", f"{DRIVE_API}/{f['id']}?alt=media")
            try:
                if code != 404:
                    r = self.import_health((yield from drive_open(st["code"], f["name"], text))["workouts"], [])
                    got += r["added"]
                    st["raw"] = [*st["raw"], f["name"]][-200:]
                    self._drive_save(st)
            except DriveError as e:
                if e.kind != "key":
                    raise
                locked_out += 1
        mark, first = current_rev(self._db), st["pushed"] is None
        ch = collect_changes(self._db, 0 if first else st["pushed"], [] if first else [tuple(e) for e in st["echo"]])
        n = sum(map(len, ch["rows"].values())) + len(ch["tombstones"]) + bool(ch["profile"])
        if n or first:
            full = first or st["deltas"] >= DRIVE_KEEP
            if full and not first:
                ch = collect_changes(self._db, 0)
            yield from self._drive_put(st, "b" if full else "d", ch)
            sent = n
            st.update(seq=st["seq"] + 1, deltas=0 if full else st["deltas"] + 1)
            self._drive_note(st, mark)
            if full:  # everything is in the new file: the older ones, and those of a device long gone, can go
                old = (dt.datetime.now(dt.timezone.utc) - dt.timedelta(days=120)).isoformat()
                gone = [t for t in st["seen"] if all(f["modifiedTime"] < old and f["seq"] <= st["seen"][t]
                                                     for f in files if f["tag"] == t)]
                for f in mine + [f for f in files if f["tag"] in gone]:
                    yield from self._drive_ask("DELETE", f"{DRIVE_API}/{f['id']}")
        # what this phone sent while it was closed is done with once it has read Health itself: it went out above
        read = P.get("health_last") and dt.datetime.fromisoformat(P["health_last"]).timestamp()
        for f in [f for f in raw if f["tag"] == st["tag"] and read and f["seq"] < read - 6 * 3600]:
            yield from self._drive_ask("DELETE", f"{DRIVE_API}/{f['id']}")
        trouble = "Some files here were left with another Drive code and can't be read" if locked_out else ""
        self._drive_note(st, mark, last=dt.datetime.now().isoformat(timespec="seconds"), error=trouble, dead=False)
        return dict(ok=True, received=got, sent=sent)

    def _drive_note(self, st, mark, **more):
        st.update(pushed=mark, echo=[e for e in st["echo"] if e[1] > mark], **more)
        self._drive_save(st)

    def _drive_wipe(self):
        """Empty the folder and hand the login back to Google: every device's, since they share it."""
        for f in (yield from self._drive_files()):
            yield from self._drive_ask("DELETE", f"{DRIVE_API}/{f['id']}")
        yield dict(method="POST", url=DRIVE_REVOKE, body=urllib.parse.urlencode(dict(token=self._drive()["refresh"])),
                   headers={"Content-Type": "application/x-www-form-urlencoded"})
        self._drive_leave()
        return dict(ok=True)

    def _drive_page(self, client, back):
        """The address of Google's login page. What it was asked with is remembered: only the answer to this very
        question counts, and nobody who overhears it can use it."""
        state, verifier = secrets.token_urlsafe(16), secrets.token_urlsafe(48)
        self._drive_asked = dict(client=client, back=back, state=state, verifier=verifier)
        proof = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
        return f"{DRIVE_LOGIN}?" + urllib.parse.urlencode(dict(
            client_id=client[0], redirect_uri=back, response_type="code", scope=DRIVE_SCOPE, state=state,
            access_type="offline", prompt="consent", code_challenge_method="S256", code_challenge=proof))

    def _drive_enter(self, url):
        """Google sent the athlete back to `url`: turn that into a login that lasts, then open the mailbox."""
        asked, self._drive_asked = self._drive_asked or {}, None
        got = dict(urllib.parse.parse_qsl(urllib.parse.urlsplit(url or "").query))
        if not got.get("code") or got.get("state") != asked.get("state"):
            return dict(ok=False, error="Google was not connected", cancelled=True)
        code, text = yield drive_form(asked["client"], code=got["code"], code_verifier=asked["verifier"],
                                      redirect_uri=asked["back"], grant_type="authorization_code")
        new = json.loads(text) if code == 200 else {}
        if DRIVE_SCOPE not in new.get("scope", DRIVE_SCOPE).split():
            return dict(ok=False, error="Google was connected without its box for app data ticked. Try again and tick "
                        "it.")
        if not new.get("refresh_token"):
            return dict(ok=False, error=f"Google didn't hand over a login ({code or 'no connection'})")
        was, self._drive_access = self._drive(), new["access_token"]
        self._drive_save(self._drive_fresh(asked["client"], new["refresh_token"], ""))
        return (yield from self._drive_unlock(was=was if was.get("code") else None))

    def _drive_unlock(self, code="", start_over=False, was=None):
        """The last step of connecting: a code of its own for an empty folder, or the one the other devices use.
        `was` is what this device held before its login ran out: if its code still fits, it goes on where it was."""
        files = yield from self._drive_files()
        if start_over:
            for f in files:
                yield from self._drive_ask("DELETE", f"{DRIVE_API}/{f['id']}")
            files = []
        st, code = self._drive(), was["code"] if was else re.sub(r"[^A-Z2-7]", "", (code or "").upper())
        if files:
            if not code:
                return dict(ok=False, need="code", error="")
            _, text = yield from self._drive_ask("GET", f"{DRIVE_API}/{files[-1]['id']}?alt=media")
            try:
                yield from drive_open(code, files[-1]["name"], text)
            except DriveError as e:
                if e.kind != "key":
                    raise
                return dict(ok=False, need="code", error="" if was else "That code doesn't open what is in your Drive")
            if was:
                st = dict(was, client=st["client"], refresh=st["refresh"])
        elif not was:
            code = base64.b32encode(secrets.token_bytes(15)).decode()
        self._drive_save(dict(st, code=code))
        return (yield from self._drive_talk())

    @_locked
    def drive_step(self, status=None, text="", what="sync"):
        """Drives one visit from outside: called with nothing it begins and answers {ask: a request}; called with that
        request's status and text it goes on, until it answers {done: the result}. `what`: sync, wipe, or a step of
        connecting, with what it needs in `text`: login (the address Google sent back to), code, over (no code, and
        what is there may go)."""
        try:
            if status is None:
                st = self._drive()
                if what != "login" and not (st.get("refresh") and (st.get("code") or what != "sync")):
                    return dict(done=dict(ok=False, off=True, error="Google Drive isn't connected on this device"))
                self._drive_gen = (
                    self._drive_enter(text) if what == "login"
                    else self._drive_unlock(text, what == "over") if what in ("code", "over")
                    else self._drive_wipe() if what == "wipe" else self._drive_talk()
                )
                return dict(ask=next(self._drive_gen))
            if not self._drive_gen:
                return dict(done=dict(ok=False, error="Nothing to go on with"))
            return dict(ask=self._drive_gen.send((int(status), text or "")))
        except StopIteration as e:
            self._drive_gen = None
            return dict(done=e.value)
        except DriveError as e:
            self._drive_gen, self._drive_access = None, ""
            if e.kind != "offline":
                self._drive_save(dict(self._drive(), error=str(e), dead=e.kind == "login"))
            return dict(done=dict(ok=False, kind=e.kind, error=str(e)))

    def drive_sync(self, what="sync", text=""):
        """A whole visit, on a computer. Not @_locked: it waits on the network, and each step takes the lock itself."""
        if not self._drive_busy.acquire(blocking=what != "sync"):
            return dict(ok=True, busy=True, received=0, sent=0)
        try:
            r = self.drive_step(None, text, what)
            while "ask" in r:
                r = self.drive_step(*self._drive_http(r["ask"]))
            return r["done"]
        finally:
            self._drive_busy.release()

    @_locked
    def drive_login(self):
        """Where a phone sends the athlete to log in, and the kind of address (`scheme`) that leads back into the app.
        The page opens it (window.EcLogin) and brings the answer to drive_step as "login"."""
        if not DRIVE_PHONE:
            return dict(ok=False, error="This version can't log in to Google itself")
        scheme = ".".join(reversed(DRIVE_PHONE.split(".")))
        return dict(ok=True, scheme=scheme, url=self._drive_page([DRIVE_PHONE, ""], f"{scheme}:/oauth2redirect"))

    def drive_connect(self, client=None, open_url=None):
        """The same on a computer: in the athlete's own browser, which comes back to a little server here. `client` is
        the text of the file Google's console hands out. Not @_locked: it waits for a person."""
        import webbrowser
        from http.server import BaseHTTPRequestHandler, HTTPServer

        if IS_PHONE:
            return dict(ok=False, error="Connect on your computer. The phone joins by itself over Wi-Fi.")
        try:
            who = drive_client(client) if client else self._drive_key()
        except ValueError as e:
            return dict(ok=False, error=str(e))
        if not who:
            return dict(ok=False, need="client", error="Google needs a key file for this app first")
        got, asked = [], {}

        class Back(BaseHTTPRequestHandler):
            def log_message(self, *a):
                pass

            def do_GET(self):
                q = dict(urllib.parse.parse_qsl(urllib.parse.urlsplit(self.path).query))
                if q.get("state") == asked["state"]:  # anything else is not the answer to our question
                    got.append(self.path)
                say_ = "You can close this tab and go back to" if q.get("code") else "Nothing was connected. Back to"
                body = (f"<!doctype html><meta charset=utf-8><title>{APP}</title>"
                        f"<p style='font:18px system-ui;margin:3em'>{say_} {APP}.").encode()
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        srv = HTTPServer(("127.0.0.1", 0), Back)
        srv.timeout = 0.5
        with self._lock:
            page = self._drive_page(who, f"http://127.0.0.1:{srv.server_address[1]}")
            asked.update(self._drive_asked)
        self._drive_wait = True
        try:
            (open_url or webbrowser.open)(page)
            end = time.time() + 300
            while not got and self._drive_wait and time.time() < end:
                srv.handle_request()
        finally:
            srv.server_close()
        if not got:
            return dict(ok=False, error="Google was not connected" if self._drive_wait else "", cancelled=True)
        return self.drive_sync("login", got[0])

    def drive_cancel(self):
        self._drive_wait = False
        return dict(ok=True)

    @_locked
    def drive_native(self):
        """Read-only: what the phone's Swift needs to leave a workout in the mailbox while the app is closed."""
        st = self._drive()
        on = st.get("refresh") and st.get("code")
        return {k: st[k] for k in ("client", "refresh", "code", "tag")} if on else None

    @_locked
    def drive_off(self):
        """Leave the mailbox on this device. What is there stays for the others."""
        self._drive_leave()
        return dict(ok=True)

    @_locked
    def drive_join(self):
        """The athlete wants this device in after all: the next paired device that is connected may let it in."""
        st = self._drive()
        if st.pop("left", None):
            self._drive_save(st)
        return dict(ok=True)

    def _drive_leave(self):
        """`left` keeps the next Wi-Fi sync from quietly bringing back what the athlete has just switched off."""
        client = self._drive().get("client")
        self._drive_save(dict(client=client, left=True) if client else dict(left=True))
        self._drive_gen, self._drive_access = None, ""

    def _drive_wants(self):
        """Would a login from a paired device help here? Also when the one it has came to an end."""
        st = self._drive()
        return not st.get("left") and (not st.get("code") or bool(st.get("dead")))

    def _drive_take(self, box, pushed, before, after):
        """Join with what another device passed on. `pushed`: up to where the others have what is here."""
        self._drive_access = ""
        self._drive_save(self._drive_fresh(
            box["client"], box["refresh"], box["code"], seen=box["seen"], who={**box["who"], box["tag"]: box["name"]},
            pushed=pushed, echo=[[before, after]] if after > before else []))

    def _drive_pass_on(self):
        """What a paired device needs to join: the login, the code, and how far this one has read. It has just been
        given all of that over Wi-Fi, so it starts from here instead of reading the folder from the beginning."""
        st = self._drive()
        if not (st.get("refresh") and st.get("code")) or st.get("pushed") is None or st.get("dead"):
            return None
        return dict({k: st[k] for k in ("client", "refresh", "code", "who")},
                    seen={**st["seen"], st["tag"]: st["seq"]}, name=this_device(P)["name"], tag=st["tag"])

    # ---- life: habits, sleep, reminders, motivation, notifications
    def _habits(self):
        return [dict(r) for r in self._db.execute("SELECT * FROM habits WHERE NOT archived ORDER BY sort, id")]

    def _done_dates(self, uid):
        return {r["date"] for r in self._db.execute("SELECT date FROM habit_log WHERE habit=? AND done", (uid,))}

    def _quotes(self):
        return [dict(r) for r in self._db.execute("SELECT * FROM quotes ORDER BY uid")]

    def _quote_for(self, day, offset=0):
        qs = self._quotes()
        return qs[(day.toordinal() + offset) % len(qs)] if qs else None

    def _open_items(self, day, weeks=None):
        """What's still to do on `day`: planned sessions not logged, scheduled habits not ticked."""
        weeks = weeks if weeks is not None else self._plan()[1]
        planned = [x for w in weeks for x in w["sessions"] if x[0] == day and x[1] not in ("Race", "Rest")]
        items = [TEAM_TAG if is_team(x) else f"{x[1]} session" for x in not_done(planned, self._workouts(), day)]
        for h in self._habits():
            if day.weekday() in json.loads(h["days"]) and day.isoformat() not in self._done_dates(h["uid"]):
                items.append(h["name"])
        return items

    @_locked
    def life(self):
        today = dt.date.today()
        habits = []
        for h in self._habits():
            sched, done = json.loads(h["days"]), self._done_dates(h["uid"])
            first = min(done, default=today.isoformat())  # days before tracking started aren't "missed"
            week = [
                dict(
                    day=f"{d:%a}"[0],
                    date=d.isoformat(),
                    state=(
                        "done"
                        if d.isoformat() in done
                        else (
                            "off"
                            if d.weekday() not in sched
                            else "future" if d >= today or d.isoformat() < first else "missed"
                        )
                    ),
                )
                for d in (today - dt.timedelta(days=6 - k) for k in range(7))
            ]
            habits.append(
                dict(
                    uid=h["uid"],
                    name=h["name"],
                    days=sched,
                    today=today.weekday() in sched,
                    done=today.isoformat() in done,
                    streak=streak(done, sched, today),
                    week=week,
                    done84=sorted(x for x in done if x > (today - dt.timedelta(days=84)).isoformat()),
                )
            )
        tonight = bedtime_before(P, today + ONE)
        nights = [r["sleep_h"] for r in self._wellness()[:7] if r["sleep_h"]]
        return dict(
            habits=habits,
            today=today.isoformat(),
            reminders=[
                dict(
                    uid=r["uid"],
                    title=r["title"],
                    time=r["time"],
                    days=json.loads(r["days"]),
                    active=bool(r["active"]),
                    nice=fmt12(at(today, r["time"])),
                )
                for r in self._db.execute("SELECT * FROM reminders ORDER BY time")
            ],
            quotes=self._quotes(),
            quote=self._quote_for(today),
            sleep=dict(
                goal=sleep_goal(P),
                bedtime=fmt12(tonight),
                wake=fmt12(wake_on(P, today + ONE)),
                tomorrow=(today + ONE).isoformat(),
                wake_clock=f"{wake_on(P, today + ONE):%H:%M}",
                wake_once=(P.get("wake_once") or {}).get((today + ONE).isoformat()),
                winddown=fmt12(tonight - dt.timedelta(minutes=int(P["winddown"] or 0))),
                avg=round(sum(nights) / len(nights), 1) if nights else None,
                nights=len(nights),
            ),
            sleep_fields=self._fields(SLEEP_KEYS),
            notify_fields=self._fields(NOTIFY_KEYS),
            open=self._open_items(today),
        )

    @_locked
    def set_wake(self, date, hhmm):
        """Wake-up for one date only; empty hhmm goes back to the usual time. Past dates are pruned."""
        today = dt.date.today().isoformat()
        once = {d: t for d, t in (P.get("wake_once") or {}).items() if d >= today and d != date}
        if hhmm:
            try:
                h, m = clock(hhmm)
            except (ValueError, TypeError):
                return dict(ok=False, error="Pick a time")
            once[date] = f"{h:02d}:{m:02d}"
        P["wake_once"] = once
        self._save()
        return dict(ok=True)

    # ---- sessions the athlete schedules
    @_locked
    def schedule_form(self, uid=None):
        sc = next((x for x in self._scheduled() if x["uid"] == uid), None)
        tomorrow = (dt.date.today() + ONE).isoformat()
        v = sc or dict(
            date=tomorrow,
            time="07:00",
            sport=self._sports()[0] if "Run" not in self._sports() else "Run",
            kind="Easy",
            dur_s=0,
            dist_km=0,
            notes="",
        )
        h, r = divmod(int(v["dur_s"] or 0), 3600)
        return dict(
            uid=uid,
            date=v["date"],
            time=v["time"],
            sport=v["sport"],
            kind=v["kind"],
            notes=v["notes"],
            dist=leg_dist_ui(v["sport"], v["dist_km"]) if v["dist_km"] else "",
            h=h or "",
            m=r // 60 or "",
            sports=[x for x in self._sports() if x not in ("Strength", "Mobility")] or ["Run"],
            kinds=list(SCHED_KINDS),
            dist_unit=unit("dist"),
            swim_unit="yd" if imp() else "m",
            place=P["home_place"],
        )

    def _usual_duration(self, sport, kind, day):
        """How long the plan would have had you do `sport` that week: that day's session, else the week's typical one."""
        _, weeks = self._plan()
        d = dt.date.fromisoformat(day)
        wk = next((w for w in weeks if w["start"] <= d < w["start"] + 7 * ONE), None)
        same = [x for x in (wk["sessions"] if wk else []) if x[1] == sport and not is_theirs(x[5]) and x[2]]
        if not same:
            return 2700.0
        on_day = [x[2] for x in same if x[0] == d]
        secs = on_day[0] if on_day else max(x[2] for x in same) if kind == "Long" else sum(x[2] for x in same) / len(same)
        return float(round(secs / 300) * 300) or 2700.0

    @_locked
    def save_scheduled(self, f):
        try:
            day = dt.date.fromisoformat(f.get("date") or "").isoformat()
            hh, mm = clock(f.get("time") or "")
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick a day and a start time")
        sport = f.get("sport") if f.get("sport") in ALL_SPORTS else "Run"
        kind = f.get("kind") if f.get("kind") in SCHED_KINDS else "Easy"
        try:
            dist = leg_dist_from(sport, f.get("dist") or 0)
            dur = float(f.get("h") or 0) * 3600 + float(f.get("m") or 0) * 60
        except (ValueError, TypeError):
            return dict(ok=False, error="Check the distance and duration")
        sc = dict(
            uid=f.get("uid"),
            date=day,
            time=f"{hh:02d}:{mm:02d}",
            sport=sport,
            kind=kind,
            dur_s=dur,
            dist_km=dist,
            notes=(f.get("notes") or "").strip(),
        )
        if not sched_duration(P, sc) and f.get("auto"):
            sc["dur_s"] = dur = self._usual_duration(sport, kind, day)
        if not sched_duration(P, sc):
            return dict(
                ok=False,
                error="Enter a duration" + (" or a distance" if sport in PACED or sport in ("Bike", "Swim") else ""),
            )
        rec = (day, sc["time"], sport, kind, dur or None, dist or None, sc["notes"])
        if f.get("uid"):
            self._db.execute(
                "UPDATE scheduled SET date=?, time=?, sport=?, kind=?, dur_s=?, dist_km=?, notes=? WHERE uid=?",
                rec + (f["uid"],),
            )
        else:
            self._db.execute(
                "INSERT INTO scheduled(date, time, sport, kind, dur_s, dist_km, notes) VALUES(?,?,?,?,?,?,?)", rec
            )
        self._db.commit()
        return dict(ok=True)

    @_locked
    def delete_scheduled(self, uid):
        return self._take("scheduled", "uid", [uid])

    @_locked
    def session_brief(self, uid, wx=None):
        wx = wx or self._wx
        sc = next((x for x in self._scheduled() if x["uid"] == uid), None)
        if not sc:
            return None
        series = self._series()
        today = dt.date.today()
        day = dt.date.fromisoformat(sc["date"])
        ready = (
            readiness(self._wellness(), series[-1][3], active_on(self._issues(), today))[0]
            if day <= today + ONE
            else None
        )
        out = session_brief(P, sc, wx, series[-1][3], ready, active_on(self._issues(), day))
        out["place"] = P["home_place"]
        return out

    def _wx_line(self, s):
        """'4:00 PM: 72°F, cloudy · better at 7:00 AM' for an outdoor session, or ''."""
        if not self._wx or s[1] not in OUTDOOR or s[1] == "Race":
            return ""
        t = self._scheduled_time(s)
        start = at(s[0], t)
        w = wx_during(self._wx, start, start + dt.timedelta(seconds=s[2] or 3600))
        if not w:
            return ""
        return f"{fmt12(start)}: {wx_short(w)}" + (
            " · thunderstorms" if w["code"] >= 95 and "thunder" not in w["sky"].lower() else ""
        )

    def _scheduled_time(self, s):
        if sched_uid(s[5]):
            sc = next((x for x in self._scheduled() if x["uid"] == sched_uid(s[5])), None)
            if sc:
                return sc["time"]
        return session_time(P, s)

    @_locked
    def plan_brief(self, date, k):
        """Briefing for any planned session (the k-th on that day), at your usual training or practice time."""
        day = dt.date.fromisoformat(date)
        series = self._series()
        _, weeks = self._plan(series)
        on_day = [x for w in weeks for x in w["sessions"] if x[0] == day]
        if not 0 <= int(k) < len(on_day):
            return None
        s = on_day[int(k)]
        if s[1] in ("Race", "Rest"):
            return None
        if sched_uid(s[5]):
            return self.session_brief(sched_uid(s[5]))
        sc = dict(
            uid=None, date=date, time=session_time(P, s), sport=s[1], kind=kind_of(s), dur_s=s[2], dist_km=0.0, notes=""
        )
        ready = (
            readiness(self._wellness(), series[-1][3], active_on(self._issues(), dt.date.today()))[0]
            if day <= dt.date.today() + ONE
            else None
        )
        out = session_brief(P, sc, self._wx, series[-1][3], ready, active_on(self._issues(), day))
        out.update(
            place=P["home_place"],
            title=f"{s[1]}" + (f" · {P.get('team_label') or TEAM_TAG}" if is_team(s) else f" · {sc['kind'].lower()}"),
            detail=s[4],
            plan=True,
        )
        return out

    @_locked
    def set_weather(self, wx):
        """Keep the latest forecast, and record the conditions on recent outdoor workouts that don't have them yet.
        `keep` False: it comes from Apple, whose terms forbid storing it (Program License Agreement, attachment 8, 1.6).
        It lives in memory and goes with the app; workouts get their weather from Apple Health instead."""
        if not (wx or {}).get("hourly", {}).get("time"):
            return dict(ok=False, stamped=0)
        self._wx = {"hourly": wx["hourly"], "keep": wx.get("keep", True)}
        return dict(ok=True, stamped=self._stamp_weather())

    def _stamp_weather(self):
        if not self._wx["keep"]:
            return 0
        first = self._wx["hourly"]["time"][0][:10]
        n = 0
        for w in self._db.execute(
            "SELECT * FROM workouts WHERE wx_temp IS NULL AND NOT COALESCE(indoor, 0) AND date >= ? " "AND date <= ?",
            (first, dt.date.today().isoformat()),
        ).fetchall():
            if w["sport"] not in OUTDOOR:
                continue
            day = dt.date.fromisoformat(w["date"])
            team = P.get("team_on") and day.weekday() in P.get("team_days", []) and w["sport"] == P.get("team_sport")
            start = (
                dt.datetime.fromisoformat(w["start"])
                if w["start"]
                else at(day, P["team_time"] if team else P["train_time"])
            )
            c = wx_during(self._wx, start, start + dt.timedelta(seconds=w["dur_s"] or 3600))
            if c and c["dew"] is not None:
                self._db.execute(
                    "UPDATE workouts SET wx_temp=?, wx_dew=?, wx_code=?, wx_wind=? WHERE id=?",
                    (round(c["temp_max"], 1), round(c["dew"], 1), c["code"], c["wind_avg"], w["id"]),
                )
                n += 1
        if n:
            self._estimate_rides()
        self._db.commit()
        return n

    @_locked
    def set_location(self, place, lat, lon):
        P.update(home_place=str(place or "")[:80], home_lat=float(lat or 0), home_lon=float(lon or 0))
        self._save()
        return dict(ok=True)

    @_locked
    def toggle_habit(self, uid, date, done):
        self._db.execute(
            "INSERT OR REPLACE INTO habit_log(hkey, habit, date, done) VALUES(?,?,?,?)",
            (f"{uid}:{date}", uid, date, 1 if done else 0),
        )
        self._db.commit()
        return dict(ok=True)

    @_locked
    def reorder_habits(self, uids):
        """The athlete's own order for the habit list; uids not named keep their place after the named ones."""
        for n, u in enumerate(uids or []):
            self._db.execute("UPDATE habits SET sort=? WHERE uid=?", (n, str(u)))
        self._db.commit()
        return dict(ok=True)

    @_locked
    def save_habit(self, f):
        name = (f.get("name") or "").strip()
        days = sorted({int(x) for x in f.get("days") or [] if 0 <= int(x) <= 6})
        if not name or not days:
            return dict(ok=False, error="Give it a name and at least one day")
        if f.get("uid"):
            self._db.execute("UPDATE habits SET name=?, days=? WHERE uid=?", (name, json.dumps(days), f["uid"]))
        else:
            n = self._db.execute("SELECT COALESCE(MAX(sort), 0) + 1 FROM habits").fetchone()[0]
            self._db.execute("INSERT INTO habits(name, days, sort) VALUES(?,?,?)", (name, json.dumps(days), n))
        self._db.commit()
        return dict(ok=True)

    @_locked
    def delete_habit(self, uid):
        return self._take("habits", "uid", [uid])

    @_locked
    def save_reminder(self, f):
        try:
            h, m = clock(f.get("time") or "")
        except (ValueError, TypeError):
            return dict(ok=False, error="Pick a time")
        title = (f.get("title") or "").strip()
        days = sorted({int(x) for x in f.get("days") or [] if 0 <= int(x) <= 6})
        if not title or not days:
            return dict(ok=False, error="Give it a title and at least one day")
        rec = (title, f"{h:02d}:{m:02d}", json.dumps(days), 0 if f.get("active") is False else 1)
        if f.get("uid"):
            self._db.execute("UPDATE reminders SET title=?, time=?, days=?, active=? WHERE uid=?", rec + (f["uid"],))
        else:
            self._db.execute("INSERT INTO reminders(title, time, days, active) VALUES(?,?,?,?)", rec)
        self._db.commit()
        return dict(ok=True)

    @_locked
    def delete_reminder(self, uid):
        return self._take("reminders", "uid", [uid])

    @_locked
    def save_quote(self, f):
        text = (f.get("text") or "").strip().strip('"“”').strip()
        if not text:
            return dict(ok=False, error="Type the quote")
        self._db.execute(
            "INSERT INTO quotes(text, author) VALUES(?,?)", (text, (f.get("author") or "").strip() or "Unknown")
        )
        self._db.commit()
        return dict(ok=True)

    @_locked
    def delete_quote(self, uid):
        return self._take("quotes", "uid", [uid])

    @_locked
    def notification_plan(self, days=7, wx=None):
        wx = wx or self._wx
        """Local notifications for the next `days` days (the phone schedules them; iOS allows 64 pending)."""
        now = dt.datetime.now()
        today = now.date()
        weeks = self._plan()[1]
        out = []
        reminders = [r for r in self._db.execute("SELECT * FROM reminders WHERE active")]
        for k in range(days + 1):
            day = today + dt.timedelta(days=k)
            if P["notify_bedtime"]:
                bt = bedtime_before(P, day + ONE)
                when = bt - dt.timedelta(minutes=int(P["winddown"] or 0))
                out.append(
                    dict(
                        id=1000 + k,
                        at=when,
                        title="Time to wind down",
                        body=f"Lights out by {fmt12(bt)} for {sleep_goal(P):g} h before your {fmt12(wake_on(P, day + ONE))} "
                        f"wake-up. Screens away, room cool and dark.",
                    )
                )
            if P["notify_checkin"]:
                out.append(
                    dict(
                        id=2000 + k,
                        at=at(day, P["checkin_time"]),
                        title="Morning check-in",
                        body="20 seconds: how you slept, soreness and energy. It shapes today's plan.",
                    )
                )
            if P["notify_nudge"]:
                items = self._open_items(day, weeks)
                q = self._quote_for(day, 1)
                if items and q:
                    title = (
                        f"Still to do: {', '.join(items[:2])}" + (f" +{len(items) - 2} more" if len(items) > 2 else "")
                        if k == 0
                        else "Anything left on today's list?"
                    )
                    out.append(
                        dict(
                            id=3000 + k,
                            at=at(day, P["nudge_time"]),
                            title=title,
                            body=f"\u201c{q['text']}\u201d \u2014 {q['author']}",
                        )
                    )
            for i, r in enumerate(reminders):
                if day.weekday() in json.loads(r["days"]):
                    out.append(dict(id=10000 + i * 10 + k, at=at(day, r["time"]), title=r["title"], body="Reminder"))
        if (
            int(P.get("brief_min") or 0) > 0
        ):  # briefing before each scheduled session: weather, what to wear, what to bring
            for i, sc in enumerate(
                x
                for x in self._scheduled()
                if today.isoformat() <= x["date"] <= (today + dt.timedelta(days=days)).isoformat()
            ):
                b = session_brief(P, sc, wx, 0, None, [])
                start = at(dt.date.fromisoformat(sc["date"]), sc["time"])
                w = b["weather"]
                title = f"{b['title']} at {fmt12(start)}" + (f" · {w['temp']}, {w['sky'].lower()}" if w else "")
                body = ". ".join(
                    x
                    for x in (
                        ("Wear: " + ", ".join(b["wear"][:4]).lower()) if b["wear"] else "",
                        ("Bring: " + ", ".join(b["bring"][:3]).lower()) if b["bring"] else "",
                        f"Target {b['pace']}" if b["pace"] else "",
                        *b["advice"][:1],
                    )
                    if x
                )
                out.append(
                    dict(
                        id=20000 + i, at=start - dt.timedelta(minutes=int(P["brief_min"])), title=title, body=body + "."
                    )
                )
        for i, r in enumerate(
            x for x in self._races() if today.isoformat() <= x["date"] <= (today + dt.timedelta(days=days)).isoformat()
        ):
            start = at(dt.date.fromisoformat(r["date"]), r["start"])
            pr = predict(P, r, self._series()[-1][1])
            fuel = race_fueling(P, r, pr)["timeline"]
            breakfast = next((x["detail"] for x in fuel if x["what"] == "Breakfast"), "")
            w = r.get("wx")
            wear = what_to_wear(r["legs"][0]["sport"], "Race pace", w) if w else []
            body = ". ".join(
                x
                for x in (
                    f"Breakfast now: {breakfast.split('.')[0]}" if breakfast else "",
                    ("Wear: " + ", ".join(wear[:4]).lower()) if wear else "",
                    f"Predicted {hms(pr['total'])}" if pr["total"] else "",
                )
                if x
            )
            out.append(
                dict(
                    id=30000 + i,
                    at=start - dt.timedelta(hours=3),
                    title=f"Race day: {r['name']} at {fmt12(start)}" + (f" · {wx_short(w)}" if w else ""),
                    body=body + ".",
                )
            )
        out = sorted((n for n in out if n["at"] > now), key=lambda n: n["at"])[:60]
        return [dict(n, at=n["at"].isoformat(timespec="minutes")) for n in out]

    # ---- Apple Health (phone): the bridge reads HealthKit, this merges it
    @_locked
    def import_health(self, workouts, samples):
        acts, _ = health_to_data(workouts or [], [])
        added, dups, filled = self._import_activities(acts)
        if added or filled:  # a ride's route arrives here, and with it the power estimate's shape
            self._estimate_rides()
        return dict(ok=True, added=added, skipped=len(dups), **self._health_daily(samples or []))

    def _health_daily(self, samples):
        """Resting HR, HRV, sleep, weight and VO2max into the morning check-ins (see the fill rule below)."""
        _, daily = health_to_data([], samples)
        days = 0
        cols = HEALTH_COLS
        for d, vals in sorted(daily.items()):
            row = self._db.execute("SELECT * FROM wellness WHERE date=?", (d,)).fetchone()
            if not row:
                self._db.execute(
                    f"INSERT INTO wellness(date, {', '.join(cols)}, hsrc) VALUES(?,{'?,' * len(cols)}?)",
                    (d, *(vals[c] for c in cols), ",".join(c for c in cols if vals[c] is not None)),
                )
                days += 1
            else:
                # blanks are filled; a value Health wrote earlier is refreshed (the Watch is still adding to last
                # night's sleep at 6 am); a value the athlete typed always wins
                mine = {c for c in (row["hsrc"] or "").split(",") if c}
                fill = {
                    c: vals[c]
                    for c in cols
                    if vals[c] is not None and (row[c] is None or (c in mine and row[c] != vals[c]))
                }
                if fill:
                    self._db.execute(
                        f"UPDATE wellness SET {', '.join(f'{c}=?' for c in fill)}, hsrc=? WHERE date=?",
                        (*fill.values(), ",".join(sorted(mine | set(fill))), d),
                    )
                    days += 1
        # the profile's weight and VO2max follow the newest reading, so the field shows what the numbers use
        for k in ("weight_kg", "vo2max"):
            q = f"SELECT {k} FROM wellness WHERE {k} IS NOT NULL ORDER BY date DESC LIMIT 1"
            latest = self._db.execute(q).fetchone()
            if latest and abs(latest[0] - (P.get(k) or 0)) > 0.05:
                P[k] = round(latest[0], 2 if k == "weight_kg" else 1)
                self._save()
        P["health_last"] = dt.datetime.now().isoformat(timespec="seconds")
        save_profile(self._db, touch=False)
        self._db.commit()
        return dict(days=days, vo2=sum(1 for v in daily.values() if v["vo2max"] is not None))

    def _vo2(self):
        """Watch VO2max readings, oldest first, as (date, value)."""
        q = "SELECT date, vo2max FROM wellness WHERE vo2max IS NOT NULL ORDER BY date"
        return [tuple(r) for r in self._db.execute(q)]

    def _vo2_now(self, races, today):
        """The dashboard's fitness number: watch VO2max now (Apple history, else Profile), its 28-day change and
        90-day line, and the VDOT you actually race at. None without a VO2max - the tile then shows CTL."""
        vo2 = self._vo2()
        now = _vo2_on(vo2, today.isoformat(), P.get("vo2max"))
        if not now:
            return None
        then = _vo2_on(vo2, (today - dt.timedelta(days=28)).isoformat(), None)
        mp = mental_profile(self._workouts(), P, vo2, run_race_dates(races), today)
        cut = (today - dt.timedelta(days=90)).isoformat()
        return dict(v=round(now, 1), delta=round(now - then, 1) if then else None,
                    vdot=round(mp["engine"] + mp["m"], 1) if mp else None, spark=[v for d, v in vo2 if d >= cut])

    @_locked
    def race_debrief(self, id):
        """Why a race went the way it did - see race_debrief(). None for anything that isn't a hard run."""
        w = self._db.execute("SELECT * FROM workouts WHERE id=?", (int(id),)).fetchone()
        if not w:
            return None
        races = run_race_dates(self._races(forecast=False))
        vo2 = self._vo2()
        return race_debrief(w, self._workouts(), P, self._series(), self._wellness(), vo2, races)

    @_locked
    def health_state(self):
        return dict(on=P["health_on"], last=P["health_last"])

    @_locked
    def health_rescan(self):
        """Forget when Health was last read, so the next import looks back the full 90 days. Duplicates are skipped."""
        P["health_last"] = ""
        save_profile(self._db, touch=False)
        return dict(ok=True)

    @_locked
    def health_enable(self, on):
        P["health_on"] = bool(on)
        save_profile(self._db, touch=False)
        return dict(ok=True)

    # ---- file transfer without native dialogs (phone)
    @_locked
    def import_texts(self, files):
        """files: [{name, text}] for GPX/TCX/CSV, or [{name, data}] with base64 bytes for a binary .fit -
        the phone has no filesystem path to hand us, so it ships either the text or the encoded bytes."""
        import base64
        import tempfile

        folder = tempfile.mkdtemp()
        paths = []
        for f in files:
            path = os.path.join(folder, os.path.basename(f["name"]))
            if "data" in f:
                with open(path, "wb") as fh:
                    fh.write(base64.b64decode(f["data"]))
            else:
                with open(path, "w", encoding="utf-8") as fh:
                    fh.write(f["text"])
            paths.append(path)
        return self._import_paths(paths)

    @_locked
    def export_all_text(self):
        return json.dumps(
            dict(
                version=4,
                exported=dt.datetime.now().isoformat(timespec="seconds"),
                profile=P,
                **{t: [dict(r) for r in self._db.execute(f"SELECT * FROM {t}")] for t in DATA_TABLES},
            ),
            indent=1,
        )

    @_locked
    def restore_text(self, text):
        return self._restore(json.loads(text))

    # ---- zones & tests
    @_locked
    def zones(self):
        rows, today = self._workouts(), dt.date.today()
        return dict(groups=zones(P), sports=self._sports(), dist_unit=unit("dist"), swim_unit="yd" if imp() else "m",
                    fields=self._fields(THRESHOLD_KEYS), marks=zone_marks(rows, self._races(forecast=False), P, today),
                    set_on={k: v[-1][1] for k, v in P["thr_log"].items() if v[-1][1]}, today=today.isoformat())

    # ---- records & ranks
    @_locked
    def records(self):
        rows, races = self._workouts(), self._races(forecast=False)
        r, today = records(rows, races, P), dt.date.today()
        left = self._left_out(rows, races)
        return dict(r, excluded=len(left), left=left, today=today.isoformat(),
                    mental=mental_profile(rows, P, self._vo2(), run_race_dates(races)),
                    reach=rank_reach(r, P, self._series()[-1][1]), climbed=rank_climbed(rows, races, P, today))

    def _standing(self, until=None):
        """Every ranked best by key, thresholds and power included, and the rank of each sport and of all of them. With
        `until` (a date) only what had been done by the end of that day counts."""
        rows, races = self._workouts(), self._races(forecast=False)
        if until:
            rows, races = ([x for x in l if x["date"] <= until] for l in (rows, races))
        r = records(rows, races, P)
        best = {f"{e['sport']}:{e['key']}": e for e in r["events"] + r["multi"] + r["off_bike"] + r["power"]
                if e.get("have")}
        for t in r["thresholds"]:
            watts = t["sport"] == "Bike"
            best[f"{t['sport']}:thr"] = dict(
                t, label={"Bike": "FTP", "Run": "Threshold pace", "Swim": "CSS"}[t["sport"]], floor=False,
                time=f"{P['ftp']:.0f} W" if watts else t["value"], secs=0 if watts else to_secs(t["value"]))
        whole = {s["sport"]: s for s in r["by_sport"]}
        if r["overall"]:
            whole["Overall"] = r["overall"]
        return best, whole

    def _bests(self):
        return {k: e for k, e in self._standing()[0].items() if e.get("secs") and not k.endswith(":thr")}

    def _went(self, until=None):
        """`_standing`, but each event stands at the best result someone went for. Progress runs from one of those to
        the next: the average of a long session in between neither makes a promotion nor swallows one."""
        best, whole = self._standing(until)
        return {k: e.get("went") or e for k, e in best.items()}, whole

    def _new_bests(self, before):
        """Efforts that now beat what `before` held, with the rank each moved between. A first result for an event
        is reported too (first=True) but is not a promotion, and neither is the average of a longer session."""
        (was, all_was), (now, all_now) = before, self._went()
        lifts = [dict(name=k, tier=t["tier"], div=t["div"], colour=t["colour"]) for k, t in all_now.items()
                 if k in all_was and t["score"] > all_was[k]["score"] and rank_of(t) != rank_of(all_was[k])]
        out = [climbed(k, was.get(k), e) for k, e in now.items() if not was.get(k) or beats(e, was[k])]
        tried = {k.split(":")[0] for k, e in was.items() if not e["floor"] and not k.endswith(":thr")}
        for b in out:
            b.update(lifts=lifts, debut=b["first"] and b["sport"] not in tried)
        self._went_now = now
        return out

    def _shown_bests(self, now):
        """The bests this device has already shown: {key: [times]}. All of them and not just the best one: a wrong time
        that was deleted again must not keep the next true one quiet. Where nobody kept count yet, everything but the last
        days counts as shown: nobody wants their old results celebrated one by one."""
        shown = kv_get(self._db, "bests_shown")
        if shown:
            return json.loads(shown)
        old = (dt.date.today() - dt.timedelta(days=3)).isoformat()
        return {k: [e["time"]] for k, e in now.items() if (e.get("date") or "") < old}

    def _show_bests(self, keys, now=None):
        now = now or getattr(self, "_went_now", None) or self._went()[0]
        shown = self._shown_bests(now)
        for k in keys:
            if k in now:
                shown[k] = [t for t in shown.get(k, []) if t != now[k]["time"]][-11:] + [now[k]["time"]]
        self._db.execute("INSERT OR REPLACE INTO kv VALUES('bests_shown', ?)", (json.dumps(shown),))
        self._db.commit()

    @_locked
    def fresh_bests(self):
        """Read-only: new bests nobody has seen yet, because they came in by themselves: from the Watch, a file, another
        device. Told like the ones a save brings. Two weeks old at most: a history that is moved in is no news."""
        state = [tuple(self._db.execute(f"SELECT COUNT(*), MAX(updated) FROM {t}").fetchone()) for t in
                 ("workouts", "races")]
        if state == getattr(self, "_fresh_state", None):
            return dict(ok=True, new_bests=[])
        now = self._went()[0]
        shown, since = self._shown_bests(now), (dt.date.today() - dt.timedelta(days=14)).isoformat()
        new = {k: e for k, e in now.items()
               if not k.endswith(":thr") and not e["floor"] and (e.get("date") or "") >= since
               and e["time"] not in shown.get(k, [])}
        found = []
        if new:
            first = dt.date.fromisoformat(min(e["date"] for e in new.values()))
            found = [b for b in self._new_bests(self._went((first - ONE).isoformat())) if b["key"] in new]
        if not found:
            self._fresh_state = state  # asked after every change: look again only when the log has changed
        return dict(ok=True, new_bests=found)

    @_locked
    def show_bests(self, keys):
        """These are on the screen now, and won't come again on this device."""
        self._show_bests(keys, self._went()[0])
        return dict(ok=True)

    @_locked
    def trophies(self):
        """Read-only: every result someone went for, told the way `climbed` tells a new one, the highest first. What was
        only passed on the way, or worked out from a test, has no medal: there was no day it was won on."""
        best = {k: e for k, e in self._went()[0].items() if not e["floor"] and not k.endswith(":thr")}
        return [climbed(k, None, e) for k, e in sorted(best.items(), key=lambda x: -x[1]["score"])]

    @_locked
    def last_climb(self, key):
        """Read-only: how the rank held at an event ("Sport:key") was reached, as the save that did it reported it."""
        now = self._went()[0].get(key)
        if not now or now["floor"]:
            return dict(ok=False)
        while now.get("date"):  # back through the bests until one of them changed the rank
            old = self._went((dt.date.fromisoformat(now["date"]) - ONE).isoformat())[0].get(key)
            if not old or old["floor"] or rank_of(old) != rank_of(now):
                return dict(ok=True, climb=climbed(key, old, now))
            now = old
        return dict(ok=True, climb=climbed(key, None, now))

    @_locked
    def exclude_pr(self, key, ident):
        """Keep one result out of the PR for event `key` ("Sport:key"). The session stays in the log."""
        k = f"{key}@{ident}"
        if k not in P["pr_skip"]:
            P["pr_skip"] = P["pr_skip"] + [k]
            self._save()
        return dict(ok=True, id=k)

    def _left_out(self, rows, races):
        """What the athlete keeps out of a best, the last one first, each as the result it would be. One whose workout
        is gone has nothing to come back to."""
        if not P["pr_skip"]:
            return []
        found, (multi, off) = _efforts(rows, races, P)[0], _multi_efforts(races)
        names = {f"{s}:{k}": ev_label(s, lab, km) for s, k, lab, km in RECORD_EVENTS}
        names.update({f"Bike:p{n}": f"{lab} power" for n, lab, _ in POWER_EVENTS})
        whole = {k: lab for k, lab, _, _ in MULTI_EVENTS}
        out = []
        for skip in reversed(P["pr_skip"]):
            event, _, ident = skip.partition("@")
            sport, _, key = event.partition(":")
            if re.fullmatch(r"p\d+", key):
                hits = [(b[int(key[1:])], w["date"], say("pr.source.power"), w["id"]) for w in rows
                        if f"w{w['id']}" == ident for b in (ride_bests(w),) if int(key[1:]) in b]
            else:
                hits = off.get(float(key[2:])) if sport == "Brick" else found.get((sport, key)) or multi.get(key)
            hit = next((h for h in sorted(hits or []) if pr_ident(h) == ident), None)
            if hit:
                name = OFF_BIKE_LABEL.get(float(key[2:])) if sport == "Brick" else names.get(event) or whole.get(key)
                out.append(dict(id=skip, key=event, sport=sport, label=name or key, source=hit[2], date=hit[1],
                                time=watts_had(hit[0]) if key[0] == "p" and key[1:].isdigit() else hms(hit[0])))
        return out

    @_locked
    def restore_pr(self, ident):
        """Let one excluded result count again."""
        P["pr_skip"] = [k for k in P["pr_skip"] if k != ident]
        self._save()
        return dict(ok=True)

    @_locked
    def restore_prs(self):
        """Let every excluded result count again."""
        n, P["pr_skip"] = len(P["pr_skip"]), []
        self._save()
        return dict(ok=True, n=n)

    @_locked
    def pr_history(self, sport, key):
        """Read-only: every dated go at a result, a distance, a power or a threshold, best of each day, oldest first and
        graded the way its rank is. `floor` marks the average of a longer session, `easy` the distance itself, only not
        run or ridden for the result. `guess` is what the athlete's other
        results say about it today, where there is anything honest to go by."""
        rows, races, af = self._workouts(), self._races(forecast=False), age_factor(P.get("age", 30), _female(P))
        watts, kg = key[0] == "p" or (sport, key) == ("Bike", "thr"), P.get("weight_kg") or 0
        if key == "thr":
            name = {"Bike": "ftp", "Run": "run_thr_pace", "Swim": "css"}[sport]
            hits = [(v, day, "", 0) for v, day in P["thr_log"].get(name, []) if day]
            ref = ref_for(P, (sport, "thr"))
            show = (lambda v: f"{v:.0f} W") if watts else (lambda v: fd("pace" if sport == "Run" else "swim", v))
        elif watts:
            secs = int(key[1:])
            ref = next(x[2] for x in POWER_EVENTS if x[0] == secs)[1 if _female(P) else 0]
            hits = [(b[secs], w["date"], say("pr.source.pace", dist=w["sport"].lower()) if any(
                        b[secs] == v for n, v in b.items() if n > secs) else say("pr.source.power"), w["id"])
                    for w in rows if SPORT_FAMILY.get(w["sport"], w["sport"]) == "Bike"
                    for b in (ride_bests(w),) if secs in b]
            show = watts_had
        else:
            multi, off = _multi_efforts(races)
            hits = (off.get(float(key[2:])) if sport == "Brick" else None) or multi.get(key) or _efforts(
                rows, races, P)[0].get((sport, key)) or []
            show, ref = hms, event_ref(P, sport, key)
        grade = (lambda v: v / kg / af / ref * 100) if watts else (lambda v: ref / (v * af) * 100)
        by_day = {}
        for h in _kept(P, f"{sport}:{key}", hits):
            if h[1] and (not watts or kg):
                old = by_day.get(h[1])
                if not old or (h[0] > old[0] if watts else h[0] < old[0]):
                    by_day[h[1]] = h
        points, top = [], 0.0
        for d, h in sorted(by_day.items()):
            score, floor = grade(h[0]), key != "thr" and only_average(h)
            # the distance exactly, but jogged: a result, though no attempt. A best so far always counts as one
            gone_for = h[4] if len(h) > 4 else key == "thr" or not watts or score >= 0.93 * top
            points.append(dict(date=d, val=round(h[0], 1), time=show(h[0]), score=round(score, 1), source=h[2],
                               floor=floor, easy=not floor and not gone_for and score <= top,
                               wid=h[3] if len(h) > 3 else 0))
            top = top if floor else max(top, score)
        r = records(rows, races, P)
        e = next((x for x in r["events"] + r["power"] if (x["sport"], x["key"]) == (sport, key)), None)
        got = rank_guess(P, r, e, self._series()[-1][1]) if e else None
        guess = dict(tier_of(got[1]), time=show(got[0])) if got else None
        return dict(ok=True, points=points, guess=guess, today=dt.date.today().isoformat())

    @_locked
    def estimate(self, f):
        """A predicted time for any distance or event: the same model the race predictions use, at today's fitness."""
        try:
            legs = [
                dict(
                    sport=l["sport"], km=leg_dist_from(l["sport"], l["dist"]), elev=from_ui("elev", l.get("elev") or 0)
                )
                for l in f.get("legs") or []
            ]
            if not legs or any(l["sport"] not in LEG_SPORTS or l["km"] <= 0 for l in legs):
                raise ValueError("Every leg needs a distance")
            temp = from_ui("temp", f.get("temp") or to_ui("temp", 18))
        except (ValueError, KeyError, TypeError):
            return dict(ok=False, error="Check the distances")
        race = dict(
            legs=legs, temp_c=temp, t1=parse_clock(f.get("t1") or "3:00"), t2=parse_clock(f.get("t2") or "2:00")
        )
        pr = predict(P, race, self._series()[-1][1])
        total, source = pr["total"], "model"
        if not pr["modelled"]:
            total, source = None, ""
            if len(legs) == 1:
                total = log_estimate(self._workouts(), legs[0]["sport"], legs[0]["km"])
                source = "log" if total else ""
        rows = []
        for sg in pr["segs"]:
            if sg["kind"] == "trans":
                rows.append(dict(sport=sg["sport"], label=sg["sport"], time=hms(sg["secs"]), pace="", trans=True))
            else:
                t = sg["secs"] or (total if len(legs) == 1 else None)
                rows.append(
                    dict(
                        sport=sg["sport"],
                        label=leg_label(sg["sport"], sg["km"]),
                        time=hms(t) if t else "",
                        pace=sg["pace"]
                        or (event_pace(sg["sport"], t, sg["km"]) if t and sg["sport"] in ("Row", "Ski") else ""),
                    )
                )
        rank = (
            leg_rank(P, legs[0]["sport"], legs[0]["km"], total)
            if len(legs) == 1 and total and legs[0]["sport"] in ("Swim", "Bike", "Run", "Row")
            else None
        )
        return dict(
            ok=True,
            total=hms(total) if total else "",
            lo=hms(total * 0.96) if total else "",
            hi=hms(total * 1.05) if total else "",
            source=source,
            segs=rows,
            rank=rank,
            modelled=pr["modelled"],
            ctl=round(self._series()[-1][1]),
        )

    @_locked
    @_bests_after
    def apply_test(self, kind, v):
        try:
            upd = test_update(kind, v)
        except (ValueError, ZeroDivisionError, IndexError) as e:
            return dict(ok=False, error=str(e) or "Check the inputs")
        P.update(upd)
        self._save()
        self._estimate_rides()  # weight, CdA and Crr move the estimate
        done = self._rescore_power() if "ftp" in upd else None
        show = {
            "ftp": lambda x: f"FTP {x:.0f} W",
            "lthr": lambda x: f"LTHR {x:.0f} bpm",
            "max_hr": lambda x: f"Max HR {x:.0f}",
            "css": lambda x: f"CSS {fd('swim', x)}",
            "run_thr_pace": lambda x: f"Threshold {fd('pace', x)}",
        }
        msg = ", ".join(show[k](x) for k, x in upd.items() if k in show)
        return dict(ok=True, msg=msg + (". Your heart rate zones follow it now." if "hr_model" in upd else ""),
                    rescored=done["n"] if done else 0, undo=done["undo"] if done else None)

    @_locked
    def preview_test(self, kind, vals):
        """Read-only: the zones before and after a test result, and what it does to the target race's prediction."""
        try:
            upd = test_update(kind, vals)
        except (ValueError, ZeroDivisionError, IndexError, TypeError):
            return dict(ok=False, error="")
        return self._preview(upd)

    @_locked
    def preview_drift(self, key, value):
        """Read-only: what accepting a suggested threshold (apply_drift) would do to zones and the target race."""
        if key not in ("run_thr_pace", "ftp", "css", "lthr", "max_hr") or not float(value) > 0:
            return dict(ok=False, error="")
        upd = {key: float(value)}
        follow_lthr(upd)
        return self._preview(upd)

    def _preview(self, upd):
        p2, race = dict(P, **upd), None
        target = pick_target(P, self._races(), dt.date.today())
        if target:
            ctl, tsb = self._race_ctl(target)
            a, b = predict(P, target, ctl, tsb)["total"], predict(p2, target, ctl, tsb)["total"]
            if a and b:
                race = dict(name=target["name"], before=hms(a), after=hms(b), diff_s=round(b - a))
        return dict(ok=True, before=zones(P), after=zones(p2), race=race)

    @_locked
    def schedule_test(self, kind, date):
        """Put a field test on the calendar as a session of its own."""
        sport, mins, tss, desc = FIELD_TESTS.get(kind, (None,) * 4)
        if not sport:
            return dict(ok=False, error="Unknown test")
        if sport not in P["sports"]:
            sport = next((x for x in ("Run", "Bike") if x in P["sports"]), sport)
        return self.add_session(dict(date=date, sport=sport, dur_s=mins * 60, tss=tss, desc=desc))

    # ---- profile
    def _profile_value(self, k, kind):
        v = P[k]
        if isinstance(kind, tuple) or kind in ("str", "date", "bool", "sports", "weekdays", "clock"):
            return v
        return to_ui(kind, v)

    def _fields(self, keys):
        fields = []
        for k in keys:
            label, kind, hlp = PROFILE_META[k]
            sel = isinstance(kind, tuple)
            fields.append(
                dict(
                    key=k,
                    label=label,
                    kind="select" if sel else kind,
                    help=hlp,
                    options=[[str(a), b] for a, b in kind[1]] if sel else None,
                    unit=unit(kind) if not sel else "",
                    value=str(P[k]) if sel else self._profile_value(k, kind),
                )
            )
        return fields

    @_locked
    def profile(self):
        secs = [dict(title=title, fields=self._fields(keys)) for title, keys in PROFILE_SECTIONS]
        return dict(sections=secs, all_sports=ALL_SPORTS)

    @_locked
    def save_profile(self, vals):
        upd = {}
        for k, s in vals.items():
            if k == "units" or k not in PROFILE_META:
                continue
            label, kind, _ = PROFILE_META[k]
            try:
                if kind == "bool":
                    upd[k] = bool(s)
                elif kind == "sports":
                    upd[k] = [x for x in ALL_SPORTS if x in (s or [])]
                    if not upd[k]:
                        return dict(ok=False, error="Pick at least one discipline", field=k)
                elif kind == "weekdays":
                    upd[k] = sorted({int(x) for x in (s or []) if 0 <= int(x) <= 6})
                elif kind == "clock":
                    h, m = clock(s)
                    upd[k] = f"{h:02d}:{m:02d}"
                elif isinstance(kind, tuple):
                    upd[k] = type(DEFAULTS[k])(s)
                elif str(s).strip() == self._profile_value(k, kind):
                    continue  # unchanged: don't round-trip through display rounding
                else:
                    upd[k] = from_ui(kind, s)
            except (ValueError, TypeError):
                return dict(ok=False, error=f"{label}: invalid value", field=k)
        for k in ("ftp", "lthr", "run_thr_pace", "css", "weight_kg", "height_cm", "cda", "max_hr"):
            if k in upd and not upd[k] > 0:
                return dict(ok=False, error=f"{PROFILE_META[k][0]} must be greater than 0", field=k)
        note = follow_lthr(upd, vals.get("hr_model"))
        P.update(upd)
        P["units"] = vals.get("units", P["units"])
        self._save()
        self._estimate_rides()  # weight, CdA and Crr move the estimate
        done = self._rescore_power() if "ftp" in upd else None
        return dict(ok=True, rescored=done["n"] if done else 0, undo=done["undo"] if done else None, note=note,
                    model=P["hr_model"])

    # ---- data safety
    @_locked
    def data_info(self):
        folder = os.path.join(os.path.dirname(self._path), "backups") if self._path != ":memory:" else ""
        backups = sorted(glob.glob(os.path.join(folder, "data-*.db"))) if folder else []
        saved = self._db.execute("SELECT v FROM kv WHERE k='saved_at'").fetchone()
        count = lambda t: self._db.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]
        return dict(
            path=self._path,
            folder=os.path.dirname(self._path),
            saved_at=saved["v"] if saved else None,
            backups=len(backups),
            last_backup=os.path.basename(backups[-1]) if backups else None,
            counts=dict(workouts=count("workouts"), races=count("races"), wellness=count("wellness")),
        )

    def open_data_folder(self):
        folder = os.path.dirname(self._path)
        if hasattr(os, "startfile"):
            os.startfile(folder)
        else:
            subprocess.Popen(["open" if sys.platform == "darwin" else "xdg-open", folder])

    def export_all(self):
        path = self._save_dialog(f"massif-{dt.date.today()}.json", ("JSON (*.json)",))
        if not path:
            return dict(cancelled=True)
        with self._lock:
            data = dict(
                version=3,
                exported=dt.datetime.now().isoformat(timespec="seconds"),
                profile=P,
                **{t: [dict(r) for r in self._db.execute(f"SELECT * FROM {t}")] for t in DATA_TABLES},
            )
        with open(path, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=1)
        return dict(path=path)

    def import_all(self):
        import webview

        paths = self._window.create_file_dialog(webview.FileDialog.OPEN, file_types=("JSON (*.json)",))
        if not paths:
            return dict(cancelled=True)
        with open(paths[0], encoding="utf-8") as fh:
            data = json.load(fh)
        with self._lock:
            return self._restore(data)

    def _restore(self, data):
        if not isinstance(data, dict) or "profile" not in data:
            return dict(ok=False, error="Not a Massif export")
        if self._path != ":memory:":
            backup_db(self._path)  # snapshot before replacing anything
        db = self._db
        with db:
            for t in DATA_TABLES:
                db.execute(f"DELETE FROM {t}")
                for r in data.get(t, []):
                    db.execute(
                        f"INSERT INTO {t}({','.join(f'"{c}"' for c in r)}) VALUES({','.join('?' * len(r))})",
                        list(r.values()),
                    )
            db.execute("INSERT OR REPLACE INTO kv VALUES('profile', ?)", (json.dumps(data["profile"]),))
            for t in SYNC_TABLES:  # re-stamp everything so a restore propagates to paired devices
                db.execute(f"UPDATE {t} SET updated=NULL")
        load_profile(db)
        save_profile(db)
        return dict(ok=True, counts={t: len(data.get(t, [])) for t in DATA_TABLES})


def threshold_from_race(km, secs):
    """~1-hour pace (s/km) from any recent all-out run race, by inverting Riegel."""
    return 3600 / (km * (3600 / secs) ** (1 / 1.06))


def _zc_name(name):
    """A service instance name mDNS will accept, derived from what the user called this device."""
    import re

    clean = re.sub(r"[^A-Za-z0-9 _-]", "", str(name or "")).strip()[:40]
    return f"{clean or APP}.{SERVICE_TYPE}"


def advertise_hub(port, name):
    """Publish this hub on the local network. Returns a handle to stop with, or None if mDNS is unavailable -
    in which case nothing breaks, clients just fall back to searching the hard way."""
    try:
        from zeroconf import ServiceInfo, Zeroconf
    except ImportError:
        return None
    import socket

    addrs = [socket.inet_aton(ip) for ip in lan_addresses()]
    if not addrs:
        return None
    try:
        zc = Zeroconf()
        info = ServiceInfo(
            SERVICE_TYPE,
            _zc_name(name),
            addresses=addrs,
            port=port,
            properties={"app": APP_ID, "name": str(name or "")[:40]},
        )
        zc.register_service(info, allow_name_change=True)  # two PCs can share a name; mDNS renames the second
        return (zc, info)
    except OSError:
        return None


def stop_advertising(handle):
    if not handle:
        return
    zc, info = handle
    try:
        zc.unregister_service(info)
    except (OSError, RuntimeError):
        pass
    zc.close()


def browse_hubs(timeout=2.5):
    """Hubs advertising themselves right now, as [(host:port, device name)]. Empty when mDNS is unavailable or
    the network drops multicast, which is exactly when the sweep earns its keep."""
    try:
        from zeroconf import ServiceBrowser, Zeroconf
    except ImportError:
        return []
    import socket

    found = {}

    class Listener:
        def add_service(self, zc, type_, name):
            info = zc.get_service_info(type_, name, timeout=1500)
            if not info or not info.port:
                return
            label = (info.properties or {}).get(b"name", b"").decode("utf-8", "replace")
            for raw in info.addresses:
                try:
                    found[f"{socket.inet_ntoa(raw)}:{info.port}"] = label or name.split(".")[0]
                except OSError:
                    pass

        def update_service(self, *a):
            pass

        def remove_service(self, *a):
            pass

    try:
        zc = Zeroconf()
    except OSError:
        return []
    try:
        ServiceBrowser(zc, SERVICE_TYPE, Listener())
        time.sleep(timeout)
    finally:
        zc.close()
    return sorted(found.items())


def device_label():
    if IS_PHONE:
        return "iPhone"
    import socket

    try:
        return socket.gethostname().split(".")[0] or "This PC"
    except OSError:
        return "This PC"


def this_device(p):
    """Stable id and label for this install so a hub can list what syncs with it. Both are LOCAL_KEYS - if they
    synced, every device would end up claiming to be the same one."""
    if not p.get("device_id"):
        import secrets

        p["device_id"] = secrets.token_hex(6)
    if not p.get("device_name"):
        p["device_name"] = device_label()
    return dict(id=p["device_id"], name=p["device_name"], kind="phone" if IS_PHONE else "computer")


def post_sync(host, code, body, timeout=20):
    """One exchange with a hub. Returns (status, payload); status is None when nothing answered."""
    import urllib.error
    import urllib.request

    req = urllib.request.Request(
        f"http://{host}/sync",
        data=json.dumps(body).encode(),
        headers={"Content-Type": "application/json", "X-Sync-Code": code},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status, json.loads(r.read() or b"{}")
    except urllib.error.HTTPError as e:
        try:
            return e.code, json.loads(e.read() or b"{}")
        except ValueError:
            return e.code, {}
    except (urllib.error.URLError, OSError, ValueError):
        return None, {}


def probe_hub(host, code, timeout=0.8):
    """'hit' when one of our hubs answers, 'alive' when any machine does, 'dead' when nothing is there."""
    import urllib.error
    import urllib.request

    t0 = time.time()
    req = urllib.request.Request(f"http://{host}/hello", headers={"X-Sync-Code": code})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return "hit" if json.loads(r.read() or b"{}").get("app") == APP_ID else "alive"
    except urllib.error.HTTPError:
        return "alive"  # something answered - wrong code, or not us
    except (urllib.error.URLError, OSError, ValueError):
        return "alive" if time.time() - t0 < timeout * 0.75 else "dead"  # refused fast = a machine is there


def discover_hub(last_host, code, budget=30):
    """Find the hub again after the router moved it. Sweeps the saved machine's other ports, then our own /24s
    nearest-first, then the other ports of whatever answered.
    ponytail: a plain /24 sweep, same as the phone's; mDNS would be tidier but needs a dependency."""
    from concurrent.futures import ThreadPoolExecutor

    ip = (last_host or "").split(":")[0]
    known = ip.count(".") == 3 and all(part.isdigit() for part in ip.split("."))
    end, alive, found = time.time() + budget, set(), []
    for host, _name in (browse_hubs(min(2.5, budget)) if budget > 0 else []):
        if time.time() >= end:  # ask the network who is there before guessing at addresses
            return None
        if probe_hub(host, code) == "hit":
            return host

    def sweep(hosts):
        def probe(h):
            # Windows' clock ticks about every 15 ms, so a zero budget lands on exactly `end` rather than past
            # it - compare inclusively or a caller asking for no sweep still gets one.
            if found or time.time() >= end:  # someone already hit, or we are out of time: stop paying for probes
                return
            r = probe_hub(h, code)
            if r == "hit":
                found.append(h)
            elif r == "alive":
                alive.add(h.split(":")[0])

        with ThreadPoolExecutor(max_workers=48) as pool:
            list(pool.map(probe, hosts))
        return found[0] if found else None

    if known and (hit := sweep([f"{ip}:{p}" for p in SYNC_PORTS])):
        return hit
    bases = [ip.rsplit(".", 1)[0]] if known else sorted({a.rsplit(".", 1)[0] for a in lan_addresses()})
    last = int(ip.rsplit(".", 1)[1]) if known else 0
    for base in bases:
        order = sorted(range(1, 255), key=lambda i: abs(i - last)) if last else list(range(1, 255))
        if hit := sweep([f"{base}.{i}:{SYNC_PORTS[0]}" for i in order if f"{base}.{i}" != ip]):
            return hit
    if known:
        alive.add(ip)
    return sweep([f"{h}:{p}" for h in sorted(alive) for p in SYNC_PORTS[1:]]) if alive else None


def asset_bytes(name):
    """One servable asset, or None. Only the two names above, and only from where this copy of the app lives."""
    if name not in ASSET_FILES:
        return None
    try:
        with open(resource(name), "rb") as fh:
            return fh.read()
    except OSError:
        return None  # endurance.py is absent from an exe built before --add-data included it


def asset_manifest():
    """What this device can hand over, with a digest per file so the phone re-downloads only what changed."""
    out = {}
    for name in ASSET_FILES:
        raw = asset_bytes(name)
        if raw is not None:
            out[name] = dict(size=len(raw), digest=hashlib.sha256(raw).hexdigest()[:16])
    return dict(app=APP_ID, version=VERSION, name=P["name"], device=P.get("device_name") or device_label(), files=out)


# ---------------------------------------------------------------- sync through the athlete's own Google Drive
# Wi-Fi sync needs both devices awake on one network. This is the other way: each device leaves what it changed as small
# files in a folder of the athlete's own Drive that only this app can open (the appDataFolder) and picks up what the
# others left. There is still no server of ours. The files are sealed with a key Google never sees. The athlete logs in
# on one device, phone or computer; paired devices are given login and key over Wi-Fi and have nothing to log in to.
# A device writes only files of its own (`tag`, numbered), so two can never overwrite each other. A "b" file is all a
# device has, a "d" file what changed after the one before it. The later edit wins here, whoever made it: a file can be
# days old, and "the phone is the authority", the rule over Wi-Fi, would bring old rows back.
# An "h" file is a workout straight out of Apple Health, left by a phone that iOS woke for it while the app was closed
# (HealthWakePlugin.swift). Whoever opens it imports it; the phone throws its own away once it has imported the same.
DRIVE_API = "https://www.googleapis.com/drive/v3/files"
DRIVE_UPLOAD = "https://www.googleapis.com/upload/drive/v3/files?uploadType=multipart&fields=id"
DRIVE_LOGIN = "https://accounts.google.com/o/oauth2/v2/auth"
DRIVE_TOKEN = "https://oauth2.googleapis.com/token"
DRIVE_REVOKE = "https://oauth2.googleapis.com/revoke"
DRIVE_SCOPE = "https://www.googleapis.com/auth/drive.appdata"
# Google lets nobody in without a key of the app's own. A phone's is only a name (an "iOS" client: no secret, so it can
# stand here); without one a phone can't log in by itself. A computer's comes with a secret: the Windows build puts it in
# this file beside the engine (release.yml), it is in neither repository, and the athlete's own file works as well.
DRIVE_PHONE = "658379797637-fsp8ffo3stt3jlppgt2slmc2ruc7dr2d.apps.googleusercontent.com"
DRIVE_KEY_FILE = "drive-client.json"
DRIVE_FILE = re.compile(r"massif-([bdh])-([0-9a-f]+)-(\d+)$")
DRIVE_KEEP = 20  # "d" files a device leaves behind before it sums them up in one new "b"


class DriveError(Exception):
    """`kind`: offline (try later), login (connect again), key (sealed with another code), setup, or google."""

    def __init__(self, kind, msg):
        super().__init__(msg)
        self.kind = kind


# The files are sealed with AES-256-GCM, and never by this code: sealing is one more request in the conversation
# ({vault: seal or open}), which the phone's page hands to iOS (WebCrypto) and a computer to its OpenSSL. Apple asks for
# papers for any cipher an app brings along itself, so none may be written here. The answer is (200, base64), 403 when
# the key is another or the file was altered, 501 when the device can't.
def drive_key(code):
    letters = re.sub(r"[^A-Z2-7]", "", (code or "").upper()).encode()
    return base64.b64encode(hashlib.sha256(b"massif seal" + letters).digest()).decode()


def drive_seal(code, name, obj):
    """`obj` as text only a holder of `code` can read or alter. The name is signed too, so files can't be swapped."""
    flat = zlib.compressobj(6, zlib.DEFLATED, -15)  # without a header, as Apple's library writes it (HealthWakePlugin)
    data = base64.b64encode(flat.compress(json.dumps(obj).encode()) + flat.flush()).decode()
    status, out = yield dict(vault="seal", key=drive_key(code), name=name, data=data)
    if status != 200:
        raise DriveError("setup", "This device can't encrypt files for Google Drive")
    return "3." + out


def drive_open(code, name, text):
    status, out = 403, ""
    if text.startswith("3."):
        status, out = yield dict(vault="open", key=drive_key(code), name=name, data=text[2:])
    if status == 403:
        raise DriveError("key", "Sealed with another Drive code")
    if status != 200:
        raise DriveError("setup", "This device can't open the encrypted files in Google Drive")
    return json.loads(zlib.decompress(base64.b64decode(out), -15))


def _openssl():
    """The OpenSSL that Python's own ssl module runs on, or None."""
    import ctypes
    import ssl  # noqa: F401 - on Windows this is what loads it, and what makes the packaged app bring it along

    names = ("libcrypto-3.dll", "libcrypto-3-x64.dll", "libcrypto-3-arm64.dll", "libcrypto-1_1.dll")
    for name in names if os.name == "nt" else ("libcrypto.so.3", "libcrypto.so.1.1"):
        try:
            lib = ctypes.CDLL(name)
            break
        except OSError:
            continue
    else:
        return None
    at, text, num = ctypes.c_void_p, ctypes.c_char_p, ctypes.c_int
    lib.EVP_CIPHER_CTX_new.restype = lib.EVP_aes_256_gcm.restype = at
    lib.EVP_CIPHER_CTX_free.argtypes = [at]
    lib.EVP_CIPHER_CTX_ctrl.argtypes = [at, num, num, at]
    for way in ("Encrypt", "Decrypt"):
        getattr(lib, f"EVP_{way}Init_ex").argtypes = [at, at, at, text, text]
        getattr(lib, f"EVP_{way}Update").argtypes = [at, at, at, text, num]
        getattr(lib, f"EVP_{way}Final_ex").argtypes = [at, at, at]
    return lib


def drive_vault(ask):
    """A computer's answer to {vault}. Sealed data is nonce (12 bytes), text, signature (16): Apple's order as well."""
    import ctypes

    lib, seal = _openssl(), ask["vault"] == "seal"
    if not lib:
        return 501, ""
    try:
        key, data = base64.b64decode(ask["key"]), base64.b64decode(ask["data"], validate=True)
    except ValueError:
        return 403, ""
    if not seal and len(data) < 28:
        return 403, ""
    nonce, body = (secrets.token_bytes(12), data) if seal else (data[:12], data[12:-16])
    sign = ctypes.create_string_buffer(data[-16:] if not seal else b"", 16)
    name, out, n = ask["name"].encode(), ctypes.create_string_buffer(len(body) + 16), ctypes.c_int()
    init, update, final = (getattr(lib, f"EVP_{'Encrypt' if seal else 'Decrypt'}{x}")
                           for x in ("Init_ex", "Update", "Final_ex"))
    ctx = lib.EVP_CIPHER_CTX_new()
    try:
        ok = (init(ctx, lib.EVP_aes_256_gcm(), None, key, nonce) == 1
              and update(ctx, None, ctypes.byref(n), name, len(name)) == 1
              and update(ctx, out, ctypes.byref(n), body, len(body)) == 1
              and (seal or lib.EVP_CIPHER_CTX_ctrl(ctx, 0x11, 16, sign) == 1)  # what the signature has to be
              and final(ctx, ctypes.create_string_buffer(16), ctypes.byref(n)) == 1
              and (not seal or lib.EVP_CIPHER_CTX_ctrl(ctx, 0x10, 16, sign) == 1))  # what it came to
    finally:
        lib.EVP_CIPHER_CTX_free(ctx)
    if not ok:
        return 501 if seal else 403, ""
    text = out.raw[:len(body)]
    return 200, base64.b64encode(nonce + text + sign.raw if seal else text).decode()


def drive_http(ask, timeout=60):
    """One request on a computer; the phone's page does the same (talkOnce). (0, "") when nothing answered."""
    import urllib.error
    import urllib.request

    if "vault" in ask:
        return drive_vault(ask)
    data = ask["body"].encode() if ask.get("body") is not None else None
    req = urllib.request.Request(ask["url"], data=data, headers=ask["headers"], method=ask["method"])
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status, r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode("utf-8", "replace")
    except (urllib.error.URLError, OSError, ValueError):
        return 0, ""


def drive_form(client, **form):
    """A request to Google's login. A phone's key has no secret, and an empty one would be a wrong one."""
    key = dict(client_id=client[0], **(dict(client_secret=client[1]) if client[1] else {}))
    return dict(method="POST", url=DRIVE_TOKEN, body=urllib.parse.urlencode({**key, **form}),
                headers={"Content-Type": "application/x-www-form-urlencoded"})


def drive_client(text):
    """(id, secret) out of the file Google's console hands out for a "Desktop app" client."""
    try:
        d = json.loads(text)
        c = d["installed"]
        return [c["client_id"], c["client_secret"]]
    except (ValueError, KeyError, TypeError):
        raise ValueError("That isn't the file Google makes for a desktop app. In Google's console, under Clients, "
                         "create one of type \"Desktop app\" and download its JSON.") from None


def start_hub(api, port=8977):
    """Tiny HTTP server on the LAN so the other devices - a second computer, a phone - can sync with this one.
    Every request needs the pairing code; five different wrong codes lock that address out for a minute."""
    import hmac
    from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

    fails = {}  # ip -> (the distinct wrong codes tried, locked until)

    def locked(ip):
        return time.time() < fails.get(ip, (set(), 0))[1]

    def wrong(ip, attempt):
        """Five *different* wrong codes from one address lock it out for a minute. The same wrong code over and over
        is one guess, not an attack: a phone still paired with another PC offers that PC's code to every hub it
        finds, and counting each probe locked it out of the hub whose code it later had right."""
        tried, until = fails.get(ip, (set(), 0))
        if until and time.time() >= until:
            tried, until = set(), 0
        tried = tried | {attempt[:64]}
        fails[ip] = (tried, time.time() + 60 if len(tried) >= 5 else 0)

    class Hub(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def _send(self, code, obj=None):
            body = json.dumps(obj).encode() if obj is not None else b""
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Headers", "Content-Type, X-Sync-Code")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def _authorised(self):
            ip = self.client_address[0]
            if locked(ip):
                self._send(429, dict(error="Too many different wrong codes. Wait a minute."))
                return False
            given = (self.headers.get("X-Sync-Code") or "").upper().replace("-", "")
            if P["hub_code"] and hmac.compare_digest(given, P["hub_code"].replace("-", "")):
                fails.pop(ip, None)
                return True
            wrong(ip, given)
            self._send(401, dict(error="Wrong pairing code"))
            return False

        def do_OPTIONS(self):
            self._send(204)

        def _send_file(self, raw, kind):
            self.send_response(200)
            self.send_header("Content-Type", kind)
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def do_GET(self):
            route = self.path.split("?")[0]
            if route == "/plan.ics":  # a calendar app can't send the pairing header, so this link carries its own key
                ip = self.client_address[0]
                key = (self.path.partition("?k=")[2] or "").split("&")[0]
                if locked(ip):
                    return self._send(429, dict(error="Too many different wrong keys. Wait a minute."))
                if not P.get("ics_token") or not hmac.compare_digest(key, P["ics_token"]):
                    wrong(ip, key)
                    return self._send(401, dict(error="Wrong key"))
                self.send_response(200)
                body = api.export_ics_text().encode()
                self.send_header("Content-Type", "text/calendar; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                return self.wfile.write(body)
            if route == "/hello":
                if self._authorised():
                    self._send(200, dict(app=APP_ID, name=P["name"], serves_assets=bool(P.get("serve_assets"))))
            elif route == "/assets" or route.startswith("/assets/"):
                if not self._authorised():
                    return
                if not P.get("serve_assets"):
                    return self._send(403, dict(error="This device is not set up to hand over its app files."))
                if route == "/assets":
                    return self._send(200, asset_manifest())
                raw = asset_bytes(route[len("/assets/") :])
                if raw is None:
                    return self._send(404, dict(error="not an app file this device can hand over"))
                self._send_file(raw, "text/plain; charset=utf-8")
            else:
                self._send(404, dict(error="not found"))

        def do_POST(self):
            if self.path != "/sync":
                return self._send(404, dict(error="not found"))
            if not self._authorised():
                return
            size = int(self.headers.get("Content-Length") or 0)
            if size > 50 * 1024 * 1024:
                return self._send(413, dict(error="too large"))
            try:
                self._send(200, api.hub_exchange(json.loads(self.rfile.read(size) or b"{}")))
            except (ValueError, KeyError, TypeError) as e:
                self._send(400, dict(error=str(e)))

    class Server(ThreadingHTTPServer):
        # never share a port: Windows' SO_REUSEADDR would let a second hub bind a port already in use,
        # and phones would then reach whichever process answers first
        allow_reuse_address = False

        def server_bind(self):
            import socket

            if hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
                self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
            super().server_bind()

    for p_ in range(port, port + 10):
        try:
            srv = Server(("0.0.0.0", p_), Hub)
            break
        except OSError:
            continue
    else:
        raise OSError("No free port for device sync")
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    srv.mdns = advertise_hub(srv.server_address[1], P.get("device_name") or device_label())
    return srv


def version_tuple(v):
    """'v1.2.3' -> (1, 2, 3). Anything unparseable sorts lowest so a bad tag never looks like an upgrade."""
    parts = re.findall(r"\d+", str(v or ""))
    return tuple(int(x) for x in parts[:4]) or (0,)


def frozen_exe():
    """The running exe when packaged by PyInstaller, else None - a dev checkout has nothing to replace."""
    return os.path.abspath(sys.executable) if getattr(sys, "frozen", False) else None


def clear_old_build():
    """Delete the previous exe left behind by an update. Called once at startup, when it is no longer running."""
    exe = frozen_exe()
    for stale in glob.glob(exe + ".old-*") if exe else []:
        try:
            os.remove(stale)
        except OSError:
            pass  # still locked, or already gone; it will be caught next launch


def check_for_update(timeout=8):
    """Ask GitHub what the newest release is. Reports only - it downloads nothing."""
    import urllib.error
    import urllib.request

    req = urllib.request.Request(
        RELEASES_API, headers={"Accept": "application/vnd.github+json", "User-Agent": f"{APP}/{VERSION}"}
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            rel = json.loads(r.read())
    except Exception as e:  # noqa: BLE001 - a background check must never surface as a crash, whatever broke
        return dict(ok=False, error=f"Couldn't reach GitHub: {e}")
    tag = rel.get("tag_name") or ""
    asset = next((a for a in rel.get("assets") or [] if a.get("name") == ASSET_NAME), None)
    return dict(
        ok=True,
        current=VERSION,
        latest=tag.lstrip("v"),
        tag=tag,
        newer=version_tuple(tag) > version_tuple(VERSION),
        notes=(rel.get("body") or "").strip()[:2000],
        url=rel.get("html_url") or "",
        size=asset.get("size") if asset else None,
        download=asset.get("browser_download_url") if asset else None,
        installable=bool(asset) and bool(frozen_exe()),
    )


def install_update(url, expect_size=None, timeout=300):
    """Download the release exe and put it where the running one is. Returns the path that will run next time.

    Deliberately never launches anything: the app asks to be restarted, and the athlete restarts it.
    """
    import urllib.error
    import urllib.request

    exe = frozen_exe()
    if not exe:
        return dict(ok=False, error="This looks like a source checkout, so there is no exe to replace.")
    if not str(url).startswith(f"https://github.com/{UPDATE_REPO}/releases/download/"):
        return dict(ok=False, error="That download does not come from this app's releases.")
    fresh = exe + ".new"
    try:
        req = urllib.request.Request(url, headers={"User-Agent": f"{APP}/{VERSION}"})
        with urllib.request.urlopen(req, timeout=timeout) as r, open(fresh, "wb") as fh:
            shutil.copyfileobj(r, fh)
    except (urllib.error.URLError, OSError) as e:
        _quietly_remove(fresh)
        return dict(ok=False, error=f"Download failed: {e}")
    size = os.path.getsize(fresh)
    if size < 5_000_000 or (expect_size and abs(size - expect_size) > 1024):
        _quietly_remove(fresh)
        return dict(ok=False, error="The download was incomplete. Nothing has been changed.")
    old = f"{exe}.old-{int(time.time())}"
    try:
        os.chmod(fresh, 0o755)  # downloads are not executable
        os.replace(exe, old)  # renaming a running exe is allowed on Windows; overwriting it is not
        os.replace(fresh, exe)
    except OSError as e:
        if os.path.exists(old) and not os.path.exists(exe):
            os.replace(old, exe)  # put it back rather than leave the app with no exe at all
        _quietly_remove(fresh)
        return dict(ok=False, error=f"Could not replace the app: {e}")
    return dict(ok=True, restart=True)


def _quietly_remove(path):
    try:
        os.remove(path)
    except OSError:
        pass


def resource(name):
    return os.path.join(getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__))), name)


def dark_theme():
    """Resolve the theme setting; 'system' follows the OS app theme."""
    if P.get("theme") in ("light", "dark"):
        return P["theme"] == "dark"
    if sys.platform.startswith("linux"):
        try:
            out = subprocess.run(
                ["gsettings", "get", "org.gnome.desktop.interface", "color-scheme"],
                capture_output=True,
                text=True,
                timeout=2,
            ).stdout
        except (OSError, subprocess.SubprocessError):
            return False
        return "dark" in out
    try:
        import winreg

        key = winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize")
        return winreg.QueryValueEx(key, "AppsUseLightTheme")[0] == 0
    except (ImportError, OSError):
        return False


def run_app():
    import webview

    clear_old_build()  # the exe this one replaced, now that it is no longer running
    api = Api()
    with open(resource("ui.html"), encoding="utf-8") as fh:
        html = fh.read()
    if P.get("hub_on"):
        try:
            api.hub_set(True)
        except OSError:
            P["hub_on"] = False
    api._window = webview.create_window(
        APP,
        html=html,
        js_api=api,
        min_size=(1100, 700),
        maximized=True,
        background_color="#0e1013" if dark_theme() else "#f5f6f8",
    )
    webview.start()


# ---------------------------------------------------------------- self-test

# ---------------------------------------------------------------- self-test


def selftest():
    """Run the suite from ectests.py. Imported here rather than at module scope so the engine the phone
    downloads, and the packaged exe, carry none of it."""
    import ectests

    ectests.selftest()


if __name__ == "__main__":
    selftest() if "--selftest" in sys.argv else run_app()
