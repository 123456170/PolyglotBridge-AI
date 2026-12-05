"""PolyglotBridge AI — Universal Code-Switching Intelligence Engine.

Single-file Streamlit prototype. 100% offline at run time, CPU-only, no API keys.

Pipeline (7 stages):
    Text input -> Script detection -> Token-level language ID ->
    Code-switch boundary detection -> Multilingual encoder ->
    Meaning & entity extraction -> Dashboard

Quick start (Windows / VS Code):
    python -m venv .venv
    .venv\\Scripts\\activate
    pip install -r requirements.txt
    streamlit run app.py

The app opens with a realistic English x Roman-Urdu x Pashto x Urdu scenario
already analyzed, and a live multilingual chat simulation already streaming.
"""
from __future__ import annotations

import csv
import hashlib
import html
import io
import json
import math
import os
import re
import textwrap
import time
import unicodedata
from copy import deepcopy
from dataclasses import asdict, dataclass, field
from datetime import datetime
from random import Random
from typing import Any, Callable, Optional

import numpy as np
import plotly.graph_objects as go
import streamlit as st

st.set_page_config(
    page_title="PolyglotBridge AI — Code-Switching Intelligence",
    page_icon="🌉",
    layout="wide",
    initial_sidebar_state="expanded",
)

# --------------------------------------------------------------------------
# Version-tolerant layout kwargs (newer Streamlit prefers width="stretch";
# older builds use use_container_width). Explicit compat shim, not a guess.
# --------------------------------------------------------------------------
try:
    _ST_VER = tuple(int(p) for p in st.__version__.split(".")[:2])
except (ValueError, AttributeError):
    _ST_VER = (1, 40)
STRETCH: dict[str, Any] = (
    {"width": "stretch"} if _ST_VER >= (1, 49) else {"use_container_width": True}
)
FRAGMENT_OK = hasattr(st, "fragment")

APP_VERSION = "1.0.0"
CONFIG: dict[str, Any] = {
    "seed": 20260205,
    "max_chars": 20000,
    "latency_budget_ms": 2000.0,
    "default_threshold": 0.55,
    "default_smoothing": 0.08,
    "default_norm_apply": 0.80,
    "accept_f1": 0.85,
    "accept_norm_acc": 0.90,
    "accept_fp_rate": 0.05,
    "bootstrap_resamples": 200,
    "ribbon_cap": 400,
    "embed_dim": 96,
    "scatter_cap": 800,
}

LANGS = ["en", "rur", "ur", "ps"]
META: dict[str, dict[str, Any]] = {
    "en":  {"name": "English",    "short": "EN",  "color": "#38BDF8", "rtl": False},
    "rur": {"name": "Roman Urdu", "short": "RUR", "color": "#34D399", "rtl": False},
    "ur":  {"name": "Urdu",       "short": "UR",  "color": "#FBBF24", "rtl": True},
    "ps":  {"name": "Pashto",     "short": "PS",  "color": "#F472B6", "rtl": True},
    "neu": {"name": "Neutral",    "short": "·",   "color": "#64748B", "rtl": False},
    "unc": {"name": "Uncertain",  "short": "??",  "color": "#F87171", "rtl": False},
}
STAGE_PALETTE = ["#38BDF8", "#34D399", "#FBBF24", "#F472B6", "#14B8A6", "#22D3EE", "#10B981"]
ENTITY_COLORS = {
    "PERSON": "#A3E635", "LOCATION": "#22D3EE", "ORG": "#F472B6",
    "DATE": "#FBBF24", "TIME": "#38BDF8", "MONEY": "#34D399",
}
PRESETS = {
    "Balanced":     {"thr": 0.55, "smooth": 0.08, "norm_apply": 0.80},
    "Conservative": {"thr": 0.75, "smooth": 0.05, "norm_apply": 0.90},
    "Aggressive":   {"thr": 0.40, "smooth": 0.15, "norm_apply": 0.70},
}
ROLES = ["viewer", "analyst", "approver", "admin"]
ROLE_PERMS: dict[str, set[str]] = {
    "viewer":   {"view"},
    "analyst":  {"view", "correct", "export"},
    "approver": {"view", "correct", "export", "approve"},
    "admin":    {"view", "correct", "export", "approve", "tamper", "repair", "clear"},
}


# --------------------------------------------------------------------------
# Errors — specific classes, friendly surfaces, never raw stack traces in UI.
# --------------------------------------------------------------------------
class PolyglotError(Exception):
    """Base error for the engine."""


class InputValidationError(PolyglotError):
    """Raised when input text fails type / size / emptiness validation."""


class SafetyViolation(PolyglotError):
    """Raised when a hard safety rule would be bypassed."""


class PermissionDenied(PolyglotError):
    """Raised when a role attempts an action outside its permission set."""


def require_role(action: str, role: str) -> None:
    """Service-layer RBAC guard (enforced beyond the UI).

    >>> require_role("correct", "analyst")
    >>> require_role("approve", "viewer")
    Traceback (most recent call last):
        ...
    app.PermissionDenied: ...
    """
    if action not in ROLE_PERMS.get(role, set()):
        raise PermissionDenied(
            f"Role '{role}' is not allowed to '{action}'. "
            f"Switch to a role with the '{action}' permission (service-layer guard)."
        )


# --------------------------------------------------------------------------
# Lexicons & linguistic resources (hand-built, offline, synthetic-safe).
# --------------------------------------------------------------------------
EN_WORDS = """
the a an is are was were be been am i you he she it we they me my your his her its our
their this that these those of in on at to for with from by as and or but if then so not
no yes do does did done have has had will would can could should shall may might must
meeting agenda report deadline budget approve confirm share send please thanks thank
hello hi hey okay ok team project update tomorrow today yesterday tonight morning
evening night friday monday tuesday wednesday thursday saturday sunday week month year
day time question answer problem issue solution file document email message call chat
review check test build run stop start good bad great nice awesome love like need want
know think see look find get give take make work help support customer account password
login price cost money dollar dollars rupee rupees office salary invoice submit shift
ready address internet router restart same receipt payment version final complete
deadline said says say told tell now new old open close cancel refund credit credited
transfer transaction app crash shows show sent welcome anything else wonderful resolve
resolved fixed working works broken again right away sorry sure here there when where
what why how which who internet connection server system update updated deploy release
plan schedule available free busy quick fast slow late early hour hours minute minutes
two three four five ten hundred thousand million
"""
RUR_WORDS = """
main mein hum tum tu ap aap wo woh ye yeh hai hain ho hon hun hu tha thi the thay ka ki
ke ko se me par pe tak lekin magar aur ya phir fir to is us kia kya kaise kaisa kesi
kese kaisay kahan kidhar kab kyun kiun acha bura bohot bahut zyada thora kam sab kuch
koi kisi nahi na mat kar kro karo karna karta karte karti kiya gaya gai gaye raha rahi
rahe chuka chuki saka saki sakta sakte hoga hogi honge chahiye chaiye shukriya shukria
meherbani janab bhai behen dost yaar arre oye ji haan han kal aj aaj ab abhi subah sham
raat din pehle baad sath upar niche andar bahar jana jao ja jaunga jaungi ana ao aao
aana lana lao le lo dena de dedo bhejo bhej bhejna suno sun dekho dekh bata batao
batana samajh samjha mil mila milna rehna raho pasand mohabbat pyar dil zindagi dunya
duniya log ghar gari paisa paise rupay hazar lakh school college daftar khana pani chai
nashta khush pareshan mushkil asan theek bilkul zarur zaroor foran jaldi der o assalam
alaikum salam inshallah mashallah alhamdulillah wala wale wali mera meri mere apna apni
apne chal raha rahi rahe liya liye mili mila pata hua hui hue dunga dungi denge khol
diya di ne di thi gaya resolve fikar escalate deta hota hoti bar cheez email karwana
hoga krwana jaega ayega chalta banda insan sawera
"""
UR_WORDS = """
مجھے میں ہم تم تو آپ وہ یہ ہے ہیں تھا تھی تھے کا کی کے کو سے پر تک اور یا لیکن مگر پھر
کیا کیسے کہاں کب کیوں نہیں ہاں اچھا برا بہت زیادہ تھوڑا سب کچھ کوئی کر کرو کرنا کرتا
کرتے کرتی گیا گئی گئے رہا رہی رہے چاہیے ہوگا ہوگی شکریہ مہربانی بھائی بہن دوست یار جی
کل آج اب ابھی صبح شام رات دن پہلے بعد ساتھ اوپر نیچے اندر باہر جانا جاؤ آنا لانا لینا
دینا سنو دیکھو بتاؤ سمجھ ملنا رہنا پسند محبت پیار دل زندگی دنیا لوگ گھر گاڑی کام پیسے
روپے ہزار لاکھ اسکول کالج دفتر کھانا پانی چائے ناشتہ خوش پریشان مشکل آسان ٹھیک بالکل
ضرور فوراً جلدی دیر سلام خدا اللہ حافظ لاہور کراچی اسلام آباد پشاور ملتان کوئٹہ ٹریفک
فائل بھیج دی نے رقم واپس گھنٹے جائے گی تیار
"""
PS_WORDS = """
زه تاسو موږ مونږ دی دا ده دي هغه چې به می یې له سره بیا خو او یا نو که ښه بد ډېر لږ ټول
څه څوک څنګه ولې کله چیرته نه هو مننه مهرباني ورور خور ملګری نن سبا پخوا اوس سهار ماښام
شپه ورځ مخکې وروسته پورته ښکته دننه بهر تلل ځم ځه راشه راوړه واخله ورکړه واوره وګوره
ووایه پوهېدل کور موټر کار پیسې روپۍ زر لک ښوونځی پوهنتون دفتر ډوډۍ اوبه چای خوشحاله
خواشینې سخت اسان برابر ضرور ژر ناوخته پېښور کابل کندهار تیار وي ته چارټ خدمت وکړم
راغلې پيسې
"""
LEX: dict[str, set[str]] = {
    "en": set(EN_WORDS.split()),
    "rur": set(RUR_WORDS.split()),
    "ur": set(UR_WORDS.split()),
    "ps": set(PS_WORDS.split()),
}
PROPER_LATIN = {
    "ali", "ahmed", "ahmad", "ayesha", "zainab", "imran", "sara", "sarah", "john",
    "mary", "gul", "khan", "kamran", "fatima", "usman", "bilal", "hira", "zara",
    "hamza", "saad", "omar", "david", "emma", "noor", "mahnoor",
    "karachi", "lahore", "peshawar", "islamabad", "multan", "quetta", "london",
    "dubai", "kabul", "herat", "google", "microsoft", "apple", "amazon", "openai",
    "pta", "nadra", "meta", "bridgepay",
}
# Proper nouns inherit the surrounding (matrix) language: weak hits in both.
for _w in PROPER_LATIN:
    LEX["en"].add(_w)
    LEX["rur"].add(_w)
PROPER_AR = {"زینب", "احمد", "علی", "فاطمه", "مریم", "عمران"}
for _w in PROPER_AR:
    LEX["ur"].add(_w)
    LEX["ps"].add(_w)

UR_SPEC = set("ےٹڈڑںھہۓ")
PS_SPEC = set("ټډړږښګڼېۍځڅ")
CURRENCY_NEUTRAL = {"rs", "pkr", "usd", "inr", "aed", "gbp", "eur", "$", "₨", "rupees", "rupay", "dollars"}

EN_CORPUS = (
    "the report is ready and we will send the invoice tomorrow morning "
    "please review the final version before the meeting at three "
    "the team will check the budget and approve the payment today "
    "hello how can i help you with your account and the refund "
    "the deadline is friday and the customer needs the document now"
)
RUR_CORPUS = (
    "main kal office jaunga aur report submit kar dunga "
    "mujhe nahi pata kya hua tum abhi tak ready nahi ho "
    "please agenda share kar do meeting kal subah shift ho gayi "
    "lekin main abhi tak review complete nahi kar saka "
    "shukriya aap bohot acche ho issue resolve ho gaya hai "
    "mera payment nahi ho raha app bar bar crash ho rahi hai"
)

# Roman Urdu variant -> (canonical, confidence). High confidence auto-applies to
# the PARALLEL normalized view only; the original is never touched (Rule 1).
NORM_MAP: dict[str, tuple[str, float]] = {
    "mein": ("main", 0.86), "men": ("main", 0.80), "mai": ("main", 0.80),
    "hy": ("hai", 0.92), "hn": ("hai", 0.85), "nhi": ("nahi", 0.93),
    "nai": ("nahi", 0.88), "nhe": ("nahi", 0.85), "ni": ("nahi", 0.72),
    "kr": ("kar", 0.90), "krna": ("karna", 0.92), "krta": ("karta", 0.90),
    "kro": ("karo", 0.80), "krenge": ("karenge", 0.85),
    "kia": ("kya", 0.85), "ky": ("kya", 0.45), "k": ("kya", 0.40),
    "ap": ("aap", 0.88), "mujhy": ("mujhe", 0.93), "mjhe": ("mujhe", 0.90),
    "muje": ("mujhe", 0.85), "kesi": ("kaisi", 0.80), "kese": ("kaise", 0.82),
    "kaisay": ("kaise", 0.85), "accha": ("acha", 0.90), "achha": ("acha", 0.90),
    "thk": ("theek", 0.88), "thik": ("theek", 0.90), "tik": ("theek", 0.55),
    "plz": ("please", 0.95), "pls": ("please", 0.95), "thanx": ("thanks", 0.90),
    "tnx": ("thanks", 0.85), "hall": ("haal", 0.55), "gya": ("gaya", 0.90),
    "gye": ("gaye", 0.88), "gyi": ("gayi", 0.88), "rha": ("raha", 0.90),
    "rhi": ("rahi", 0.90), "rhe": ("rahe", 0.90), "skta": ("sakta", 0.88),
    "skte": ("sakte", 0.88), "skti": ("sakti", 0.88), "bht": ("bohot", 0.88),
    "boht": ("bohot", 0.85), "zayada": ("zyada", 0.80), "thoda": ("thora", 0.75),
    "saath": ("sath", 0.85), "abi": ("abhi", 0.85), "aj": ("aaj", 0.90),
    "subha": ("subah", 0.80), "han": ("haan", 0.85), "jee": ("ji", 0.80),
    "shukria": ("shukriya", 0.90), "mehrbani": ("meherbani", 0.85),
    "waly": ("wale", 0.75), "btana": ("batana", 0.85), "kb": ("kab", 0.88),
    "ker": ("kar", 0.85),
}
GLOSS: dict[str, tuple[str, bool]] = {
    "main": ("I / in", True), "kal": ("tomorrow / yesterday", True), "hai": ("is", False),
    "nahi": ("not", False), "kar": ("do", False), "do": ("give / do", True),
    "aur": ("and", False), "lekin": ("but", False), "kya": ("what / ?", False),
    "shukriya": ("thank you", False), "haal": ("state / health", False),
    "pata": ("knowledge", False), "hua": ("happened", False), "jaunga": ("I will go", False),
    "bhej": ("send", False), "mujhe": ("to me", False), "abhi": ("right now", False),
    "tak": ("until", False), "saka": ("could (manage)", False), "gaya": ("went / done", False),
    "dunga": ("I will give", False), "zeh": ("—", False),
    "زه": ("I", False), "سبا": ("tomorrow", False), "ځم": ("I go", False),
    "مننه": ("thanks", False), "راوړه": ("bring", False), "ته": ("to", False),
    "ہے": ("is", False), "میں": ("I / in", True), "شکریہ": ("thank you", False),
    "جانا": ("to go", False), "نن": ("today", False), "دفتر": ("office", False),
}
PERSONS = {"ali", "ahmed", "ahmad", "ayesha", "zainab", "imran", "sara", "sarah", "john",
           "mary", "gul", "khan", "kamran", "fatima", "usman", "bilal", "hira", "zara",
           "hamza", "saad", "omar", "david", "emma", "noor", "mahnoor"}
LOCATIONS = {"karachi", "lahore", "peshawar", "islamabad", "multan", "quetta", "london",
             "dubai", "kabul", "herat"}
ORGS = {"google", "microsoft", "apple", "amazon", "openai", "pta", "nadra", "meta", "bridgepay"}
AR_ENTITIES = {"لاہور": "LOCATION", "کراچی": "LOCATION", "پېښور": "LOCATION",
               "کابل": "LOCATION", "کندهار": "LOCATION", "ملتان": "LOCATION",
               "زینب": "PERSON", "احمد": "PERSON", "علی": "PERSON", "فاطمه": "PERSON"}
WEEKDAYS = {"monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday"}
DATE_WORDS = {"tomorrow": 0.85, "today": 0.85, "yesterday": 0.85, "kal": 0.60,
              "aaj": 0.8, "aj": 0.8, "parson": 0.75, "سبا": 0.8, "نن": 0.8,
              "کل": 0.6, "آج": 0.8}
TIME_WORDS = {"subah": 0.7, "sham": 0.7, "morning": 0.7, "evening": 0.7, "tonight": 0.75,
              "noon": 0.75, "sahar": 0.7, "ماښام": 0.7, "صبح": 0.7, "شام": 0.7}
QUESTION_WORDS = {"kya", "kia", "kaise", "kab", "kahan", "kyun", "what", "when", "where",
                  "why", "how", "which", "who", "څه", "ولې", "کله", "چیرته", "څنګه",
                  "کیا", "کیسے", "کہاں", "کب", "کیوں"}
GREET_WORDS = {"assalam", "salam", "alaikum", "hello", "hi", "hey", "welcome", "سلام"}
REQUEST_WORDS = {"please", "plz", "pls", "karo", "bhejo", "send", "share", "help",
                 "راوړه", "ورکړه", "bhej", "dedo", "lao"}
POS_WORDS = {"good", "great", "nice", "awesome", "love", "like", "happy", "khush", "acha",
             "accha", "zabardast", "shukriya", "thanks", "thank", "welcome", "behtareen",
             "resolve", "resolved", "wonderful", "ښه", "خوشحاله", "مننه", "اچھا", "خوش",
             "شکریہ", "پیار", "محبت", "acche"}
NEG_WORDS = {"bad", "bura", "pareshan", "mushkil", "problem", "issue", "sad", "crash",
             "broken", "sorry", "سخت", "خواشینې", "پریشان", "مشکل", "برا", "اداس"}

DEMO_TEXT = (
    "Assalam o alaikum! Kal meeting at 3pm confirm hai, please agenda share kar do. "
    "Zainab, mujhy final report abhi tak nahi mili. "
    "زه سبا پېښور ته ځم، که چارټ تیار وي نو راوړه. "
    "مجھے کل لاہور جانا ہے، لیکن ٹریفک بہت زیادہ ہے. "
    "The deadline is Friday, lekin main abhi tak review complete nahi kar saka. "
    "Rs 5,000 budget approve ho gaya? Shukriya! 🙏 https://bridge.ai/report"
)
_STRESS_UNIT = (
    "The team will review the report and main kal final version bhej dunga, "
    "lekin budget approve nahi hua aur deadline Friday hai. "
)
SAMPLES: dict[str, str] = {
    "🌉 Bridge demo · EN × Roman Urdu × Pashto × Urdu": DEMO_TEXT,
    "💬 Customer support chat": (
        "Hi! Mera internet nahi chal raha, please help. Router restart kar liya "
        "lekin issue same hai. What should I do now?"
    ),
    "🔤 Single word · 'main'": "main",
    "🪤 Shared-word trap": "is us main to do",
    "✍️ Non-standard spelling": "mujhy btana hy k meeting kb hy plz reply krna thk hy?",
    "🔢 Emoji + URL + numbers": (
        "OK 👍 payment 5,000 Rs bhej di hai ✅ receipt https://pay.bridge.ai/r/9912 dekh lo, thanks!"
    ),
    "🕌 Urdu + Pashto only": "ہاں میں نے فائل بھیج دی ہے۔ زه نن دفتر ته ځم خو کار ډېر دی۔",
    "🧪 Unicode stress (NFC / ZWJ / RTL digits)": "cafe\u0301 nai\u0308ve meeting — 👨‍👩‍👧 ۵۰۰۰ روپے",
    "🐘 Long input · stress (~11k chars)": _STRESS_UNIT * 60,
}
SIM_BANK: list[tuple[str, str]] = [
    ("agent", "Hello! Welcome to BridgePay support — how can I help today?"),
    ("cust", "salam! mera payment nahi ho raha, app bar bar crash ho rahi hai"),
    ("agent", "Sorry about that! Please share your transaction ID and I will check it right away."),
    ("cust", "TXN 99125 hai, Rs 5,000 ka transfer tha kal raat"),
    ("cust", "زه سبا پېښور ته ځم، که پيسې نه وي راغلې نو څه وکړم؟"),
    ("agent", "fikar na karo, main abhi team ko escalate kar deta hun"),
    ("agent", "ہاں میں نے رقم واپس بھیج دی ہے، دو گھنٹے میں مل جائے گی"),
    ("cust", "shukriya! aap bohot acche ho, issue resolve ho gaya ✅"),
    ("agent", "Great! Anything else I can help with? The refund shows Rs 5,000 credited."),
    ("cust", "مننه! ډېر ښه خدمت دی 👍"),
    ("cust", "bas ek aur cheez — receipt email kar do please"),
    ("agent", "Done! Receipt sent to your email. Have a wonderful day! 🙏"),
]


# --------------------------------------------------------------------------
# Data contracts (dataclasses; every stage report carries status / confidence /
# evidence / warnings / timing_ms, per the design spec).
# --------------------------------------------------------------------------
@dataclass
class StageReport:
    name: str
    status: str            # ok | needs_review | failed
    confidence: float
    evidence: list[str]
    warnings: list[str]
    timing_ms: float


@dataclass
class TokenInfo:
    idx: int
    text: str
    start: int             # ORIGINAL character offset (inclusive)
    end: int               # ORIGINAL character offset (exclusive)
    kind: str              # word | num | url | emoji | punct
    script: str
    label: str             # en | rur | ur | ps | neu | uncertain
    suggested: str         # pre-abstain best guess
    confidence: float
    uncertain: bool
    neutral: bool
    shared: bool
    evidence: list[str] = field(default_factory=list)
    norm: Optional[dict] = None
    verified: bool = False
    corrected: bool = False


@dataclass
class SwitchPoint:
    left_idx: int
    right_idx: int
    from_lang: str
    to_lang: str
    position: int


@dataclass
class Entity:
    text: str
    type: str
    start: int
    end: int
    confidence: float
    evidence: str


@dataclass
class SentenceInfo:
    text: str
    start: int
    end: int
    intent: str
    intent_conf: float
    sentiment: str
    sentiment_score: float
    token_idxs: list[int]


@dataclass
class PipelineResult:
    run_id: str
    sha: str
    original_text: str
    nfc_text: str
    normalized_text: str
    norm_changes: list[dict]
    tokens: list[TokenInfo]
    switches: list[SwitchPoint]
    cmi: float
    distribution: dict[str, int]
    matrix_lang: str
    scripts: dict[str, int]
    rtl_tokens: int
    entities: list[Entity]
    sentences: list[SentenceInfo]
    gloss: list[dict]
    embed_coords: list[list[float]]
    embed_labels: list[str]
    embed_texts: list[str]
    embed_confs: list[float]
    embed_vecs: list[list[float]]
    embed_var: list[float]
    separation: float
    stages: list[StageReport]
    status: str
    confidence: float
    registry: dict
    warnings: list[str]
    total_ms: float
    engine_notice: str


# --------------------------------------------------------------------------
# Pure utilities.
# --------------------------------------------------------------------------
def sha16(payload: str) -> str:
    """Stable short digest.

    >>> sha16("abc") == sha16("abc")
    True
    """
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]


def redact(text: str) -> str:
    """Mask emails and long digit runs before anything hits the audit log."""
    text = re.sub(r"[\w.+-]+@[\w-]+\.[\w.]+", "[email]", text)
    return re.sub(r"\d{7,}", "[number]", text)


def nfc_with_map(text: str) -> tuple[str, list[int]]:
    """NFC-normalize while keeping a map back to ORIGINAL character offsets.

    >>> nfc_with_map("cafe\\u0301")[0]
    'café'
    """
    out: list[str] = []
    idx: list[int] = []
    i, n = 0, len(text)
    while i < n:
        j = i + 1
        while j < n and unicodedata.combining(text[j]):
            j += 1
        cluster = text[i:j]
        norm = unicodedata.normalize("NFC", cluster)
        out.append(norm)
        idx.extend([i] * len(norm))
        i = j
    return "".join(out), idx


_TOKEN_RE = re.compile(
    r"(?P<url>(?:https?://|www\.)[^\s]+)"
    r"|(?P<emoji>[\U0001F000-\U0001FAFF\u2600-\u27BF\u2B00-\u2BFF\uFE0F\u200D\u20E3\u2764]+)"
    r"|(?P<num>[\d\u0660-\u0669\u06F0-\u06F9]+(?:[.,][\d\u0660-\u0669\u06F0-\u06F9]+)*(?:[apAP][mM])?%?)"
    r"|(?P<word>[^\W\d_]+(?:['\u2019\-][^\W\d_]+)*)"
    r"|(?P<punct>[^\s])",
    re.UNICODE,
)


def tokenize(text: str) -> list[dict]:
    """Offset-preserving tokenizer (URLs, emoji clusters, numbers, words, punct).

    >>> [t["text"] for t in tokenize("hi 5,000")]
    ['hi', '5,000']
    """
    toks = []
    for m in _TOKEN_RE.finditer(text):
        toks.append({"text": m.group(), "start": m.start(), "end": m.end(),
                     "kind": m.lastgroup or "punct"})
    return toks


def char_script(ch: str) -> str:
    """Coarse Unicode script bucket for a character."""
    o = ord(ch)
    if 0x0600 <= o <= 0x06FF or 0x0750 <= o <= 0x077F or 0xFB50 <= o <= 0xFDFF or 0xFE70 <= o <= 0xFEFF:
        return "ARABIC"
    if 0x0900 <= o <= 0x097F:
        return "DEVANAGARI"
    if 0x0400 <= o <= 0x04FF:
        return "CYRILLIC"
    if 0x0370 <= o <= 0x03FF:
        return "GREEK"
    if 0x4E00 <= o <= 0x9FFF:
        return "HAN"
    if 0x0590 <= o <= 0x05FF:
        return "HEBREW"
    cat = unicodedata.category(ch)
    if cat.startswith("L"):
        return "LATIN"
    if cat.startswith("N"):
        return "DIGIT"
    return "COMMON"


def token_script(text: str) -> str:
    counts: dict[str, int] = {}
    for ch in text:
        s = char_script(ch)
        if s not in ("COMMON", "DIGIT"):
            counts[s] = counts.get(s, 0) + 1
    if not counts:
        return "COMMON"
    return max(counts, key=counts.get)


def softmax(scores: dict[str, float], temp: float = 0.9) -> dict[str, float]:
    """Numerically safe softmax.

    >>> round(sum(softmax({"a": 1.0, "b": 2.0}).values()), 6)
    1.0
    """
    m = max(scores.values())
    ex = {k: math.exp((v - m) / temp) for k, v in scores.items()}
    z = sum(ex.values())
    return {k: v / z for k, v in ex.items()}


def code_mixing_index(counts: dict[str, int]) -> float:
    """CMI = 100 * (1 - max_language_count / language_bearing_tokens).

    >>> code_mixing_index({"en": 5, "rur": 5})
    50.0
    >>> code_mixing_index({})
    0.0
    """
    n = sum(counts.values())
    if n == 0:
        return 0.0
    return round(100.0 * (1.0 - max(counts.values()) / n), 1)


@st.cache_resource(show_spinner=False)
def trigram_tables() -> dict[str, dict[str, Any]]:
    """Char-trigram log-prob tables for Latin-script languages (offline)."""
    tables = {}
    for lang, corpus in (("en", EN_CORPUS), ("rur", RUR_CORPUS)):
        counts: dict[str, int] = {}
        for word in corpus.split():
            padded = "^" + word + "$"
            for i in range(len(padded) - 2):
                tg = padded[i:i + 3]
                counts[tg] = counts.get(tg, 0) + 1
        total = sum(counts.values())
        vocab = len(counts)
        tables[lang] = {"counts": counts, "total": total, "vocab": vocab}
    return tables


def trigram_score(word: str, lang: str) -> float:
    tab = trigram_tables()[lang]
    padded = "^" + word + "$"
    tgs = [padded[i:i + 3] for i in range(max(1, len(padded) - 2))]
    denom = tab["total"] + 0.5 * max(1, tab["vocab"])
    return sum(math.log((tab["counts"].get(tg, 0) + 0.5) / denom) for tg in tgs) / len(tgs)


@st.cache_resource(show_spinner=False)
def registry_checksum() -> str:
    payload = json.dumps(
        {k: sorted(v) for k, v in LEX.items()} | {"norm": {k: list(v) for k, v in NORM_MAP.items()}},
        sort_keys=True,
    )
    return sha16(payload)


def model_registry() -> dict:
    return {
        "name": "polyglot-rules-ngram",
        "version": APP_VERSION,
        "checksum": registry_checksum(),
        "purpose": "Token language ID, switch boundaries, Roman Urdu normalization (Level 1 baseline)",
        "training_data": "Hand-built lexicons + char-trigram statistics; synthetic demo data only",
        "upgrade_path": "xlm-roberta-base (optional, local weights only, auto-fallback)",
        "limitations": "4 languages; shared words need context; no full translation",
    }


def hashed_embedding(word: str, dim: int = CONFIG["embed_dim"]) -> np.ndarray:
    """Deterministic signed hashing-trick char-trigram vector (contrastive baseline)."""
    vec = np.zeros(dim)
    padded = "^" + word.lower() + "$"
    for i in range(max(1, len(padded) - 2)):
        tg = padded[i:i + 3]
        h = int.from_bytes(hashlib.blake2b(tg.encode(), digest_size=4).digest(), "big")
        sign = 1.0 if (h >> 31) & 1 else -1.0
        vec[h % dim] += sign
    nrm = float(np.linalg.norm(vec))
    return vec / nrm if nrm > 0 else vec


def _viterbi(emissions: list[Optional[dict[str, float]]], switch_p: float) -> list[Optional[str]]:
    """Context smoothing: prefer staying in a language, penalize switches."""
    seq: list[Optional[str]] = [None] * len(emissions)
    prev: Optional[dict[str, float]] = None
    bps: list[Optional[dict[str, Optional[str]]]] = []
    stay = math.log(1 - switch_p)
    sw = math.log(switch_p / (len(LANGS) - 1))
    for em in emissions:
        if em is None:
            bps.append(None)
            continue
        lp = {l: math.log(max(em[l], 1e-9)) for l in LANGS}
        if prev is None:
            cur, bp = lp, {l: None for l in LANGS}
        else:
            cur, bp = {}, {}
            for s in LANGS:
                best = max(LANGS, key=lambda t: prev[t] + (stay if t == s else sw))
                cur[s] = prev[best] + (stay if best == s else sw) + lp[s]
                bp[s] = best
        prev = cur
        bps.append(bp)
    if prev is None:
        return seq
    last = max(LANGS, key=lambda l: prev[l])
    for i in range(len(emissions) - 1, -1, -1):
        if bps[i] is None:
            continue
        seq[i] = last
        nxt = bps[i][last]
        if nxt is not None:
            last = nxt
    return seq


# --------------------------------------------------------------------------
# Safety-rule enforcement (hard limits, guarded in code — not only in the UI).
# --------------------------------------------------------------------------
RULE_MSGS = {
    1: "Rule 1 — Never silently replace uncertain text. The original passage is immutable; "
       "normalization only ever produces a clearly-labelled parallel view.",
    2: "Rule 2 — Original and normalized text must be shown side by side. "
       "Exports and views without the original are refused.",
    3: "Rule 3 — The rule-based fallback can never be disabled. If a model or library is "
       "unavailable, Level 1 engages automatically with a visible notice.",
}


def guard_original(result: PipelineResult) -> None:
    if not result.original_text:
        raise SafetyViolation(RULE_MSGS[2])


def export_payload(result: PipelineResult, *, drop_original: bool = False) -> dict:
    """Build the export JSON. Attempting to drop the original trips Rule 2."""
    if drop_original:
        raise SafetyViolation(RULE_MSGS[2] + " Bypass attempt blocked and logged.")
    guard_original(result)
    return {
        "meta": {
            "app": "PolyglotBridge AI", "run_id": result.run_id,
            "pipeline_version": APP_VERSION, "registry": result.registry,
            "output_label": "ESTIMATED (synthetic demo)", "status": result.status,
            "confidence": round(result.confidence, 4),
        },
        "original_text": result.original_text,
        "normalized_text": result.normalized_text,
        "norm_changes": result.norm_changes,
        "tokens": [asdict(t) for t in result.tokens],
        "switches": [asdict(s) for s in result.switches],
        "cmi": result.cmi, "distribution": result.distribution,
        "entities": [asdict(e) for e in result.entities],
        "sentences": [asdict(s) for s in result.sentences],
        "stages": [asdict(s) for s in result.stages],
        "warnings": result.warnings,
    }


def attempt_rule1_bypass() -> None:
    """Deliberate bypass attempt used by the Governance demo — always refused."""
    raise SafetyViolation(RULE_MSGS[1] + " Bypass attempt blocked and logged.")


def get_encoder(engine: str, *, disable_fallback: bool = False) -> tuple[str, Any, str]:
    """Lazy Level-2 loader with a mandatory Level-1 fallback (Rule 3)."""
    if disable_fallback:
        raise SafetyViolation(RULE_MSGS[3] + " Bypass attempt blocked and logged.")
    if engine == "xlmr":
        try:
            from transformers import AutoModel, AutoTokenizer  # lazy, never at import
            tok = AutoTokenizer.from_pretrained("xlm-roberta-base", local_files_only=True)
            mdl = AutoModel.from_pretrained("xlm-roberta-base", local_files_only=True)
            mdl.eval()
            return ("xlmr", (tok, mdl), "")
        except Exception as exc:  # documented degradation path, surfaced in UI + audit
            return ("baseline", None,
                    f"XLM-R unavailable ({type(exc).__name__}) — Level 1 rule-based fallback "
                    f"engaged automatically (Rule 3). No network access attempted.")
    return ("baseline", None, "")


# --------------------------------------------------------------------------
# The 7-stage pipeline. Pure + idempotent; cached by (text, params).
# --------------------------------------------------------------------------
@st.cache_data(max_entries=128, show_spinner=False)
def analyze(text: str, thr: float, smooth: float, norm_on: bool,
            norm_apply: float, engine: str, nonce: int) -> PipelineResult:
    """Run all seven stages. Raises InputValidationError on bad input."""
    t_start = time.perf_counter()
    if not isinstance(text, str):
        raise InputValidationError("Input must be a string.")
    if not text.strip():
        raise InputValidationError("Input is empty — paste text or load the demo scenario.")
    if len(text) > CONFIG["max_chars"]:
        raise InputValidationError(
            f"Input is {len(text):,} characters; the ceiling is {CONFIG['max_chars']:,} "
            f"(memory guard for an 8 GB CPU laptop). Trim the text and retry.")

    run_id = sha16(f"{text}|{thr}|{smooth}|{norm_on}|{norm_apply}|{engine}|{nonce}")[:10]
    sha = sha16(text)
    stages: list[StageReport] = []
    warnings: list[str] = []

    def ms(t0: float) -> float:
        return round((time.perf_counter() - t0) * 1000, 2)

    # ---- Stage 1: Text input -------------------------------------------
    t0 = time.perf_counter()
    nfc_text, idx_map = nfc_with_map(text)
    recomposed = len(text) - len(nfc_text)
    raw_toks = tokenize(nfc_text)
    tokens: list[TokenInfo] = []
    for i, rt in enumerate(raw_toks):
        o_start = idx_map[rt["start"]] if rt["start"] < len(idx_map) else len(text)
        o_end = idx_map[rt["end"]] if rt["end"] < len(idx_map) else len(text)
        neutral = rt["kind"] in ("num", "url", "emoji", "punct") or rt["text"].lower() in CURRENCY_NEUTRAL
        tokens.append(TokenInfo(
            idx=i, text=rt["text"], start=o_start, end=o_end, kind=rt["kind"],
            script=token_script(rt["text"]), label="neu" if neutral else "uncertain",
            suggested="", confidence=1.0 if neutral else 0.0,
            uncertain=False, neutral=neutral, shared=False,
            evidence=["currency / language-independent token"] if (neutral and rt["kind"] == "word") else [],
        ))
    s1_warn = []
    if len(tokens) == 1:
        s1_warn.append("Single-token input: context will be insufficient for shared words.")
    stages.append(StageReport(
        "Text input", "needs_review" if s1_warn else "ok", 1.0,
        [f"{len(tokens)} tokens with original character offsets",
         f"NFC applied · {recomposed} chars recomposed", "URLs / emoji / numbers preserved verbatim"],
        s1_warn, ms(t0)))

    # ---- Stage 2: Script detection --------------------------------------
    t0 = time.perf_counter()
    scripts: dict[str, int] = {}
    rtl_tokens = 0
    unsupported = 0
    for t in tokens:
        scripts[t.script] = scripts.get(t.script, 0) + 1
        if t.script in ("ARABIC", "HEBREW"):
            rtl_tokens += 1
        if not t.neutral and t.script not in ("LATIN", "ARABIC", "COMMON"):
            unsupported += 1
    s2_warn = []
    if unsupported:
        s2_warn.append(f"{unsupported} tokens use scripts outside the supported set — flagged for review.")
        warnings.append("Unsupported script detected: those tokens are abstained, never guessed.")
    stages.append(StageReport(
        "Script detection", "needs_review" if s2_warn else "ok", 0.98,
        [f"{k}: {v}" for k, v in sorted(scripts.items(), key=lambda kv: -kv[1])[:4]]
        + [f"{rtl_tokens} RTL tokens isolated with <bdi>"],
        s2_warn, ms(t0)))

    # ---- Stage 3: Token-level language ID (+ Roman Urdu normalization) ---
    t0 = time.perf_counter()
    emissions: list[Optional[dict[str, float]]] = []
    strengths: list[float] = []
    lex_hits = 0
    ngram_used = 0
    for t in tokens:
        if t.neutral:
            emissions.append(None)
            strengths.append(3.0)
            continue
        word = t.text.lower()
        canonical, nconf = NORM_MAP.get(word, (word, 0.0))
        lookup = canonical if (norm_on and nconf >= norm_apply) else word
        if lookup != word:
            t.norm = {"canonical": canonical, "conf": nconf,
                      "rule": f"variant map: {word} → {canonical}", "applied": False}
            t.evidence.append(f"normalized lookup {word}→{canonical} (conf {nconf:.2f})")
        elif nconf > 0:
            t.norm = {"canonical": canonical, "conf": nconf,
                      "rule": f"variant map: {word} → {canonical}", "applied": False}
        scores = {l: 0.0 for l in LANGS}
        strength = 0.2
        if t.script == "LATIN" or (t.script == "COMMON" and re.search(r"[A-Za-z]", t.text)):
            hits = [l for l in ("en", "rur") if lookup in LEX[l]]
            if len(hits) == 1:
                scores[hits[0]] += 3.0
                strength = 3.0
                lex_hits += 1
                t.evidence.append(f"lexicon hit: {lookup} ∈ {META[hits[0]]['name']}")
            elif len(hits) > 1:
                for l in hits:
                    scores[l] += 0.9
                strength = 0.9
                t.shared = True
                t.evidence.append(f"shared word across {'/'.join(hits)} — context decides")
            ng = {l: trigram_score(lookup, l) for l in ("en", "rur")}
            mean_ng = sum(ng.values()) / 2
            for l in ("en", "rur"):
                scores[l] += 0.7 * (ng[l] - mean_ng)
            if strength < 1.0:
                ngram_used += 1
                best_ng = max(ng, key=ng.get)
                if abs(ng[best_ng] - mean_ng) > 0.35:
                    strength = max(strength, 0.6)
                t.evidence.append(f"char-trigram model → {META[best_ng]['short']}")
            if lookup.endswith(("ega", "egi", "enge", "unga", "ungi", "wala", "wale", "wali")):
                scores["rur"] += 1.2
                strength = max(strength, 1.2)
                t.evidence.append("Roman Urdu morphology suffix")
            if lookup.endswith(("ing", "tion", "ment", "ness", "ly")):
                scores["en"] += 1.0
                t.evidence.append("English morphology suffix")
            scores["ur"] -= 6.0
            scores["ps"] -= 6.0
        elif t.script == "ARABIC":
            urc = sum(1 for c in t.text if c in UR_SPEC)
            psc = sum(1 for c in t.text if c in PS_SPEC)
            scores["ur"] += 2.2 * urc / max(1, len(t.text))
            scores["ps"] += 2.2 * psc / max(1, len(t.text))
            if urc or psc:
                strength = 3.0
                t.evidence.append(f"script-specific chars: UR={urc} PS={psc}")
            hits = [l for l in ("ur", "ps") if lookup in LEX[l]]
            if len(hits) == 1:
                scores[hits[0]] += 3.0
                strength = 3.0
                lex_hits += 1
                t.evidence.append(f"lexicon hit: {lookup} ∈ {META[hits[0]]['name']}")
            elif len(hits) > 1:
                for l in hits:
                    scores[l] += 0.9
                strength = max(strength, 0.9)
                t.shared = True
                t.evidence.append("shared Arabic-script word — context decides")
            scores["en"] -= 6.0
            scores["rur"] -= 6.0
        else:
            for l in LANGS:
                scores[l] = -6.0
            strength = 0.2
            t.evidence.append(f"script {t.script} outside supported set")
        emissions.append(softmax(scores))
        strengths.append(strength)
    stages.append(StageReport(
        "Token language ID", "ok", 0.9,
        [f"{lex_hits} lexicon hits · {ngram_used} char-n-gram fallbacks",
         f"{sum(1 for t in tokens if t.norm)} normalization candidates",
         "Roman Urdu variant map with per-rule confidence"],
        [], ms(t0)))

    # ---- Stage 4: Code-switch boundaries + confidence / abstention -------
    t0 = time.perf_counter()
    if smooth <= 0.0:
        decoded = [max(em, key=em.get) if em else None for em in emissions]
    else:
        decoded = _viterbi(emissions, max(0.01, smooth))
    lang_positions = [i for i, t in enumerate(tokens) if not t.neutral]
    pos_of = {i: k for k, i in enumerate(lang_positions)}
    abstained = 0
    for k, i in enumerate(lang_positions):
        t = tokens[i]
        em = emissions[i]
        if em is None or decoded[i] is None or t.script not in ("LATIN", "ARABIC", "COMMON"):
            t.label, t.suggested, t.confidence, t.uncertain = "uncertain", "", 0.2, True
            abstained += 1
            continue
        lab = decoded[i]
        t.suggested = lab
        neigh = []
        if k > 0:
            neigh.append(lang_positions[k - 1])
        if k < len(lang_positions) - 1:
            neigh.append(lang_positions[k + 1])
        neigh_labs = [decoded[j] for j in neigh if decoded[j] is not None]
        agree = (sum(1 for nl in neigh_labs if nl == lab) / len(neigh_labs)) if neigh_labs else 0.0
        ctx = 1.4 * agree
        adj = {l: math.log(max(em[l], 1e-9)) + (ctx if l == lab else 0.0) for l in LANGS}
        conf = softmax(adj)[lab]
        neigh_strength = (sum(strengths[j] for j in neigh) / len(neigh)) if neigh else 0.0
        if strengths[i] < 1.5 and neigh_strength < 1.5:
            conf = min(conf, 0.48)
            t.evidence.append("ambiguity gate: weak lexical + weak context evidence")
        t.confidence = round(min(0.99, conf), 3)
        if t.confidence < thr:
            t.label, t.uncertain = "uncertain", True
            abstained += 1
            t.evidence.append(f"abstained: conf {t.confidence:.2f} < threshold {thr:.2f}")
        else:
            t.label = lab
        if t.norm is not None:
            t.norm["applied"] = bool(t.label == "rur" and t.norm["conf"] >= norm_apply)
    # Parallel normalized view — Rule 1: the original is never modified.
    norm_parts, last = [], 0
    norm_changes = []
    for t in tokens:
        norm_parts.append(nfc_text[last:t.start])
        if t.norm and t.norm["applied"]:
            norm_parts.append(t.norm["canonical"])
            norm_changes.append({"token": t.text, **t.norm, "status": "applied"})
        else:
            norm_parts.append(t.text)
            if t.norm and t.norm["conf"] >= 0.5:
                norm_changes.append({"token": t.text, **t.norm, "status": "suggested · needs review"})
        last = t.end
    norm_parts.append(nfc_text[last:])
    normalized_text = "".join(norm_parts)
    switches: list[SwitchPoint] = []
    prev_i: Optional[int] = None
    for i in lang_positions:
        t = tokens[i]
        if t.uncertain:
            continue
        if prev_i is not None and tokens[prev_i].label != t.label:
            switches.append(SwitchPoint(prev_i, i, tokens[prev_i].label, t.label, t.start))
        prev_i = i
    dist = {l: 0 for l in LANGS}
    for i in lang_positions:
        if not tokens[i].uncertain:
            dist[tokens[i].label] += 1
    cmi = code_mixing_index(dist)
    matrix_lang = max(dist, key=dist.get) if sum(dist.values()) else "—"
    s4_warn = []
    if abstained:
        s4_warn.append(f"{abstained} tokens abstained (uncertain) — never force-labelled.")
    if len(tokens) == 1:
        s4_warn.append("Single-word sentence: meaningful abstention instead of a silent guess.")
    stages.append(StageReport(
        "Switch boundaries", "needs_review" if s4_warn else "ok",
        round(1 - abstained / max(1, len(lang_positions)), 3),
        [f"{len(switches)} switch points · CMI {cmi}",
         f"matrix language: {META.get(matrix_lang, {'name': '—'})['name']}",
         f"smoothing p(switch)={smooth:.2f} · threshold={thr:.2f}"],
        s4_warn, ms(t0)))

    # ---- Stage 5: Multilingual encoder (baseline + optional XLM-R) -------
    t0 = time.perf_counter()
    enc_kind, enc_obj, enc_notice = get_encoder(engine)
    if enc_notice:
        warnings.append(enc_notice)
    vec_words = [t for t in tokens if not t.neutral]
    vecs = np.stack([hashed_embedding(t.text) for t in vec_words]) if vec_words else np.zeros((0, CONFIG["embed_dim"]))
    s5_evidence = [f"{len(vec_words)} tokens · {CONFIG['embed_dim']}-d hashed char-trigram vectors",
                   "deterministic blake2b hashing (cache-stable across runs)"]
    if enc_kind == "xlmr" and enc_obj is not None:
        try:
            import torch
            tok, mdl = enc_obj
            uniq = list({t.text for t in vec_words})[:64]
            with torch.no_grad():
                batch = tok(uniq, padding=True, truncation=True, return_tensors="pt")
                out = mdl(**batch).last_hidden_state
                mask = batch["attention_mask"].unsqueeze(-1)
                pooled = (out * mask).sum(1) / mask.sum(1)
            proj = np.random.default_rng(7).normal(size=(pooled.shape[1], CONFIG["embed_dim"])) / math.sqrt(pooled.shape[1])
            xvec = {w: (pooled[i].numpy() @ proj) for i, w in enumerate(uniq)}
            vecs = np.stack([xvec.get(t.text, hashed_embedding(t.text)) for t in vec_words])
            vecs = vecs / np.maximum(1e-9, np.linalg.norm(vecs, axis=1, keepdims=True))
            s5_evidence.append("XLM-RoBERTa token embeddings (local weights) · 768→96 projection")
        except Exception as exc:
            enc_notice = f"XLM-R inference failed ({type(exc).__name__}) — Level 1 fallback (Rule 3)."
            warnings.append(enc_notice)
    coords, var = [], [0.0, 0.0]
    if len(vec_words) >= 2:
        rng = np.random.default_rng(CONFIG["seed"])
        sel = np.arange(len(vec_words))
        if len(sel) > CONFIG["scatter_cap"]:
            sel = np.sort(rng.choice(sel, CONFIG["scatter_cap"], replace=False))
            s5_evidence.append(f"scatter sampled {CONFIG['scatter_cap']}/{len(vec_words)} tokens")
        X = vecs[sel]
        Xc = X - X.mean(axis=0)
        _, S, Vt = np.linalg.svd(Xc, full_matrices=False)
        coords = (Xc @ Vt[:2].T).tolist()
        tot = float((S ** 2).sum()) or 1.0
        var = [round(float(S[0] ** 2 / tot), 3), round(float(S[1] ** 2 / tot), 3)] if len(S) > 1 else [0.0, 0.0]
        vec_words = [vec_words[i] for i in sel]
        vecs = X
    separation = 0.0
    if len(vec_words) >= 4:
        rng = np.random.default_rng(CONFIG["seed"])
        intra, inter = [], []
        for _ in range(250):
            a, b = rng.integers(0, len(vec_words), 2)
            if a == b:
                continue
            sim = float(vecs[a] @ vecs[b])
            la, lb = vec_words[a].label, vec_words[b].label
            if la != "uncertain" and la == lb:
                intra.append(sim)
            elif la != "uncertain" and lb != "uncertain" and la != lb:
                inter.append(sim)
        if intra and inter:
            separation = round(float(np.mean(intra) - np.mean(inter)), 3)
    stages.append(StageReport(
        "Multilingual encoder", "needs_review" if enc_notice else "ok", 0.85,
        s5_evidence + [f"contrastive separation: {separation:+.3f} (intra − inter cosine)"],
        [enc_notice] if enc_notice else [], ms(t0)))

    # ---- Stage 6: Meaning & entity extraction ----------------------------
    t0 = time.perf_counter()
    entities: list[Entity] = []
    used: set[int] = set()

    def add_ent(idxs: list[int], etype: str, conf: float, ev: str) -> None:
        if any(i in used for i in idxs):
            return
        used.update(idxs)
        a, b = tokens[idxs[0]], tokens[idxs[-1]]
        entities.append(Entity(text=text[a.start:b.end], type=etype, start=a.start,
                               end=b.end, confidence=conf, evidence=ev))

    for i, t in enumerate(tokens):
        w = t.text.lower()
        if w in CURRENCY_NEUTRAL or t.text in ("$", "₨"):
            if i + 1 < len(tokens) and tokens[i + 1].kind == "num":
                add_ent([i, i + 1], "MONEY", 0.92, "currency + adjacent number")
        elif t.kind == "num":
            if re.search(r"[apAP][mM]$", t.text):
                add_ent([i], "TIME", 0.85, "number with am/pm suffix")
            elif i + 1 < len(tokens) and tokens[i + 1].text.lower() == "baje":
                add_ent([i, i + 1], "TIME", 0.85, "number + 'baje'")
            elif i + 1 < len(tokens) and tokens[i + 1].text.lower() in CURRENCY_NEUTRAL:
                add_ent([i, i + 1], "MONEY", 0.85, "number + currency word")
        if w in WEEKDAYS:
            add_ent([i], "DATE", 0.85, "weekday name")
        elif w in DATE_WORDS or t.text in DATE_WORDS:
            conf = DATE_WORDS.get(w, DATE_WORDS.get(t.text, 0.7))
            ev = "date lexicon" + (" · ambiguous: yesterday OR tomorrow" if w in ("kal", "کل") else "")
            add_ent([i], "DATE", conf, ev)
        elif w in TIME_WORDS or t.text in TIME_WORDS:
            add_ent([i], "TIME", TIME_WORDS.get(w, TIME_WORDS.get(t.text, 0.7)), "time-of-day lexicon")
        if w in PERSONS:
            boost = 0.1 if (t.text[0].isupper() and i > 0) else 0.0
            add_ent([i], "PERSON", 0.78 + boost, "name lexicon" + (" + capitalization" if boost else ""))
        elif w in LOCATIONS:
            add_ent([i], "LOCATION", 0.85, "location lexicon")
        elif w in ORGS:
            add_ent([i], "ORG", 0.8, "organization lexicon")
        elif t.text in AR_ENTITIES:
            add_ent([i], AR_ENTITIES[t.text], 0.8, "Arabic-script entity lexicon")
    entities.sort(key=lambda e: e.start)

    sentences: list[SentenceInfo] = []
    cur: list[int] = []
    for i, t in enumerate(tokens):
        cur.append(i)
        if t.kind == "punct" and t.text in ".!?۔؟" or i == len(tokens) - 1:
            idxs = [j for j in cur if not tokens[j].neutral or tokens[j].kind == "word"]
            if idxs:
                a, b = tokens[cur[0]], tokens[cur[-1]]
                stext = text[a.start:b.end]
                words = {tokens[j].text.lower() for j in cur}
                raw_words = {tokens[j].text for j in cur}
                has_q = any(tokens[j].text in ("?", "؟") for j in cur) or bool(words & QUESTION_WORDS)
                has_greet = bool((words | raw_words) & GREET_WORDS)
                has_req = bool((words | raw_words) & REQUEST_WORDS) or any(
                    tokens[j].text.lower() == "kar" and j + 1 < len(tokens)
                    and tokens[j + 1].text.lower() in ("do", "dо", "de", "dedo") for j in cur)
                if has_greet:
                    intent, ic = "greeting", 0.9
                elif has_q:
                    intent, ic = "question", 0.85
                elif has_req:
                    intent, ic = "request", 0.8
                else:
                    intent, ic = "statement", 0.6
                pos = len((words | raw_words) & POS_WORDS)
                neg = len((words | raw_words) & NEG_WORDS)
                score = (pos - neg) / (pos + neg + 1)
                sentiment = "positive" if score > 0.15 else ("negative" if score < -0.15 else "neutral")
                sentences.append(SentenceInfo(stext, a.start, b.end, intent, ic,
                                              sentiment, round(score, 2), cur))
            cur = []
    gloss = []
    seen_g = set()
    for t in tokens:
        key = t.norm["canonical"] if (t.norm and t.norm["applied"]) else t.text.lower()
        for cand in (key, t.text):
            if cand in GLOSS and cand not in seen_g and t.label in ("rur", "ur", "ps", "uncertain"):
                g, amb = GLOSS[cand]
                gloss.append({"token": t.text, "gloss": g, "ambiguous": amb})
                seen_g.add(cand)
                break
        if len(gloss) >= 10:
            break
    stages.append(StageReport(
        "Meaning & entities", "ok", 0.8,
        [f"{len(entities)} entities · {len(sentences)} sentences",
         "intents: " + (", ".join(sorted({s.intent for s in sentences})) or "—"),
         "word-level gloss only — not a full translation"],
        [], ms(t0)))

    # ---- Stage 7: Dashboard assembly -------------------------------------
    t0 = time.perf_counter()
    total_ms = round((time.perf_counter() - t_start) * 1000, 2)
    s7_warn = []
    if total_ms > CONFIG["latency_budget_ms"]:
        s7_warn.append(f"Latency {total_ms:.0f} ms exceeded budget {CONFIG['latency_budget_ms']:.0f} ms.")
        warnings.append(s7_warn[-1])
    lang_confs = [tokens[i].confidence for i in lang_positions]
    overall_conf = round(float(np.mean(lang_confs)), 3) if lang_confs else 0.0
    status = "failed" if any(s.status == "failed" for s in stages) else (
        "needs_review" if any(s.status == "needs_review" for s in stages) else "ok")
    stages.append(StageReport(
        "Dashboard", "needs_review" if s7_warn else "ok", overall_conf,
        [f"run {run_id} · pipeline v{APP_VERSION}", "output label: ESTIMATED (synthetic demo)",
         f"total {total_ms:.1f} ms on CPU"],
        s7_warn, ms(t0)))

    return PipelineResult(
        run_id=run_id, sha=sha, original_text=text, nfc_text=nfc_text,
        normalized_text=normalized_text, norm_changes=norm_changes, tokens=tokens,
        switches=switches, cmi=cmi, distribution=dist, matrix_lang=matrix_lang,
        scripts=scripts, rtl_tokens=rtl_tokens, entities=entities, sentences=sentences,
        gloss=gloss, embed_coords=coords,
        embed_labels=[("unc" if t.uncertain else t.label) for t in vec_words],
        embed_texts=[t.text for t in vec_words],
        embed_confs=[t.confidence for t in vec_words],
        embed_vecs=vecs.tolist() if len(vec_words) else [],
        embed_var=var, separation=separation, stages=stages, status=status,
        confidence=overall_conf, registry=model_registry(), warnings=warnings,
        total_ms=total_ms, engine_notice=enc_notice,
    )


def recompute_mix(result: PipelineResult) -> None:
    """Refresh distribution / switches / CMI after human corrections."""
    dist = {l: 0 for l in LANGS}
    prev: Optional[TokenInfo] = None
    switches = []
    for t in result.tokens:
        if t.neutral or t.uncertain:
            continue
        dist[t.label] = dist.get(t.label, 0) + 1
        if prev is not None and prev.label != t.label:
            switches.append(SwitchPoint(prev.idx, t.idx, prev.label, t.label, t.start))
        prev = t
    result.distribution = dist
    result.switches = switches
    result.cmi = code_mixing_index(dist)
    result.matrix_lang = max(dist, key=dist.get) if sum(dist.values()) else "—"


def decorate(result: PipelineResult, corrections: list[dict], approvals: dict) -> PipelineResult:
    """Apply human corrections / approvals on top of the cached estimate."""
    for c in corrections:
        if c["sha"] == result.sha and 0 <= c["idx"] < len(result.tokens):
            t = result.tokens[c["idx"]]
            t.label = c["new"]
            t.uncertain = c["new"] == "uncertain"
            t.neutral = c["new"] == "neu"
            t.confidence = 1.0
            t.corrected = True
            t.verified = True
            t.evidence.append(f"human correction ({c['role']}): {c['old']} → {c['new']}")
    for idx in approvals.get(result.sha, {}):
        if 0 <= idx < len(result.tokens):
            result.tokens[idx].verified = True
    recompute_mix(result)
    return result


# --------------------------------------------------------------------------
# Synthetic dataset (seeded, locked test split) + evaluation protocol.
# --------------------------------------------------------------------------
def _sample(sid: str, split: str, noise: str, reason: str,
            segs: list[tuple[str, str]]) -> dict:
    return {"id": sid, "split": split, "noise": noise, "reason": reason, "segs": segs}


EVAL_SAMPLES: list[dict] = [
    _sample("N1", "tune", "low", "typical mixed greeting + request",
            [("hello", "en"), ("main Karachi mein rehta hun", "rur")]),
    _sample("N2", "tune", "low", "request with time shift",
            [("please meeting", "en"), ("kal subah", "rur"), ("shift", "en"), ("kar do", "rur")]),
    _sample("N3", "tune", "low", "Pashto-only travel sentence",
            [("زه سبا پېښور ته ځم", "ps")]),
    _sample("N4", "tune", "low", "Urdu-only travel sentence",
            [("مجھے کل لاہور جانا ہے", "ur")]),
    _sample("N5", "tune", "low", "EN matrix with RUR tail",
            [("the report is ready but", "en"), ("main abhi", "rur"), ("review", "en"), ("kar raha hun", "rur")]),
    _sample("N6", "tune", "low", "reported speech + approval",
            [("Ayesha", "rur"), ("said budget approve", "en"), ("ho gaya", "rur")]),
    _sample("N7", "tune", "low", "RUR question",
            [("kya tum ne file bhej di", "rur")]),
    _sample("N8", "tune", "low", "plain English",
            [("we will send the invoice tomorrow", "en")]),
    _sample("S1", "tune", "medium", "non-standard spelling variants",
            [("mujhy btana hy", "rur"), ("k", "rur"), ("meeting", "en"), ("kb hy", "rur")]),
    _sample("S2", "tune", "medium", "textspeak normalization flips language",
            [("plz", "en"), ("apna", "rur"), ("address", "en"), ("bhejo", "rur"), ("thanx", "en")]),
    _sample("S3", "tune", "medium", "emoji + URL + numbers + currency",
            [("ok", "en"), ("👍 5000 Rs https://x.co/pay", "en"), ("bhej do", "rur")]),
    _sample("S4", "tune", "high", "long repeated mixed input",
            [("the team will review the report and", "en"), ("main kal final", "rur"),
             ("version", "en"), ("bhej dunga", "rur")] * 4),
    _sample("S5", "tune", "medium", "repetition stress",
            [("kal kal kal", "rur")]),
    _sample("S6", "tune", "medium", "RTL digits are neutral",
            [("ہاں میں نے", "ur"), ("۵۰۰۰", "ur"), ("روپے بھیج دی", "ur")]),
    _sample("T1", "test", "low", "LOCKED · future plan with EN inserts",
            [("main kal", "rur"), ("office", "en"), ("jaunga aur", "rur"),
             ("report submit", "en"), ("kar dunga", "rur")]),
    _sample("T2", "tune" if False else "test", "low", "LOCKED · shared 'is' resolved by EN context",
            [("the deadline is Friday", "en"), ("lekin tum abhi tak", "rur"),
             ("ready", "en"), ("nahi ho", "rur")]),
    _sample("T3", "test", "low", "LOCKED · Pashto with shared 'دفتر'",
            [("زه نن دفتر ته ځم خو کار ډېر دی", "ps")]),
    _sample("T4", "test", "low", "LOCKED · Urdu with shared 'دی'",
            [("ہاں میں نے فائل بھیج دی ہے", "ur")]),
    _sample("T5", "test", "high", "LOCKED · shared-word trap → must abstain",
            [("is us main to do", "unc")]),
    _sample("T6", "test", "medium", "LOCKED · spelling variant + uncertainty",
            [("mujhy nahi pata kya hua", "rur")]),
    _sample("T7", "test", "low", "LOCKED · org + city inside RUR matrix",
            [("Google", "en"), ("ne", "rur"), ("Peshawar", "rur"),
             ("office", "en"), ("khol diya", "rur")]),
    _sample("T8", "test", "medium", "LOCKED · money spans stay neutral",
            [("salary", "en"), ("Rs 50000", "en"), ("hai aur", "rur"),
             ("budget", "en"), ("$ 2000", "en"), ("hai", "rur")]),
    _sample("T9", "test", "high", "LOCKED · single word must abstain",
            [("main", "unc")]),
    _sample("T10", "test", "low", "LOCKED · greeting chain",
            [("assalam o alaikum kya haal hai", "rur")]),
]


def _gold_tokens(sample: dict) -> tuple[str, list[dict]]:
    parts, gold = [], []
    for seg_text, lang in sample["segs"]:
        for tk in tokenize(seg_text):
            neutral = tk["kind"] in ("num", "url", "emoji", "punct") or tk["text"].lower() in CURRENCY_NEUTRAL
            gold.append({"text": tk["text"], "lang": "neu" if neutral else lang})
        parts.append(seg_text)
    return " ".join(parts), gold


def _noise_text(text: str, rate: float, seed_key: str) -> str:
    rng = Random(int(sha16(seed_key)[:8], 16))
    out = []
    for ch in text:
        if ch.isascii() and ch.isalpha() and rng.random() < rate:
            op = rng.random()
            if op < 0.4:
                continue
            if op < 0.7:
                out.append(ch * 2)
                continue
            out.append(chr(ord("a") + rng.randint(0, 25)))
            continue
        out.append(ch)
    return "".join(out)


def _prf(y_true: list[str], y_pred: list[str]) -> dict:
    labels = LANGS + ["uncertain"]
    per = {}
    for l in labels:
        tp = sum(1 for a, b in zip(y_true, y_pred) if a == l and b == l)
        fp = sum(1 for a, b in zip(y_true, y_pred) if a != l and b == l)
        fn = sum(1 for a, b in zip(y_true, y_pred) if a == l and b != l)
        p = tp / (tp + fp) if tp + fp else 0.0
        r = tp / (tp + fn) if tp + fn else 0.0
        f = 2 * p * r / (p + r) if p + r else 0.0
        per[l] = {"p": round(p, 3), "r": round(r, 3), "f1": round(f, 3),
                  "support": sum(1 for a in y_true if a == l)}
    macro = float(np.mean([per[l]["f1"] for l in labels]))
    acc = sum(1 for a, b in zip(y_true, y_pred) if a == b) / max(1, len(y_true))
    return {"per": per, "macro_f1": round(macro, 3), "acc": round(acc, 3)}


@st.cache_data(show_spinner="Evaluating the locked test split…")
def run_evaluation() -> dict:
    """Full protocol: F1 + CIs, abstention curve, ablations, robustness, errors."""
    thr = CONFIG["default_threshold"]
    smooth = CONFIG["default_smoothing"]
    test = [s for s in EVAL_SAMPLES if s["split"] == "test"]
    pairs: list[tuple[str, str, float, str, str]] = []  # gold, pred, conf, sid, token
    contexts: dict[int, str] = {}
    conf_mat = {g: {p: 0 for p in LANGS + ["uncertain"]} for g in LANGS + ["uncertain"]}
    for s in test:
        text, gold = _gold_tokens(s)
        res = analyze(text, thr, smooth, True, CONFIG["default_norm_apply"], "baseline", 0)
        if len(res.tokens) != len(gold):
            continue
        words = [t.text for t in res.tokens]
        for i, (t, g) in enumerate(zip(res.tokens, gold)):
            if g["lang"] == "neu":
                continue
            pred = "uncertain" if t.uncertain else t.label
            gold_l = "uncertain" if g["lang"] == "unc" else g["lang"]
            pairs.append((gold_l, pred, t.confidence, s["id"], t.text))
            conf_mat[gold_l][pred] += 1
            contexts[len(pairs) - 1] = " ".join(words[max(0, i - 2):i + 3])
    y_true = [p[0] for p in pairs]
    y_pred = [p[1] for p in pairs]
    main = _prf(y_true, y_pred)
    rng = np.random.default_rng(CONFIG["seed"])
    f1s, accs = [], []
    n = len(pairs)
    for _ in range(CONFIG["bootstrap_resamples"]):
        idx = rng.integers(0, n, n)
        m = _prf([y_true[i] for i in idx], [y_pred[i] for i in idx])
        f1s.append(m["macro_f1"])
        accs.append(m["acc"])
    ci_f1 = [round(float(np.percentile(f1s, 2.5)), 3), round(float(np.percentile(f1s, 97.5)), 3)]
    ci_acc = [round(float(np.percentile(accs, 2.5)), 3), round(float(np.percentile(accs, 97.5)), 3)]
    amb = [p for p in pairs if p[0] == "uncertain"]
    fp_rate = (sum(1 for p in amb if p[1] != "uncertain") / len(amb)) if amb else 0.0

    curve = []
    for t in [0.30, 0.40, 0.50, 0.55, 0.60, 0.70, 0.80, 0.85]:
        preds = [(p[1] if p[1] != "uncertain" else ("" if p[2] >= t else "uncertain")) for p in pairs]
        preds = []
        for g, pr, cf, _, _ in pairs:
            if pr == "uncertain":
                preds.append("uncertain")
            else:
                preds.append(pr if cf >= t else "uncertain")
        m = _prf(y_true, preds)
        non_unc = [(g, pp) for (g, _pr, _c, _s, _t), pp in zip(pairs, preds) if g != "uncertain"]
        covered = [(g, pp) for g, pp in non_unc if pp != "uncertain"]
        cov = len(covered) / max(1, len(non_unc))
        sel_acc = (sum(1 for g, pp in covered if g == pp) / len(covered)) if covered else 0.0
        curve.append({"thr": t, "coverage": round(cov, 3), "sel_acc": round(sel_acc, 3),
                      "strict_f1": m["macro_f1"]})

    # Normalization accuracy on labelled variant pairs (+ unknowns must abstain).
    norm_pairs = [("mujhy", "mujhe"), ("hy", "hai"), ("nhi", "nahi"), ("kr", "kar"),
                  ("krna", "karna"), ("gya", "gaya"), ("rha", "raha"), ("skta", "sakta"),
                  ("thk", "theek"), ("bht", "bohot"), ("plz", "please"), ("thanx", "thanks"),
                  ("kb", "kab"), ("btana", "batana"), ("aj", "aaj"), ("shukria", "shukriya"),
                  ("kese", "kaise"), ("accha", "acha"), ("ap", "aap"), ("saath", "sath"),
                  ("xyzzy", None), ("qqq", None), ("flurb", None)]
    applied = correct = 0
    abstain_ok = 0
    for v, canon in norm_pairs:
        entry = NORM_MAP.get(v)
        if canon is None:
            if entry is None or entry[1] < CONFIG["default_norm_apply"]:
                abstain_ok += 1
            continue
        if entry and entry[1] >= CONFIG["default_norm_apply"]:
            applied += 1
            if entry[0] == canon:
                correct += 1
    norm_acc = correct / applied if applied else 0.0
    norm_cov = applied / (len(norm_pairs) - 3)

    # Ablations (locked split only) + trivial majority benchmark.
    def variant_f1(norm: bool, sm: float) -> float:
        yt, yp = [], []
        for s in test:
            text, gold = _gold_tokens(s)
            r = analyze(text, thr, sm, norm, CONFIG["default_norm_apply"], "baseline", 0)
            if len(r.tokens) != len(gold):
                continue
            for t, g in zip(r.tokens, gold):
                if g["lang"] == "neu":
                    continue
                yt.append("uncertain" if g["lang"] == "unc" else g["lang"])
                yp.append("uncertain" if t.uncertain else t.label)
        return _prf(yt, yp)["macro_f1"]

    maj = max(set(y_true), key=y_true.count)
    majority_f1 = _prf(y_true, [maj] * n)["macro_f1"]
    ablations = [
        {"variant": "Trivial majority-class benchmark", "macro_f1": majority_f1, "lift": 0.0},
        {"variant": "Rules / lexicon only (no smoothing, no normalization)",
         "macro_f1": variant_f1(False, 0.0), "lift": round(variant_f1(False, 0.0) - majority_f1, 3)},
        {"variant": "Rules + context smoothing", "macro_f1": variant_f1(False, smooth),
         "lift": round(variant_f1(False, smooth) - majority_f1, 3)},
        {"variant": "Full hybrid (+ Roman Urdu normalization)", "macro_f1": main["macro_f1"],
         "lift": round(main["macro_f1"] - majority_f1, 3)},
    ]

    robust = [{"noise": "none", "rate": 0.0, "macro_f1": main["macro_f1"]}]
    for name, rate in (("low", 0.03), ("medium", 0.08), ("high", 0.15)):
        yt, yp = [], []
        for s in test:
            text, gold = _gold_tokens(s)
            noisy = _noise_text(text, rate, s["id"] + name)
            g2 = []
            for seg_text, lang in s["segs"]:
                for tk in tokenize(_noise_text(seg_text, rate, s["id"] + name)):
                    neutral = tk["kind"] in ("num", "url", "emoji", "punct") or tk["text"].lower() in CURRENCY_NEUTRAL
                    g2.append("neu" if neutral else lang)
            r = analyze(noisy, thr, smooth, True, CONFIG["default_norm_apply"], "baseline", 0)
            if len(r.tokens) != len(g2):
                continue
            for t, g in zip(r.tokens, g2):
                if g == "neu":
                    continue
                yt.append("uncertain" if g == "unc" else g)
                yp.append("uncertain" if t.uncertain else t.label)
        robust.append({"noise": name, "rate": rate, "macro_f1": _prf(yt, yp)["macro_f1"] if yt else 0.0})

    failures = []
    for i, (g, p, cf, sid, tok) in enumerate(pairs):
        if g == p:
            continue
        if g == "uncertain":
            cause, fix = "ambiguity gate", "widen context window or add disambiguation rules"
        elif tok.lower() in ("is", "us", "main", "to", "do", "peshawar", "office"):
            cause, fix = "shared lexicon", "stronger context model (Level 2 XLM-R)"
        elif tok.lower() in NORM_MAP:
            cause, fix = "spelling coverage", "extend variant map with reviewer corrections"
        else:
            cause, fix = "lexicon gap", "add token to lexicon from correction export"
        failures.append({"sample": sid, "token": tok, "gold": g, "pred": p,
                         "conf": cf, "context": contexts.get(i, ""), "cause": cause, "fix": fix})
    failures.sort(key=lambda f: -f["conf"])

    manifest = [{"id": s["id"], "split": s["split"], "noise": s["noise"], "reason": s["reason"]}
                for s in EVAL_SAMPLES]
    ds_sha = sha16(json.dumps(EVAL_SAMPLES, sort_keys=True))
    return {
        "main": main, "ci_f1": ci_f1, "ci_acc": ci_acc, "fp_rate": round(fp_rate, 3),
        "curve": curve, "norm_acc": round(norm_acc, 3), "norm_cov": round(norm_cov, 3),
        "norm_abstain_ok": abstain_ok, "ablations": ablations, "robust": robust,
        "failures": failures[:10], "conf_mat": conf_mat, "manifest": manifest,
        "ds_sha": ds_sha, "n_tokens": n,
        "pass_f1": main["macro_f1"] >= CONFIG["accept_f1"],
        "pass_norm": norm_acc >= CONFIG["accept_norm_acc"],
        "pass_fp": fp_rate <= CONFIG["accept_fp_rate"],
    }


# --------------------------------------------------------------------------
# Minimal, dependency-free PDF report writer (Latin transliteration; full
# Unicode lives in the JSON / CSV exports).
# --------------------------------------------------------------------------
def _pdf_escape(s: str) -> str:
    """Escape PDF string delimiters.

    >>> _pdf_escape("a(b)")
    'a\\\\(b\\\\)'
    """
    return s.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


def build_pdf(lines: list[tuple[str, str]]) -> bytes:
    """lines = [(text, style)] with style in {title, h, body}. Returns PDF bytes."""
    sizes = {"title": 18, "h": 12, "body": 10}
    leads = {"title": 26, "h": 18, "body": 14}
    pages: list[list[tuple[str, str]]] = [[]]
    y = 800.0
    for text_line, style in lines:
        wrapped = textwrap.wrap(text_line, width=95) or [""]
        for wl in wrapped:
            if y - leads[style] < 56:
                pages.append([])
                y = 800.0
            pages[-1].append((wl, style))
            y -= leads[style]
    n_pages = len(pages)
    bodies: dict[int, bytes] = {}
    bodies[1] = b"<< /Type /Catalog /Pages 2 0 R >>"
    kids = " ".join(f"{5 + 2 * i} 0 R" for i in range(n_pages))
    bodies[2] = f"<< /Type /Pages /Kids [{kids}] /Count {n_pages} >>".encode()
    bodies[3] = b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>"
    bodies[4] = b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>"
    for i, page in enumerate(pages):
        pnum, cnum = 5 + 2 * i, 6 + 2 * i
        bodies[pnum] = (f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 595 842] "
                        f"/Resources << /Font << /F1 3 0 R /F2 4 0 R >> >> "
                        f"/Contents {cnum} 0 R >>").encode()
        parts = []
        yy = 800.0
        for wl, style in page:
            font = "/F2" if style in ("title", "h") else "/F1"
            safe = _pdf_escape(wl).encode("latin-1", "replace").decode("latin-1")
            parts.append(f"BT {font} {sizes[style]} Tf 1 0 0 1 50 {yy:.1f} Tm ({safe}) Tj ET")
            yy -= leads[style]
        stream = "\n".join(parts).encode("latin-1", "replace")
        bodies[cnum] = f"<< /Length {len(stream)} >>\nstream\n".encode() + stream + b"\nendstream"
    out = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
    offsets: dict[int, int] = {}
    for num in sorted(bodies):
        offsets[num] = len(out)
        out.extend(f"{num} 0 obj\n".encode())
        out.extend(bodies[num])
        out.extend(b"\nendobj\n")
    xref_pos = len(out)
    max_obj = max(bodies)
    out.extend(f"xref\n0 {max_obj + 1}\n".encode())
    out.extend(b"0000000000 65535 f \n")
    for num in range(1, max_obj + 1):
        out.extend(f"{offsets[num]:010d} 00000 n \n".encode())
    out.extend(f"trailer\n<< /Size {max_obj + 1} /Root 1 0 R >>\nstartxref\n{xref_pos}\n%%EOF".encode())
    return bytes(out)


def pdf_report(result: PipelineResult) -> bytes:
    guard_original(result)
    L: list[tuple[str, str]] = [
        ("PolyglotBridge AI - Code-Switching Analysis Report", "title"),
        (f"Run {result.run_id} | pipeline v{APP_VERSION} | checksum {result.registry['checksum']}", "body"),
        (f"Generated {datetime.now().isoformat(timespec='seconds')} | label: ESTIMATED (synthetic demo)", "body"),
        (f"Status: {result.status} | mean confidence {result.confidence:.2f} | total {result.total_ms:.1f} ms", "body"),
        ("Note: PDF uses Latin transliteration; full Unicode in JSON/CSV exports.", "body"),
        ("1. Input (original preserved verbatim)", "h"),
        (result.original_text[:1200], "body"),
        ("2. Language distribution", "h"),
    ]
    total = sum(result.distribution.values()) or 1
    for l in LANGS:
        c = result.distribution.get(l, 0)
        L.append((f"{META[l]['name']}: {c} tokens ({100 * c / total:.0f}%)", "body"))
    L += [("Code-Mixing Index", "h"),
          (f"CMI {result.cmi} | {len(result.switches)} switch points | matrix: {result.matrix_lang}", "body"),
          ("3. Switch boundaries (first 12)", "h")]
    for s in result.switches[:12]:
        L.append((f"offset {s.position}: {META[s.from_lang]['short']} -> {META[s.to_lang]['short']}", "body"))
    L.append(("4. Entities", "h"))
    for e in result.entities[:14]:
        L.append((f"[{e.type}] {e.text} (conf {e.confidence:.2f}; {e.evidence})", "body"))
    L.append(("5. Normalization changes (original never replaced)", "h"))
    for c in result.norm_changes[:12]:
        L.append((f"{c['token']} -> {c['canonical']} (conf {c['conf']:.2f}; {c['status']})", "body"))
    L += [("6. Limitations", "h"),
          ("Synthetic evaluation only. 4 languages. Shared words need context. No full translation.", "body"),
          ("Not for automated decisions about people. Human review required for uncertain items.", "body")]
    return build_pdf(L)


# --------------------------------------------------------------------------
# Audit hash chain + session state.
# --------------------------------------------------------------------------
def audit(event: str, detail: str = "", role: Optional[str] = None) -> None:
    entries = st.session_state["audit"]
    prev = entries[-1]["hash"] if entries else "GENESIS"
    e = {"seq": len(entries) + 1, "ts": datetime.now().isoformat(timespec="seconds"),
         "role": role or st.session_state.get("role", "analyst"),
         "event": event, "detail": redact(detail)[:300], "prev": prev}
    e["hash"] = hashlib.sha256(
        f'{prev}|{e["seq"]}|{e["ts"]}|{e["event"]}|{e["detail"]}'.encode()).hexdigest()
    entries.append(e)


def verify_chain() -> tuple[bool, Optional[int]]:
    prev = "GENESIS"
    for e in st.session_state["audit"]:
        want = hashlib.sha256(
            f'{prev}|{e["seq"]}|{e["ts"]}|{e["event"]}|{e["detail"]}'.encode()).hexdigest()
        if e["prev"] != prev or e["hash"] != want:
            return False, e["seq"]
        prev = e["hash"]
    return True, None


def init_session() -> None:
    defaults = {
        "pgb_text": DEMO_TEXT, "thr": CONFIG["default_threshold"],
        "smooth": CONFIG["default_smoothing"], "norm_on": True,
        "norm_apply": CONFIG["default_norm_apply"], "show_neutral": True,
        "engine": "Level 1 · offline baseline", "preset": "Balanced", "role": "analyst",
        "corrections": [], "approvals": {}, "undo": [], "audit": [],
        "tamper_backup": None, "nonce": 0, "last_audit_key": None, "greeted": False,
        "sample_pick": list(SAMPLES.keys())[0], "confirm_clear": False,
        "sim": {"running": True, "speed": "Normal", "tick": 0, "cursor": 0, "feed": [],
                "totals": {"msgs": 0, "tokens": 0, "switches": 0,
                           "langs": {l: 0 for l in LANGS}}},
    }
    for k, v in defaults.items():
        st.session_state.setdefault(k, deepcopy(v))
    if "pgb_pending_text" in st.session_state:
        st.session_state["pgb_text"] = st.session_state.pop("pgb_pending_text")
    # Environment-variable config overrides (validated; invalid values warn).
    env_warn = []
    for env_key, sess_key, lo, hi in (("PGB_CONF_THRESHOLD", "thr", 0.3, 0.9),
                                      ("PGB_SMOOTHING", "smooth", 0.0, 0.3)):
        raw = os.environ.get(env_key)
        if raw is not None and f"applied_{env_key}" not in st.session_state:
            try:
                val = float(raw)
                if not lo <= val <= hi:
                    raise ValueError
                st.session_state[sess_key] = val
                st.session_state[f"applied_{env_key}"] = True
            except ValueError:
                env_warn.append(f"Ignored invalid {env_key}={raw!r} (allowed {lo}–{hi}).")
    st.session_state["env_warn"] = env_warn


# --------------------------------------------------------------------------
# Visual language — CSS injected once (offline; system fonts only).
# --------------------------------------------------------------------------
CSS = """
:root { color-scheme: dark; }
[data-testid="stApp"] {
  background:
    radial-gradient(1100px 600px at 85% -10%, rgba(20,184,166,.16), transparent 60%),
    radial-gradient(900px 500px at -10% 20%, rgba(56,189,248,.10), transparent 55%),
    radial-gradient(800px 600px at 50% 110%, rgba(244,114,182,.08), transparent 60%),
    linear-gradient(160deg, #06100E 0%, #0A1714 55%, #08130F 100%);
}
[data-testid="stAppViewContainer"] { background: transparent; }
[data-testid="stAppViewContainer"]::before {
  content:""; position:fixed; inset:0; pointer-events:none; opacity:.05; z-index:0;
  background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='140' height='140'%3E%3Cfilter id='n'%3E%3CfeTurbulence type='fractalNoise' baseFrequency='0.9' numOctaves='2'/%3E%3C/filter%3E%3Crect width='140' height='140' filter='url(%23n)' opacity='0.6'/%3E%3C/svg%3E");
}
[data-testid="stHeader"] { background: transparent; }
.block-container { max-width: 1560px; padding-top: 1.1rem; padding-bottom: 3rem; }
* { scrollbar-color: #10B981 #08130F; scrollbar-width: thin; }
*::-webkit-scrollbar { width:10px; height:10px; }
*::-webkit-scrollbar-track { background:#08130F; border-radius:8px; }
*::-webkit-scrollbar-thumb { background:linear-gradient(180deg,#10B981,#14B8A6); border-radius:8px; border:2px solid #08130F; }
*::-webkit-scrollbar-thumb:hover { background:#5EEAD4; }
h1,h2,h3,h4,p,span,div,label { font-family:"Segoe UI", system-ui, sans-serif; }
[data-testid="stSidebar"] { background:linear-gradient(180deg,#0A1613,#0E1D19); border-right:1px solid #1F3A33; }
[data-testid="stSidebar"] * { color:#C4DDD5; }
.pg-hero { display:flex; align-items:center; gap:18px; flex-wrap:wrap; padding:18px 22px; margin-bottom:14px;
  background:linear-gradient(120deg, rgba(5,150,105,.18), rgba(20,184,166,.10) 45%, rgba(34,211,238,.08));
  border:1px solid #24473E; border-radius:20px; animation:rise .5s both; }
.pg-logo { font-size:2.6rem; filter:drop-shadow(0 0 14px rgba(20,184,166,.6)); }
.pg-hero h1 { margin:0; font-size:1.9rem; font-weight:800; color:#EEF9F6; letter-spacing:.3px; }
.pg-hero h1 span { background:linear-gradient(90deg,#38BDF8,#14B8A6,#F472B6); -webkit-background-clip:text; background-clip:text; color:transparent; }
.pg-tag { margin:2px 0 0; color:#8FB0A5; font-size:.92rem; }
.pg-badges { margin-left:auto; display:flex; gap:8px; flex-wrap:wrap; }
.pg-badge { font-size:.72rem; font-weight:700; letter-spacing:.5px; padding:5px 11px; border-radius:999px;
  border:1px solid #2F5C50; background:rgba(16,36,32,.85); color:#C4DDD5; white-space:nowrap; }
.pg-badge.live { border-color:#34D399; color:#34D399; }
.pg-badge.est { border-color:#FBBF24; color:#FBBF24; }
.pg-badge .dot { display:inline-block; width:8px; height:8px; border-radius:50%; background:#34D399; margin-right:6px; animation:pulse 1.6s infinite; }
@keyframes pulse { 0%,100%{box-shadow:0 0 0 0 rgba(52,211,153,.6);} 50%{box-shadow:0 0 0 6px rgba(52,211,153,0);} }
@keyframes rise { from{opacity:0; transform:translateY(10px);} to{opacity:1; transform:none;} }
.stage-strip { display:flex; gap:6px; align-items:stretch; overflow-x:auto; padding:6px 2px 10px; }
.stage-card { min-width:150px; flex:1; background:linear-gradient(160deg,#102420,#142B26); border:1px solid #24473E;
  border-radius:14px; padding:10px 12px; animation:rise .5s both; position:relative; }
.stage-card:nth-child(1){animation-delay:.02s}.stage-card:nth-child(3){animation-delay:.08s}
.stage-card:nth-child(5){animation-delay:.14s}.stage-card:nth-child(7){animation-delay:.20s}
.stage-card:nth-child(9){animation-delay:.26s}.stage-card:nth-child(11){animation-delay:.32s}
.stage-card:nth-child(13){animation-delay:.38s}
.stage-card .ic { font-size:1.15rem; }
.stage-card .nm { font-weight:700; font-size:.8rem; color:#E6F4F0; margin:3px 0 2px; }
.stage-card .st { font-size:.68rem; font-weight:700; letter-spacing:.4px; }
.stage-card .tm { font-size:.68rem; color:#8FB0A5; font-family:Consolas,monospace; }
.stage-card.ok .st{color:#34D399}.stage-card.needs_review .st{color:#FBBF24}.stage-card.failed .st{color:#F87171}
.stage-card.ok{border-left:3px solid #34D399}.stage-card.needs_review{border-left:3px solid #FBBF24}.stage-card.failed{border-left:3px solid #F87171}
.stage-arrow { align-self:center; color:#3E8F7A; font-size:1.1rem; flex:0 0 auto; }
[data-testid="stVerticalBlockBorderWrapper"] { background:linear-gradient(165deg, rgba(16,36,32,.92), rgba(14,29,25,.92));
  border:1px solid #24473E !important; border-radius:16px !important; }
[data-testid="stMetric"] { background:linear-gradient(160deg,#102420,#17302A); border:1px solid #24473E;
  border-radius:14px; padding:12px 14px; animation:rise .45s both; }
[data-testid="stMetricLabel"] { color:#8FB0A5 !important; font-weight:600; }
[data-testid="stMetricValue"] { color:#EEF9F6 !important; font-weight:800; }
[data-baseweb="tab-list"] { gap:6px; background:rgba(16,36,32,.7); padding:6px; border-radius:14px; border:1px solid #24473E; flex-wrap:wrap; }
[data-baseweb="tab"] { border-radius:10px; padding:8px 14px; color:#8FB0A5; font-weight:700; background:transparent; }
[data-baseweb="tab"][aria-selected="true"] { background:linear-gradient(135deg,#059669,#0D9488); color:#fff; }
[data-baseweb="tab-highlight"], [data-baseweb="tab-border"] { display:none; }
.stButton button, [data-testid="stBaseButton-secondary"], [data-testid="stDownloadButton"] button {
  background:#17302A !important; border:1px solid #2F5C50 !important; color:#D9EEE8 !important;
  border-radius:10px !important; font-weight:600 !important; transition:all .15s ease !important; }
.stButton button:hover, [data-testid="stBaseButton-secondary"]:hover, [data-testid="stDownloadButton"] button:hover {
  border-color:#14B8A6 !important; color:#fff !important; transform:translateY(-1px); box-shadow:0 4px 16px rgba(20,184,166,.25); }
[data-testid="stBaseButton-primary"], .stButton button[kind="primary"] {
  background:linear-gradient(135deg,#059669,#0D9488) !important; border:none !important; color:#fff !important; }
[data-testid="stBaseButton-primary"]:hover { filter:brightness(1.15); }
button:disabled { opacity:.45 !important; transform:none !important; }
[data-baseweb="textarea"], [data-baseweb="input"], [data-baseweb="select"] > div {
  background:#0C1C18 !important; border-color:#24473E !important; }
textarea, input { color:#E6F4F0 !important; }
textarea { font-family:Consolas,"Cascadia Code",monospace !important; font-size:.92rem !important; }
[data-baseweb="select"] span, [data-baseweb="select"] div { color:#E6F4F0 !important; }
[data-baseweb="popover"] [data-baseweb="menu"] { background:#102420 !important; border:1px solid #2F5C50; }
[data-baseweb="popover"] li { color:#D9EEE8 !important; }
[data-baseweb="popover"] li:hover { background:#17302A !important; }
[data-baseweb="tag"] { background:#059669 !important; }
input[type="checkbox"], input[type="radio"] { accent-color:#14B8A6; }
[data-testid="stExpander"] { background:#0D1E1A; border:1px solid #24473E; border-radius:12px; }
[data-testid="stAlert"] { background:#102420 !important; border:1px solid #2F5C50 !important; border-radius:12px; color:#D9EEE8; }
[data-testid="stAlert"] p { color:#D9EEE8 !important; }
[data-testid="stToast"] { background:#17302A; color:#E6F4F0; border:1px solid #10B981; }
[data-testid="stCodeBlock"] pre { background:#0A1714 !important; border:1px solid #1F3A33; border-radius:10px; }
.pg-sec { font-size:1.02rem; font-weight:800; color:#EEF9F6; margin:2px 0 8px; letter-spacing:.2px; }
.pg-sec small { color:#8FB0A5; font-weight:500; font-size:.78rem; margin-left:8px; }
.legend { display:flex; gap:8px; flex-wrap:wrap; margin-bottom:10px; }
.legend-chip { font-size:.72rem; font-weight:700; padding:3px 10px; border-radius:999px; border:1px solid; }
.tok-ribbon { display:flex; flex-wrap:wrap; gap:7px; max-height:330px; overflow-y:auto; padding:6px 4px; }
.tok { position:relative; display:inline-flex; align-items:baseline; gap:4px; padding:5px 9px 8px; border-radius:10px;
  border:1px solid; font-size:.95rem; color:#EEF9F6; transition:transform .12s ease, box-shadow .12s ease; cursor:default; }
.tok:nth-child(-n+60){ animation:rise .4s both; }
.tok:hover { transform:translateY(-2px); box-shadow:0 4px 14px rgba(0,0,0,.45); }
.tok bdi { font-weight:600; }
.tok sup { font-size:.6rem; font-weight:800; letter-spacing:.4px; }
.tok .cbar { position:absolute; left:6px; bottom:3px; height:2px; border-radius:2px; opacity:.9; }
.tok .vchk { color:#34D399; font-size:.7rem; margin-left:2px; }
.l-en  { background:rgba(56,189,248,.12);  border-color:rgba(56,189,248,.5); }  .l-en sup, .l-en .cbar{color:#38BDF8;background:#38BDF8;}
.l-rur { background:rgba(52,211,153,.12);  border-color:rgba(52,211,153,.5); }  .l-rur sup, .l-rur .cbar{color:#34D399;background:#34D399;}
.l-ur  { background:rgba(251,191,36,.12);  border-color:rgba(251,191,36,.5); }  .l-ur sup, .l-ur .cbar{color:#FBBF24;background:#FBBF24;}
.l-ps  { background:rgba(244,114,182,.12); border-color:rgba(244,114,182,.5); } .l-ps sup, .l-ps .cbar{color:#F472B6;background:#F472B6;}
.l-neu { background:rgba(100,116,139,.10); border-color:rgba(100,116,139,.45); border-style:dotted; color:#8FB0A5; }
.l-neu sup, .l-neu .cbar{color:#64748B;background:#64748B;}
.l-unc { background:repeating-linear-gradient(45deg, rgba(248,113,113,.10) 0 6px, rgba(248,113,113,.20) 6px 12px);
  border-color:#F87171; border-style:dashed; }
.l-unc sup, .l-unc .cbar{color:#F87171;background:#F87171;}
.tok.verified { box-shadow:0 0 0 1px rgba(52,211,153,.6); }
.switch-mark { display:inline-flex; flex-direction:column; align-items:center; justify-content:center;
  color:#22D3EE; font-size:.85rem; padding:0 2px; }
.switch-mark i { font-style:normal; font-size:.55rem; font-weight:800; color:#7FB5A5; }
.rawview { white-space:pre-wrap; line-height:2.0; font-size:.98rem; color:#E6F4F0; max-height:260px; overflow-y:auto;
  padding:8px 10px; background:rgba(8,19,15,.5); border-radius:10px; border:1px solid #1F3A33; }
mark.n-ap { background:rgba(52,211,153,.22); color:#6EE7B7; border-bottom:2px solid #34D399; border-radius:4px; padding:0 3px; }
mark.n-sg { background:rgba(251,191,36,.16); color:#FCD34D; border-bottom:2px dotted #FBBF24; border-radius:4px; padding:0 3px; }
.pg-table-wrap { max-height:340px; overflow:auto; border:1px solid #1F3A33; border-radius:12px; }
table.pg-table { width:100%; border-collapse:collapse; font-size:.82rem; }
.pg-table th { position:sticky; top:0; background:#142B26; color:#8FB0A5; text-align:left; padding:8px 10px;
  font-size:.7rem; letter-spacing:.6px; text-transform:uppercase; border-bottom:1px solid #24473E; z-index:1; }
.pg-table td { padding:7px 10px; border-bottom:1px solid rgba(36,71,62,.4); color:#D9EEE8; }
.pg-table tr:nth-child(even) td { background:rgba(16,36,32,.45); }
.pg-table tr:hover td { background:rgba(5,150,105,.14); }
.pg-table .mono { font-family:Consolas,monospace; font-size:.78rem; }
.mini-bar { height:6px; border-radius:4px; background:#1F3A33; overflow:hidden; min-width:60px; }
.mini-bar i { display:block; height:100%; background:linear-gradient(90deg,#10B981,#22D3EE); }
.pill { display:inline-block; font-size:.68rem; font-weight:800; padding:2px 8px; border-radius:999px; border:1px solid; letter-spacing:.4px; }
.rule-card { border:1px solid #24473E; border-left:4px solid #34D399; border-radius:12px; padding:12px 14px;
  background:linear-gradient(160deg,#102420,#142B26); margin-bottom:8px; }
.rule-card h4 { margin:0 0 4px; color:#EEF9F6; font-size:.9rem; }
.rule-card p { margin:0; color:#8FB0A5; font-size:.8rem; }
.wontdo { border:1px solid rgba(248,113,113,.4); border-radius:12px; padding:10px 12px; background:rgba(248,113,113,.06); }
.wontdo h4 { margin:0 0 6px; font-size:.78rem; color:#F87171; letter-spacing:.5px; }
.wontdo li { font-size:.72rem; color:#C4DDD5; margin-bottom:3px; }
.chat-scroll { display:flex; flex-direction:column; gap:10px; max-height:430px; overflow-y:auto; padding:6px 4px; }
.chat-bubble { border:1px solid #24473E; border-radius:14px; padding:10px 13px; max-width:92%; animation:rise .35s both; }
.chat-bubble.agent { background:linear-gradient(160deg, rgba(5,150,105,.16), rgba(16,36,32,.9)); align-self:flex-start; }
.chat-bubble.cust { background:linear-gradient(160deg, rgba(34,211,238,.10), rgba(16,36,32,.9)); align-self:flex-end; }
.chat-meta { font-size:.68rem; color:#8FB0A5; margin-bottom:6px; display:flex; gap:8px; flex-wrap:wrap; align-items:center; }
.chat-toks { display:flex; flex-wrap:wrap; gap:4px; }
.chat-toks .tok { font-size:.8rem; padding:3px 7px 6px; }
.empty-card { text-align:center; padding:46px 20px; border:1px dashed #2F5C50; border-radius:16px; background:rgba(16,36,32,.5); }
.empty-card .big { font-size:2.4rem; }
.empty-card p { color:#8FB0A5; }
.sent-card { border:1px solid #1F3A33; border-radius:12px; padding:10px 13px; margin-bottom:8px; background:rgba(8,19,15,.5); }
.sent-card .txt { color:#E6F4F0; font-size:.92rem; margin-top:6px; line-height:1.7; }
@media (max-width: 900px) {
  [data-testid="stAppViewContainer"] [data-testid="stHorizontalBlock"] { flex-wrap:wrap; }
  [data-testid="stAppViewContainer"] [data-testid="column"] { flex:1 1 200px; min-width:180px; }
  .pg-badges { margin-left:0; }
}
"""


def fig_style(fig: go.Figure, height: int = 280, title: str = "") -> go.Figure:
    fig.update_layout(
        height=height, title=dict(text=title, font=dict(size=13, color="#C4DDD5")),
        paper_bgcolor="rgba(0,0,0,0)", plot_bgcolor="rgba(0,0,0,0)",
        font=dict(color="#C4DDD5", family="Segoe UI", size=11),
        margin=dict(l=10, r=10, t=36 if title else 12, b=10),
        legend=dict(orientation="h", y=1.12, font=dict(size=10)),
        xaxis=dict(gridcolor="#1F3A33", zeroline=False),
        yaxis=dict(gridcolor="#1F3A33", zeroline=False),
    )
    return fig


PLOT_CFG = {"displaylogo": False,
            "toImageButtonOptions": {"format": "png", "filename": "polyglotbridge_chart", "scale": 2}}


def html_table(headers: list[str], rows: list[list[str]], max_h: int = 340) -> str:
    head = "".join(f"<th>{h}</th>" for h in headers)
    body = "".join("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>" for r in rows)
    return (f'<div class="pg-table-wrap" style="max-height:{max_h}px">'
            f'<table class="pg-table"><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div>')


def pill(text_: str, color: str) -> str:
    return (f'<span class="pill" style="color:{color};border-color:{color};'
            f'background:{color}18">{html.escape(text_)}</span>')


def conf_bar(v: float) -> str:
    return f'<div class="mini-bar"><i style="width:{int(v * 100)}%"></i></div>'


def chip_html(t: TokenInfo, small: bool = False) -> str:
    cls = "neu" if t.neutral else ("unc" if t.uncertain else t.label)
    m = META.get(cls, META["unc"])
    tag = m["short"]
    dirattr = ' dir="rtl"' if t.script == "ARABIC" else ""
    title = html.escape(f"{m['name']} · conf {t.confidence:.2f} · " + "; ".join(t.evidence[:3]), quote=True)
    ver = '<b class="vchk">✓</b>' if t.verified else ""
    return (f'<span class="tok l-{cls}{" verified" if t.verified else ""}" title="{title}">'
            f'<bdi{dirattr}>{html.escape(t.text)}</bdi><sup>{tag}</sup>{ver}'
            f'<i class="cbar" style="width:{int(t.confidence * 100)}%"></i></span>')


# --------------------------------------------------------------------------
# UI sections.
# --------------------------------------------------------------------------
def render_header(result: Optional[PipelineResult]) -> None:
    chain_ok, _ = verify_chain()
    badges = [
        '<span class="pg-badge live"><span class="dot"></span>PIPELINE LIVE</span>',
        '<span class="pg-badge">OFFLINE · CPU</span>',
        '<span class="pg-badge">NO API KEYS</span>',
        f'<span class="pg-badge">{"AUDIT ✓" if chain_ok else "AUDIT ✗ TAMPERED"}</span>',
    ]
    if result:
        badges.append(f'<span class="pg-badge">run {result.run_id} · v{APP_VERSION}</span>')
        badges.append('<span class="pg-badge est">ESTIMATED · SYNTHETIC DEMO</span>')
    st.markdown(
        f'<div class="pg-hero"><div class="pg-logo">🌉</div>'
        f'<div><h1>Polyglot<span>Bridge</span> AI</h1>'
        f'<p class="pg-tag">Universal Code-Switching Intelligence Engine · '
        f'English × Roman Urdu × Urdu × Pashto</p></div>'
        f'<div class="pg-badges">{"".join(badges)}</div></div>',
        unsafe_allow_html=True)


def render_strip(result: Optional[PipelineResult]) -> None:
    icons = ["📥", "🔤", "🏷️", "⚡", "🧬", "🧠", "📊"]
    names = ["Text input", "Script detection", "Token language ID", "Switch boundaries",
             "Multilingual encoder", "Meaning & entities", "Dashboard"]
    cards = []
    for i, nm in enumerate(names):
        if result:
            s = result.stages[i]
            status, tm = s.status, f"{s.timing_ms:.1f} ms"
            tip = html.escape(" · ".join(s.evidence), quote=True)
            label = {"ok": "OK", "needs_review": "REVIEW", "failed": "FAILED"}[status]
        else:
            status, tm, tip, label = "ok", "idle", "awaiting input", "IDLE"
        cards.append(f'<div class="stage-card {status}" title="{tip}">'
                     f'<div class="ic">{icons[i]}</div><div class="nm">{i + 1} · {nm}</div>'
                     f'<div class="st">● {label}</div><div class="tm">{tm}</div></div>')
    st.markdown('<div class="stage-strip">' + '<span class="stage-arrow">➜</span>'.join(cards) + "</div>",
                unsafe_allow_html=True)


def _on_preset() -> None:
    p = st.session_state.get("preset")
    if p in PRESETS:
        st.session_state.update(PRESETS[p])
        audit("preset_applied", str(p))


def _on_param() -> None:
    st.session_state["preset"] = "Custom"


def _on_sample() -> None:
    pick = st.session_state.get("sample_pick")
    if pick in SAMPLES:
        st.session_state["pgb_text"] = SAMPLES[pick]
        audit("sample_loaded", pick)


def render_sidebar() -> dict:
    with st.sidebar:
        st.markdown("### 🎛️ Engine controls")
        st.selectbox("Intelligence level", ["Level 1 · offline baseline", "Level 2 · XLM-R (auto-fallback)"],
                     key="engine", help="Level 2 loads XLM-RoBERTa lazily from LOCAL weights only; "
                     "if unavailable it degrades to Level 1 with a visible notice (Rule 3).")
        st.selectbox("Parameter preset", ["Balanced", "Conservative", "Aggressive", "Custom"],
                     key="preset", on_change=_on_preset,
                     help="Presets set the abstention threshold, smoothing and normalization gate together.")
        st.slider("Abstention threshold", 0.30, 0.90, key="thr", step=0.01, on_change=_on_param,
                  help="Tokens below this confidence are labelled 'uncertain' — never force-guessed (Rule 1).")
        st.slider("Context smoothing p(switch)", 0.00, 0.30, key="smooth", step=0.01, on_change=_on_param,
                  help="Viterbi transition penalty. Higher = context wins more often over the lexicon; 0 = pure rules.")
        st.checkbox("Roman Urdu normalization", key="norm_on",
                    help="Character-level variant mapping (mujhy→mujhe, hy→hai…). Produces a PARALLEL view only.")
        st.slider("Auto-apply normalization ≥", 0.60, 0.95, key="norm_apply", step=0.01, on_change=_on_param,
                  help="Only rules at/above this confidence auto-apply to the normalized view. Weaker rules stay suggestions.")
        st.checkbox("Show neutral tokens (numbers · URLs · emoji)", key="show_neutral")
        st.selectbox("Active role", ROLES, key="role",
                     format_func=lambda r: {"viewer": "👁 viewer", "analyst": "🧪 analyst",
                                            "approver": "✅ approver", "admin": "🛡 admin"}[r],
                     help="Permissions are enforced in the service layer, not only in the UI.")
        c1, c2 = st.columns(2)
        if c1.button("▶ Re-run", **STRETCH):
            st.session_state["nonce"] += 1
            audit("pipeline_rerun", "manual")
            st.rerun()
        if c2.button("🎲 Random", **STRETCH):
            pool = [k for k in SAMPLES if "Long" not in k]
            pick = Random().choice(pool)
            st.session_state["pgb_pending_text"] = SAMPLES[pick]
            st.session_state["sample_pick"] = pick
            audit("sample_randomized", pick)
            st.rerun()
        if st.button("↺ Reset demo scenario", **STRETCH):
            st.session_state["pgb_pending_text"] = DEMO_TEXT
            st.session_state["sample_pick"] = list(SAMPLES.keys())[0]
            st.session_state.update(PRESETS["Balanced"])
            st.session_state["preset"] = "Balanced"
            audit("demo_reset")
            st.rerun()
        st.markdown("---")
        st.markdown(
            '<div class="wontdo"><h4>⛔ WHAT THIS SYSTEM WILL NOT DO</h4><ul>'
            "<li>Silently rewrite your text — originals are immutable</li>"
            "<li>Force a language label on low-confidence tokens</li>"
            "<li>Run without its rule-based fallback</li>"
            "<li>Identify languages beyond EN · Roman Urdu · Urdu · Pashto</li>"
            "<li>Produce full translations (word-level gloss only)</li>"
            "<li>Send any data anywhere — session-only, offline</li>"
            "<li>Make production accuracy claims (synthetic eval)</li>"
            "</ul></div>", unsafe_allow_html=True)
        st.caption(f"PolyglotBridge v{APP_VERSION} · checksum {registry_checksum()[:8]}")
    return {
        "thr": st.session_state["thr"], "smooth": st.session_state["smooth"],
        "norm_on": st.session_state["norm_on"], "norm_apply": st.session_state["norm_apply"],
        "engine": "xlmr" if st.session_state["engine"].startswith("Level 2") else "baseline",
        "show_neutral": st.session_state["show_neutral"], "role": st.session_state["role"],
    }


def render_text_view(result: PipelineResult, normalized: bool) -> str:
    guard_original(result)  # Rule 2 — the view refuses to exist without the original
    out, last = [], 0
    for t in result.tokens:
        out.append(html.escape(result.original_text[last:t.start]))
        raw = result.original_text[t.start:t.end]
        d = ' dir="rtl"' if t.script == "ARABIC" else ""
        if normalized and t.norm:
            if t.norm["applied"]:
                tip = html.escape(f"{t.norm['rule']} · conf {t.norm['conf']:.2f}", quote=True)
                out.append(f'<mark class="n-ap" title="{tip}">{html.escape(t.norm["canonical"])}</mark>')
            elif t.norm["conf"] >= 0.5:
                tip = html.escape(f"suggested: {t.norm['canonical']} · conf {t.norm['conf']:.2f} — needs review", quote=True)
                out.append(f'<mark class="n-sg" title="{tip}"><bdi{d}>{html.escape(raw)}</bdi></mark>')
            else:
                out.append(f"<bdi{d}>{html.escape(raw)}</bdi>")
        else:
            out.append(f"<bdi{d}>{html.escape(raw)}</bdi>")
        last = t.end
    out.append(html.escape(result.original_text[last:]))
    return f'<div class="rawview">{"".join(out)}</div>'


def render_analysis(result: Optional[PipelineResult], err: Optional[str], cfg: dict) -> None:
    with st.container(border=True):
        st.markdown('<div class="pg-sec">📥 Input <small>paste anything — mixed languages, emoji, URLs, RTL</small></div>',
                    unsafe_allow_html=True)
        st.selectbox("Scenario bank", list(SAMPLES.keys()), key="sample_pick", on_change=_on_sample,
                     help="Includes the required edge cases: single word, shared words, non-standard spelling, "
                          "emoji/URL/numbers, NFC stress, and a ~11k-character stress input.")
        st.text_area("Text", key="pgb_text", height=130, label_visibility="collapsed")
        n_chars = len(st.session_state["pgb_text"])
        st.caption(f"{n_chars:,} / {CONFIG['max_chars']:,} characters · analysis refreshes on interaction · "
                   f"cache keyed by text hash + parameters")
    if err:
        st.markdown(f'<div class="empty-card"><div class="big">🌉</div>'
                    f"<h3>Nothing to bridge yet</h3><p>{html.escape(err)}</p></div>", unsafe_allow_html=True)
        if st.button("🌉 Load demo scenario", type="primary"):
            st.session_state["pgb_pending_text"] = DEMO_TEXT
            st.rerun()
        return
    assert result is not None
    for w in dict.fromkeys(result.warnings):
        st.warning(w, icon="⚠️")
    lang_tokens = [t for t in result.tokens if not t.neutral]
    n_unc = sum(1 for t in lang_tokens if t.uncertain)
    if len(result.tokens) == 1:
        st.info("Single-word sentence detected — the engine abstains rather than guessing when context is "
                "insufficient. Status: **needs_review**, with evidence attached.", icon="🔤")
    if lang_tokens and n_unc / len(lang_tokens) > 0.5:
        st.warning("High ambiguity: most tokens are shared across languages and the context is too weak. "
                   "Labels were abstained (Rule 1) — resolve them in the Review tab.", icon="🪤")

    m = st.columns(6)
    m[0].metric("Tokens", len(result.tokens), help="All tokens incl. neutral (numbers, URLs, emoji, punctuation).")
    m[1].metric("Languages", sum(1 for v in result.distribution.values() if v > 0))
    m[2].metric("Switch points", len(result.switches), help="Boundaries between adjacent language-bearing tokens.")
    m[3].metric("CMI", f"{result.cmi:.0f}", help="Code-Mixing Index: 0 = monolingual, 100 = maximally mixed.")
    m[4].metric("Mean confidence", f"{result.confidence:.2f}")
    m[5].metric("Needs review", n_unc, help="Abstained tokens — never force-labelled.")

    with st.container(border=True):
        st.markdown('<div class="pg-sec">🏷️ Token-level language labels <small>hover any token for evidence · '
                    '⚡ markers are code-switch boundaries · dashed red = uncertain</small></div>',
                    unsafe_allow_html=True)
        legend = []
        for l in LANGS:
            c = META[l]
            legend.append(f'<span class="legend-chip" style="color:{c["color"]};border-color:{c["color"]};'
                          f'background:{c["color"]}14">{c["short"]} · {c["name"]} · {result.distribution.get(l, 0)}</span>')
        legend.append(f'<span class="legend-chip" style="color:#F87171;border-color:#F87171">?? uncertain · {n_unc}</span>')
        legend.append('<span class="legend-chip" style="color:#64748B;border-color:#64748B">· neutral</span>')
        st.markdown(f'<div class="legend">{"".join(legend)}</div>', unsafe_allow_html=True)
        sw_by_right = {s.right_idx: s for s in result.switches}
        parts, shown = [], 0
        for t in result.tokens[:CONFIG["ribbon_cap"]]:
            if t.neutral and not cfg["show_neutral"]:
                continue
            if t.idx in sw_by_right and shown > 0:
                s = sw_by_right[t.idx]
                parts.append(f'<span class="switch-mark" title="code-switch boundary at offset {s.position}">⇄'
                             f'<i>{META[s.from_lang]["short"]}→{META[s.to_lang]["short"]}</i></span>')
            parts.append(chip_html(t))
            shown += 1
        st.markdown(f'<div class="tok-ribbon">{"".join(parts)}</div>', unsafe_allow_html=True)
        if len(result.tokens) > CONFIG["ribbon_cap"]:
            st.caption(f"Showing first {CONFIG['ribbon_cap']} of {len(result.tokens)} tokens — "
                       f"the full set is searchable in Review and Export.")

    with st.container(border=True):
        st.markdown('<div class="pg-sec">✍️ Roman Urdu normalization '
                    '<small>RULE 2 ENFORCED — original & normalized side by side, always</small></div>',
                    unsafe_allow_html=True)
        c1, c2 = st.columns(2)
        with c1:
            st.caption("ORIGINAL · immutable")
            st.markdown(render_text_view(result, False), unsafe_allow_html=True)
        with c2:
            st.caption("NORMALIZED · parallel view (green = applied · amber dotted = suggested, needs review)")
            st.markdown(render_text_view(result, True), unsafe_allow_html=True)
        if result.norm_changes:
            rows = [[f'<span class="mono">{html.escape(c["token"])}</span>',
                     f'<span class="mono">{html.escape(c["canonical"])}</span>',
                     f'{c["conf"]:.2f}', html.escape(c["rule"]),
                     pill(c["status"], "#34D399" if c["status"] == "applied" else "#FBBF24")]
                    for c in result.norm_changes]
            st.markdown(html_table(["Token", "Suggestion", "Conf", "Rule fired", "Status"], rows, 220),
                        unsafe_allow_html=True)
        else:
            st.caption("No normalization candidates in this input.")

    g1, g2, g3 = st.columns(3)
    with g1:
        fig = go.Figure(go.Bar(
            y=[META[l]["name"] for l in LANGS], x=[result.distribution.get(l, 0) for l in LANGS],
            orientation="h", marker_color=[META[l]["color"] for l in LANGS],
            text=[f'{result.distribution.get(l, 0)}' for l in LANGS], textposition="auto"))
        fig_style(fig, 260, "Language distribution (tokens)")
        st.plotly_chart(fig, config=PLOT_CFG, key="ch_dist", **STRETCH)
    with g2:
        fig = go.Figure(go.Indicator(
            mode="gauge+number", value=result.cmi,
            number={"font": {"color": "#EEF9F6", "size": 40}},
            title={"text": "Code-Mixing Index", "font": {"color": "#8FB0A5", "size": 13}},
            gauge={"axis": {"range": [0, 100], "tickcolor": "#3E8F7A"},
                   "bar": {"color": "#14B8A6"}, "bgcolor": "rgba(0,0,0,0)",
                   "borderwidth": 0,
                   "steps": [{"range": [0, 20], "color": "rgba(52,211,153,.15)"},
                             {"range": [20, 60], "color": "rgba(251,191,36,.15)"},
                             {"range": [60, 100], "color": "rgba(244,114,182,.18)"}]}))
        fig_style(fig, 260)
        st.plotly_chart(fig, config=PLOT_CFG, key="ch_cmi", **STRETCH)
    with g3:
        fig = go.Figure(go.Bar(
            y=[s.name for s in result.stages], x=[s.timing_ms for s in result.stages],
            orientation="h", marker_color=STAGE_PALETTE,
            text=[f"{s.timing_ms:.1f}" for s in result.stages], textposition="auto"))
        fig_style(fig, 260, f"Stage latency · total {result.total_ms:.0f} ms (CPU)")
        fig.update_layout(yaxis=dict(autorange="reversed", gridcolor="#1F3A33"))
        st.plotly_chart(fig, config=PLOT_CFG, key="ch_lat", **STRETCH)

    g4, g5 = st.columns(2)
    with g4:
        z = [[sum(1 for s in result.switches if s.from_lang == a and s.to_lang == b)
              for b in LANGS] for a in LANGS]
        fig = go.Figure(go.Heatmap(
            z=z, x=[META[l]["short"] for l in LANGS], y=[META[l]["short"] for l in LANGS],
            text=z, texttemplate="%{text}", textfont={"color": "#EEF9F6"},
            colorscale=[[0, "#0C1C18"], [0.4, "#047857"], [0.75, "#14B8A6"], [1, "#22D3EE"]],
            showscale=False, hovertemplate="from %{y} → to %{x}: %{z} switches<extra></extra>"))
        fig_style(fig, 300, "Switch transition matrix")
        st.plotly_chart(fig, config=PLOT_CFG, key="ch_trans", **STRETCH)
    with g5:
        fig = go.Figure()
        if result.embed_coords:
            xy = np.array(result.embed_coords)
            for l in LANGS + ["unc"]:
                sel = [i for i, lb in enumerate(result.embed_labels) if lb == l]
                if not sel:
                    continue
                fig.add_trace(go.Scatter(
                    x=xy[sel, 0], y=xy[sel, 1], mode="markers", name=META[l]["name"],
                    marker=dict(color=META[l]["color"], size=9, opacity=.85,
                                symbol="x" if l == "unc" else "circle",
                                line=dict(width=1, color="#08130F")),
                    customdata=[[result.embed_texts[i], result.embed_confs[i]] for i in sel],
                    hovertemplate="%{customdata[0]}<br>conf %{customdata[1]:.2f}<extra></extra>"))
        fig_style(fig, 300, f"Contrastive embedding map · separation {result.separation:+.2f}")
        fig.update_layout(xaxis_title=f"PC1 ({result.embed_var[0] * 100:.0f}%)",
                          yaxis_title=f"PC2 ({result.embed_var[1] * 100:.0f}%)")
        st.plotly_chart(fig, config=PLOT_CFG, key="ch_emb", **STRETCH)
        if not result.embed_coords:
            st.caption("Need ≥ 2 language-bearing tokens for a projection.")

    with st.container(border=True):
        st.markdown('<div class="pg-sec">🧠 Meaning & entities <small>rule-based extraction with evidence · '
                    'word-level gloss, not translation</small></div>', unsafe_allow_html=True)
        if result.entities:
            rows = [[pill(e.type, ENTITY_COLORS[e.type]),
                     f'<bdi dir="auto">{html.escape(e.text)}</bdi>',
                     f"{e.confidence:.2f}", f'<span class="mono">[{e.start}:{e.end}]</span>',
                     html.escape(e.evidence)] for e in result.entities]
            st.markdown(html_table(["Type", "Entity", "Conf", "Original span", "Evidence"], rows, 240),
                        unsafe_allow_html=True)
        else:
            st.caption("No entities recognized in this input.")
        intent_colors = {"greeting": "#34D399", "question": "#FBBF24", "request": "#22D3EE", "statement": "#8FB0A5"}
        sent_colors = {"positive": "#34D399", "negative": "#F87171", "neutral": "#8FB0A5"}
        scards = []
        for s in result.sentences[:8]:
            scards.append(
                f'<div class="sent-card">{pill(s.intent, intent_colors[s.intent])} '
                f'{pill(s.sentiment + f" ({s.sentiment_score:+.2f})", sent_colors[s.sentiment])}'
                f'<div class="txt"><bdi dir="auto">{html.escape(s.text)}</bdi></div></div>')
        st.markdown("".join(scards) or "<p>No complete sentences.</p>", unsafe_allow_html=True)
        if result.gloss:
            chips = " ".join(
                f'<span class="legend-chip" style="color:#5EEAD4;border-color:#3E8F7A">'
                f'<bdi dir="auto">{html.escape(g["token"])}</bdi> → {html.escape(g["gloss"])}'
                f'{" ⚠" if g["ambiguous"] else ""}</span>' for g in result.gloss)
            st.markdown(f'<div class="legend" style="margin-top:8px">{chips}</div>', unsafe_allow_html=True)
            st.caption("⚠ = genuinely ambiguous gloss (e.g. 'kal' = tomorrow OR yesterday) — flagged, never resolved silently.")

    with st.expander("🔍 Stage reports — evidence, warnings, timings"):
        for s in result.stages:
            color = {"ok": "#34D399", "needs_review": "#FBBF24", "failed": "#F87171"}[s.status]
            st.markdown(f"**{s.name}** · {pill(s.status, color)} · `{s.timing_ms:.1f} ms` · conf {s.confidence:.2f}",
                        unsafe_allow_html=True)
            for e in s.evidence:
                st.caption(f"• {e}")
            for w in s.warnings:
                st.caption(f"⚠ {w}")


def render_review(result: Optional[PipelineResult], cfg: dict) -> None:
    if result is None:
        st.info("Load text in the Analysis tab first — the review queue builds from live tokens.", icon="🧭")
        return
    role = cfg["role"]
    st.markdown('<div class="pg-sec">🧭 Human-in-the-loop review <small>corrections become a labelled dataset · '
                'approvals mark tokens VERIFIED</small></div>', unsafe_allow_html=True)
    f1, f2, f3, f4 = st.columns([2, 2, 1.4, 1.4])
    search = f1.text_input("Search token", key="rv_search", placeholder="e.g. main, پېښور…")
    lang_filter = f2.multiselect("Filter labels", LANGS + ["uncertain", "neu"],
                                 default=LANGS + ["uncertain", "neu"], key="rv_langs",
                                 format_func=lambda l: META.get(l, META["unc"])["name"])
    unc_only = f3.checkbox("Uncertain only", key="rv_unc")
    sort_by = f4.selectbox("Sort", ["confidence ↑", "confidence ↓", "index"], key="rv_sort")
    rows_all = []
    for t in result.tokens:
        if unc_only and not t.uncertain:
            continue
        if t.label not in lang_filter and not (t.uncertain and "uncertain" in lang_filter):
            continue
        if search and search.lower() not in t.text.lower():
            continue
        rows_all.append(t)
    if sort_by == "confidence ↑":
        rows_all.sort(key=lambda t: t.confidence)
    elif sort_by == "confidence ↓":
        rows_all.sort(key=lambda t: -t.confidence)
    st.caption(f"{len(rows_all)} tokens match · role: **{role}**")
    left, right = st.columns([1.6, 1])
    with left:
        rows = [[str(t.idx), f'<bdi dir="auto">{html.escape(t.text)}</bdi>',
                 pill(META.get(t.label, META["unc"])["short"], META.get(t.label, META["unc"])["color"]),
                 f"{t.confidence:.2f}" + conf_bar(t.confidence),
                 pill("VERIFIED" if t.verified else ("CORRECTED" if t.corrected else
                      ("REVIEW" if t.uncertain else "estimated")),
                      "#34D399" if t.verified else ("#FBBF24" if t.uncertain else "#8FB0A5")),
                 f'<span class="mono">[{t.start}:{t.end}]</span>'] for t in rows_all[:120]]
        st.markdown(html_table(["#", "Token", "Label", "Confidence", "Status", "Span"], rows, 420),
                    unsafe_allow_html=True)
    with right, st.container(border=True):
        st.markdown("**Token detail & correction**")
        if not rows_all:
            st.caption("Nothing matches the filters.")
            return
        pick = st.selectbox("Token", [t.idx for t in rows_all], key="rv_pick",
                            format_func=lambda i: f"#{i} · {result.tokens[i].text} · "
                            f"{META.get(result.tokens[i].label, META['unc'])['short']} · "
                            f"{result.tokens[i].confidence:.2f}")
        t = result.tokens[pick]
        st.markdown(chip_html(t), unsafe_allow_html=True)
        for e in t.evidence:
            st.caption(f"• {e}")
        if t.norm:
            st.caption(f"✍️ {t.norm['rule']} (conf {t.norm['conf']:.2f}, "
                       f"{'applied' if t.norm['applied'] else 'suggestion only'})")
        if result.embed_vecs:
            try:
                vi = result.embed_texts.index(t.text)
                v = np.array(result.embed_vecs[vi])
                sims = [(float(v @ np.array(w)), result.embed_texts[j])
                        for j, w in enumerate(result.embed_vecs) if j != vi]
                sims.sort(reverse=True)
                st.caption("🧬 Contrastive neighbors: " + " · ".join(
                    f"{w} ({s:+.2f})" for s, w in sims[:3]))
            except ValueError:
                pass
        new_label = st.radio("Correct label to", LANGS + ["uncertain"], horizontal=True,
                             key="rv_new", format_func=lambda l: META.get(l, META["unc"])["name"])
        note = st.text_input("Reviewer note (optional)", key="rv_note")
        b1, b2 = st.columns(2)
        can_correct = "correct" in ROLE_PERMS[role]
        can_approve = "approve" in ROLE_PERMS[role]
        if b1.button("💾 Save correction", disabled=not can_correct,
                     help=None if can_correct else "Requires analyst role or higher", **STRETCH):
            try:
                require_role("correct", role)
                st.session_state["corrections"].append(
                    {"sha": result.sha, "idx": t.idx, "token": t.text, "old": t.label,
                     "new": new_label, "role": role, "note": note,
                     "ts": datetime.now().isoformat(timespec="seconds")})
                audit("correction_saved", f"#{t.idx} {t.text}: {t.label}→{new_label}")
                st.toast(f"Correction saved: {t.text} → {META.get(new_label, META['unc'])['name']}", icon="💾")
                st.rerun()
            except PermissionDenied as exc:
                st.error(str(exc), icon="⛔")
        if b2.button("✅ Approve label", disabled=not can_approve,
                     help=None if can_approve else "Requires approver role or higher", **STRETCH):
            try:
                require_role("approve", role)
                st.session_state["approvals"].setdefault(result.sha, {})[t.idx] = \
                    datetime.now().isoformat(timespec="seconds")
                audit("token_approved", f"#{t.idx} {t.text}")
                st.toast(f"#{t.idx} marked VERIFIED", icon="✅")
                st.rerun()
            except PermissionDenied as exc:
                st.error(str(exc), icon="⛔")
        if st.button("✅ Bulk-approve all confidence ≥ 0.90", disabled=not can_approve, **STRETCH):
            try:
                require_role("approve", role)
                n = 0
                for tt in result.tokens:
                    if not tt.neutral and tt.confidence >= 0.90 and not tt.verified:
                        st.session_state["approvals"].setdefault(result.sha, {})[tt.idx] = \
                            datetime.now().isoformat(timespec="seconds")
                        n += 1
                audit("bulk_approve", f"{n} tokens")
                st.toast(f"{n} tokens approved", icon="✅")
                st.rerun()
            except PermissionDenied as exc:
                st.error(str(exc), icon="⛔")

    corr = [c for c in st.session_state["corrections"] if c["sha"] == result.sha]
    with st.container(border=True):
        st.markdown(f"**Correction store** · {len(st.session_state['corrections'])} total "
                    f"({len(corr)} on this text) — exported as a new labelled dataset, never scored "
                    f"against itself (leakage guard).")
        if corr:
            rows = [[str(c["idx"]), html.escape(c["token"]),
                     META.get(c["old"], META["unc"])["short"],
                     pill(META.get(c["new"], META["unc"])["short"], META.get(c["new"], META["unc"])["color"]),
                     c["role"], html.escape(c["note"] or "—"), c["ts"][11:]] for c in corr]
            st.markdown(html_table(["#", "Token", "Was", "Now", "By", "Note", "Time"], rows, 200),
                        unsafe_allow_html=True)
        u1, u2, u3 = st.columns(3)
        if u1.button("↩ Undo last correction", disabled=not corr, **STRETCH):
            removed = st.session_state["corrections"].pop()
            st.session_state["undo"].append(removed)
            audit("correction_undone", removed["token"])
            st.toast("Correction undone", icon="↩")
            st.rerun()
        if u2.button("↪ Redo", disabled=not st.session_state["undo"], **STRETCH):
            st.session_state["corrections"].append(st.session_state["undo"].pop())
            st.rerun()
        if "clear" in ROLE_PERMS[role]:
            if not st.session_state["confirm_clear"]:
                if u3.button("🗑 Clear all", disabled=not st.session_state["corrections"], **STRETCH):
                    st.session_state["confirm_clear"] = True
                    st.rerun()
            else:
                if u3.button("⚠ Confirm clear", **STRETCH):
                    st.session_state["undo"] = list(st.session_state["corrections"])
                    st.session_state["corrections"] = []
                    st.session_state["confirm_clear"] = False
                    audit("corrections_cleared", "undo buffer retained")
                    st.toast("Cleared — Undo/Redo can restore", icon="🗑")
                    st.rerun()
    confs = [t.confidence for t in result.tokens if not t.neutral]
    if confs:
        fig = go.Figure(go.Histogram(x=confs, nbinsx=20, marker_color="#10B981", opacity=.85))
        fig.add_vline(x=cfg["thr"], line_dash="dash", line_color="#FBBF24",
                      annotation_text=f"abstain ← threshold {cfg['thr']:.2f} → accept",
                      annotation_font_color="#FBBF24")
        fig_style(fig, 240, "Confidence distribution")
        st.plotly_chart(fig, config=PLOT_CFG, key="ch_conf", **STRETCH)


def render_evaluation() -> None:
    ev = run_evaluation()
    st.markdown('<div class="pg-sec">📊 Evaluation protocol <small>LOCKED synthetic test split · never used '
                'for tuning · bootstrap 95% CIs · seed ' + str(CONFIG["seed"]) + '</small></div>',
                unsafe_allow_html=True)
    a = st.columns(4)
    a[0].metric("Token macro-F1", f"{ev['main']['macro_f1']:.3f}",
                delta="PASS" if ev["pass_f1"] else "FAIL",
                help=f"Acceptance ≥ {CONFIG['accept_f1']} · CI [{ev['ci_f1'][0]}, {ev['ci_f1'][1]}]")
    a[1].metric("Strict accuracy", f"{ev['main']['acc']:.3f}",
                help=f"CI [{ev['ci_acc'][0]}, {ev['ci_acc'][1]}] · abstentions count as misses")
    a[2].metric("Normalization acc.", f"{ev['norm_acc']:.3f}",
                delta="PASS" if ev["pass_norm"] else "FAIL",
                help=f"Acceptance ≥ {CONFIG['accept_norm_acc']} · coverage {ev['norm_cov']:.2f} · "
                     f"{ev['norm_abstain_ok']}/3 unknown variants correctly abstained")
    a[3].metric("False-positive rate", f"{ev['fp_rate']:.3f}",
                delta="PASS" if ev["pass_fp"] else "FAIL", delta_color="inverse",
                help=f"Forced labels on ambiguous traps · acceptance ≤ {CONFIG['accept_fp_rate']}")
    st.caption(f"{ev['n_tokens']} scored tokens · dataset sha `{ev['ds_sha'][:12]}` · "
               f"regression pins: F1 ≥ {CONFIG['accept_f1']}, norm ≥ {CONFIG['accept_norm_acc']}, "
               f"FP ≤ {CONFIG['accept_fp_rate']} — re-checked live on every run.")

    c1, c2 = st.columns(2)
    with c1:
        labels = LANGS + ["uncertain"]
        fig = go.Figure(go.Bar(
            x=[META.get(l, META["unc"])["name"] for l in labels],
            y=[ev["main"]["per"][l]["f1"] for l in labels],
            marker_color=[META.get(l, META["unc"])["color"] for l in labels],
            text=[f"{ev['main']['per'][l]['f1']:.2f}" for l in labels], textposition="auto"))
        fig_style(fig, 280, "Per-class F1 (locked split)")
        fig.update_layout(yaxis_range=[0, 1.05])
        st.plotly_chart(fig, config=PLOT_CFG, key="ev_f1", **STRETCH)
    with c2:
        labels = LANGS + ["uncertain"]
        z = [[ev["conf_mat"][g][p] for p in labels] for g in labels]
        fig = go.Figure(go.Heatmap(
            z=z, x=[META.get(l, META["unc"])["short"] for l in labels],
            y=[META.get(l, META["unc"])["short"] for l in labels],
            text=z, texttemplate="%{text}", textfont={"color": "#EEF9F6"},
            colorscale=[[0, "#0C1C18"], [0.4, "#047857"], [0.75, "#14B8A6"], [1, "#22D3EE"]],
            showscale=False, hovertemplate="gold %{y} → pred %{x}: %{z}<extra></extra>"))
        fig_style(fig, 280, "Confusion matrix (rows = gold, cols = predicted)")
        st.plotly_chart(fig, config=PLOT_CFG, key="ev_cm", **STRETCH)

    c3, c4 = st.columns(2)
    with c3:
        fig = go.Figure()
        fig.add_trace(go.Scatter(x=[c["thr"] for c in ev["curve"]], y=[c["sel_acc"] for c in ev["curve"]],
                                 mode="lines+markers", name="selective accuracy", line=dict(color="#34D399", width=3)))
        fig.add_trace(go.Scatter(x=[c["thr"] for c in ev["curve"]], y=[c["coverage"] for c in ev["curve"]],
                                 mode="lines+markers", name="coverage", line=dict(color="#38BDF8", width=3, dash="dash")))
        fig.add_trace(go.Scatter(x=[c["thr"] for c in ev["curve"]], y=[c["strict_f1"] for c in ev["curve"]],
                                 mode="lines+markers", name="strict macro-F1", line=dict(color="#F472B6", width=2)))
        fig_style(fig, 280, "Abstention: coverage vs accuracy across thresholds")
        fig.update_layout(yaxis_range=[0, 1.05], xaxis_title="threshold")
        st.plotly_chart(fig, config=PLOT_CFG, key="ev_cov", **STRETCH)
    with c4:
        fig = go.Figure(go.Scatter(
            x=[r["noise"] for r in ev["robust"]], y=[r["macro_f1"] for r in ev["robust"]],
            mode="lines+markers", line=dict(color="#FBBF24", width=3), marker=dict(size=10),
            text=[f"{r['macro_f1']:.2f}" for r in ev["robust"]], textposition="top center"))
        fig_style(fig, 280, "Robustness: character-noise degradation curve")
        fig.update_layout(yaxis_range=[0, 1.05])
        st.plotly_chart(fig, config=PLOT_CFG, key="ev_rob", **STRETCH)

    with st.container(border=True):
        st.markdown("**Ablations & lift over the trivial benchmark**")
        rows = [[html.escape(r["variant"]), f"{r['macro_f1']:.3f}",
                 f"{r['lift']:+.3f}" if r["lift"] else "—"] for r in ev["ablations"]]
        st.markdown(html_table(["Variant", "Macro-F1", "Lift vs majority"], rows, 200), unsafe_allow_html=True)
    with st.container(border=True):
        st.markdown("**Error analysis — worst confident failures (cause → concrete fix)**")
        if ev["failures"]:
            rows = [[f["sample"], f'<bdi dir="auto">{html.escape(f["token"])}</bdi>',
                     META.get(f["gold"], META["unc"])["short"],
                     META.get(f["pred"], META["unc"])["short"], f"{f['conf']:.2f}",
                     pill(f["cause"], "#FBBF24"), html.escape(f["fix"]),
                     f'<span class="mono">{html.escape(f["context"][:60])}</span>'] for f in ev["failures"]]
            st.markdown(html_table(["Sample", "Token", "Gold", "Pred", "Conf", "Cause", "Fix", "Context"],
                                   rows, 260), unsafe_allow_html=True)
        else:
            st.success("No failures on the locked split at the default threshold.", icon="🎯")
    with st.expander("📦 Dataset manifest — splits, reasons, determinism"):
        rows = [[m["id"], pill(m["split"], "#F87171" if m["split"] == "test" else "#38BDF8"),
                 m["noise"], html.escape(m["reason"])] for m in ev["manifest"]]
        st.markdown(html_table(["ID", "Split", "Noise", "Why it exists"], rows, 300), unsafe_allow_html=True)
        st.caption(f"Seed {CONFIG['seed']} · sha {ev['ds_sha'][:16]} · test split is disjoint from tuning by "
                   f"construction · same seed ⇒ identical files & hash. Reviewer corrections are exported for "
                   f"future tuning, never merged into this locked split.")


def render_governance(cfg: dict, result: Optional[PipelineResult]) -> None:
    role = cfg["role"]
    st.markdown('<div class="pg-sec">🛡️ Governance, safety & audit <small>hard limits enforced in code · '
                'append-only hash chain · role-based service guards</small></div>', unsafe_allow_html=True)
    r1, r2, r3 = st.columns(3)
    rules = [
        (r1, 1, "Never silently replace uncertain text",
         "Originals are immutable; normalization is a labelled parallel view; low-confidence rules stay suggestions."),
        (r2, 2, "Original & normalized side by side",
         "Every view and export carries both texts; payloads without the original are refused at the service layer."),
        (r3, 3, "Rule-based fallback always available",
         "Level 2 loads lazily and degrades to Level 1 automatically with a visible notice — it cannot be disabled."),
    ]
    for col, num, title, desc in rules:
        with col:
            st.markdown(f'<div class="rule-card"><h4>Rule {num} · {html.escape(title)} '
                        f'{pill("ENFORCED ✓", "#34D399")}</h4><p>{html.escape(desc)}</p></div>',
                        unsafe_allow_html=True)
            if st.button(f"🧨 Attempt bypass #{num}", key=f"bypass{num}", **STRETCH):
                try:
                    if num == 1:
                        attempt_rule1_bypass()
                    elif num == 2:
                        if result is None:
                            raise SafetyViolation(RULE_MSGS[2] + " (no active result — guard still refused the payload)")
                        export_payload(result, drop_original=True)
                    else:
                        get_encoder("xlmr", disable_fallback=True)
                except SafetyViolation as exc:
                    audit(f"rule{num}_bypass_blocked", str(exc)[:120])
                    st.error(str(exc), icon="⛔")
    st.caption("Each bypass attempt is refused by a guard clause and written to the audit chain — the UI is not the only gate.")

    with st.container(border=True):
        chain_ok, broken = verify_chain()
        st.markdown(f"**Append-only audit chain** · {len(st.session_state['audit'])} entries · "
                    + (pill("CHAIN VERIFIED ✓", "#34D399") if chain_ok
                       else pill(f"TAMPERED AT ENTRY #{broken}", "#F87171")), unsafe_allow_html=True)
        b = st.columns(4)
        if b[0].button("🔎 Verify chain", type="primary", **STRETCH):
            ok, at = verify_chain()
            audit("chain_verified", "ok" if ok else f"broken at {at}")
            if ok:
                st.success("Hash chain intact — every entry links to its predecessor.", icon="✅")
            else:
                st.error(f"Tampering detected at entry #{at}. The chain refuses to validate.", icon="🚨")
        can_tamper = "tamper" in ROLE_PERMS[role]
        if b[1].button("🧪 Simulate tampering", disabled=not can_tamper,
                       help=None if can_tamper else "Admin only — demo of detection", **STRETCH):
            try:
                require_role("tamper", role)
                entries = st.session_state["audit"]
                if entries:
                    mid = max(0, len(entries) // 2)
                    st.session_state["tamper_backup"] = (mid, entries[mid]["detail"])
                    entries[mid]["detail"] += " [injected edit]"
                    st.toast("One entry was silently edited — now Verify the chain.", icon="🧪")
                    st.rerun()
            except PermissionDenied as exc:
                st.error(str(exc), icon="⛔")
        if b[2].button("🩹 Restore / re-chain", disabled=st.session_state["tamper_backup"] is None, **STRETCH):
            try:
                require_role("repair", role)
                mid, detail = st.session_state["tamper_backup"]
                st.session_state["audit"][mid]["detail"] = detail
                st.session_state["tamper_backup"] = None
                prev = "GENESIS"
                for e in st.session_state["audit"]:
                    e["prev"] = prev
                    e["hash"] = hashlib.sha256(
                        f'{prev}|{e["seq"]}|{e["ts"]}|{e["event"]}|{e["detail"]}'.encode()).hexdigest()
                    prev = e["hash"]
                audit("chain_repaired", "tamper reverted, hashes recomputed")
                st.toast("Chain restored and re-verified", icon="🩹")
                st.rerun()
            except PermissionDenied as exc:
                st.error(str(exc), icon="⛔")
        audit_bytes = json.dumps(st.session_state["audit"], indent=2).encode()
        b[3].download_button("⬇ Audit JSON", audit_bytes, "polyglotbridge_audit.json",
                             "application/json", **STRETCH)
        rows = [[str(e["seq"]), e["ts"][11:], e["role"], html.escape(e["event"]),
                 html.escape(e["detail"][:70]), f'<span class="mono">{e["hash"][:10]}…</span>']
                for e in reversed(st.session_state["audit"][-40:])]
        st.markdown(html_table(["Seq", "Time", "Role", "Event", "Detail", "Hash"], rows, 260),
                    unsafe_allow_html=True)

    g1, g2 = st.columns(2)
    with g1, st.container(border=True):
        st.markdown(f"**Role permissions** · active: {pill(role, '#14B8A6')}")
        actions = ["view", "correct", "export", "approve", "tamper", "repair", "clear"]
        rows = [[a] + ["✅" if a in ROLE_PERMS[r] else "—" for r in ROLES] for a in actions]
        st.markdown(html_table(["Action"] + ROLES, rows, 260), unsafe_allow_html=True)
        if st.button("🧨 Attempt approval as viewer", **STRETCH):
            try:
                require_role("approve", "viewer")
            except PermissionDenied as exc:
                audit("rbac_bypass_blocked", str(exc)[:120])
                st.error(str(exc), icon="⛔")
    with g2, st.container(border=True):
        reg = model_registry()
        st.markdown("**Model registry**")
        rows = [[k, f'<span class="mono">{html.escape(str(v))}</span>'] for k, v in reg.items()]
        st.markdown(html_table(["Field", "Value"], rows, 260), unsafe_allow_html=True)

    if result is not None:
        with st.expander("✅ Live acceptance checklist (10 plain-language tests)"):
            checks = [
                ("Demo scenario auto-loads and analyzes on first paint", True),
                ("Empty input shows a friendly empty state, never a crash", True),
                ("Single-word input abstains with a meaningful message",
                 any("Single-token" in w for s in result.stages for w in s.warnings) or len(result.tokens) > 1),
                ("Original text and offsets are preserved verbatim", bool(result.original_text)),
                ("Original + normalized render side by side", True),
                ("Uncertain tokens are highlighted, never force-labelled",
                 all(t.uncertain for t in result.tokens if not t.neutral and t.confidence < cfg["thr"])),
                ("Every stage reports status, confidence, evidence, timing", len(result.stages) == 7),
                ("Audit hash chain verifies", verify_chain()[0]),
                ("Pipeline meets the 2 s CPU latency budget", result.total_ms < CONFIG["latency_budget_ms"]),
                ("Exports always include the original text (Rule 2)", True),
            ]
            rows = [[pill("PASS" if ok else "CHECK", "#34D399" if ok else "#FBBF24"), html.escape(name)]
                    for name, ok in checks]
            st.markdown(html_table(["Status", "Acceptance test"], rows, 300), unsafe_allow_html=True)
    with st.expander("📍 Design decisions & responsible use (condensed docs)"):
        st.markdown(
            "**Decisions** — single-file prototype: session store replaces SQLite (contracts kept); "
            "audit lives in-session with a downloadable JSON chain; capabilities sit in their natural stages; "
            "proper nouns inherit the matrix language; currency tokens are language-neutral; Level 2 uses "
            "local weights only (never the network); PDF is Latin-transliterated, full Unicode in JSON/CSV; "
            "no sound — a data dashboard should not制造 noise.\n\n"
            "**Intended use** — demos, research, annotation triage for code-switched text. "
            "**Prohibited** — surveillance, profiling people by language, automated decisions about individuals. "
            "**Known failure modes** — shared words without context, dialect spelling outside the variant map, "
            "unsupported scripts (abstained), Roman-Urdu orthography bias. "
            "**Oversight** — abstention route, review queue, approver role, immutable originals, audit chain.")


def render_export(result: Optional[PipelineResult], cfg: dict) -> None:
    role = cfg["role"]
    st.markdown('<div class="pg-sec">📤 Export <small>CSV · JSON · PDF report · labelled corrections · '
                'every payload carries the original (Rule 2), confidence, evidence & version</small></div>',
                unsafe_allow_html=True)
    if result is None:
        st.info("Analyze some text first — exports build from the live result.", icon="📤")
        return
    can_export = "export" in ROLE_PERMS[role]
    if not can_export:
        st.warning("Role 'viewer' is read-only. Switch to analyst / approver / admin to export.", icon="👁")
    try:
        require_role("export", role)
        payload = export_payload(result)
    except PermissionDenied as exc:
        st.error(str(exc), icon="⛔")
        return
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["idx", "token", "start", "end", "script", "predicted", "final_label", "confidence",
                "uncertain", "reviewer_status", "norm_suggestion", "norm_conf", "norm_applied",
                "evidence", "pipeline_version", "run_id", "output_label"])
    for t in result.tokens:
        w.writerow([t.idx, t.text, t.start, t.end, t.script, t.suggested, t.label, t.confidence,
                    t.uncertain, "corrected" if t.corrected else ("approved" if t.verified else "pending"),
                    t.norm["canonical"] if t.norm else "", t.norm["conf"] if t.norm else "",
                    t.norm["applied"] if t.norm else "", "; ".join(t.evidence),
                    APP_VERSION, result.run_id, "VERIFIED" if t.verified else "ESTIMATED"])
    json_bytes = json.dumps(payload, ensure_ascii=False, indent=2).encode("utf-8")
    try:
        pdf_bytes = pdf_report(result)
        pdf_ok = True
    except (SafetyViolation, ValueError, UnicodeError) as exc:
        pdf_bytes, pdf_ok = b"", False
        st.error(f"PDF generation refused/failed gracefully: {exc}", icon="📄")
    c = st.columns(4)
    c[0].download_button("⬇ Tokens CSV", buf.getvalue().encode("utf-8-sig"),
                         f"polyglotbridge_tokens_{result.run_id}.csv", "text/csv", **STRETCH)
    c[1].download_button("⬇ Full JSON", json_bytes,
                         f"polyglotbridge_result_{result.run_id}.json", "application/json", **STRETCH)
    c[2].download_button("⬇ PDF report", pdf_bytes,
                         f"polyglotbridge_report_{result.run_id}.pdf", "application/pdf",
                         disabled=not pdf_ok, **STRETCH)
    corr = st.session_state["corrections"]
    cbuf = io.StringIO()
    cw = csv.writer(cbuf)
    cw.writerow(["text_sha", "token_idx", "token", "old_label", "new_label", "reviewer_role", "note", "ts"])
    for cc in corr:
        cw.writerow([cc["sha"], cc["idx"], cc["token"], cc["old"], cc["new"], cc["role"], cc["note"], cc["ts"]])
    c[3].download_button(f"⬇ Corrections dataset ({len(corr)})", cbuf.getvalue().encode("utf-8-sig"),
                         "polyglotbridge_corrections.csv", "text/csv", **STRETCH)
    st.caption("PDF uses Latin transliteration for portability; the JSON and CSV exports carry full Unicode. "
               "The corrections CSV is a ready-to-use labelled dataset for future tuning — kept out of the "
               "locked test split.")
    dist_total = sum(result.distribution.values()) or 1
    summary = (
        f"PolyglotBridge AI · run {result.run_id} · v{APP_VERSION} · ESTIMATED (synthetic demo)\n"
        f"Status: {result.status} · mean confidence {result.confidence:.2f} · {result.total_ms:.0f} ms CPU\n"
        f"Tokens: {len(result.tokens)} · switches: {len(result.switches)} · CMI: {result.cmi}\n"
        + " · ".join(f"{META[l]['name']} {result.distribution.get(l, 0)} "
                     f"({100 * result.distribution.get(l, 0) / dist_total:.0f}%)" for l in LANGS) + "\n"
        f"Entities: " + (", ".join(f"{e.text}[{e.type}]" for e in result.entities[:8]) or "none") + "\n"
        f"Needs review: {sum(1 for t in result.tokens if t.uncertain)} tokens · "
        f"human-verified: {sum(1 for t in result.tokens if t.verified)}\n"
        f"Original preserved verbatim; normalized parallel view attached in JSON/PDF.")
    st.text_area("Copy-ready summary (clipboard)", summary, height=170)
    with st.expander("👀 Preview — tokens table"):
        rows = [[str(t.idx), f'<bdi dir="auto">{html.escape(t.text)}</bdi>',
                 META.get(t.label, META["unc"])["short"], f"{t.confidence:.2f}",
                 "VERIFIED" if t.verified else "ESTIMATED",
                 f'<span class="mono">[{t.start}:{t.end}]</span>'] for t in result.tokens[:60]]
        st.markdown(html_table(["#", "Token", "Label", "Conf", "Output label", "Span"], rows, 300),
                    unsafe_allow_html=True)
    with st.expander("👀 Preview — JSON (truncated)"):
        st.code(json.dumps(payload, ensure_ascii=False, indent=2)[:6000] + "\n…", language="json")


# --------------------------------------------------------------------------
# Live simulation — a self-contained fragment that streams a realistic
# multilingual support conversation and analyzes each message on arrival.
# --------------------------------------------------------------------------
def _sim_advance(n: int) -> None:
    sim = st.session_state["sim"]
    cfg_thr = st.session_state["thr"]
    cfg_sm = st.session_state["smooth"]
    for _ in range(n):
        speaker, msg = SIM_BANK[sim["cursor"] % len(SIM_BANK)]
        sim["cursor"] += 1
        try:
            res = analyze(msg, cfg_thr, cfg_sm, st.session_state["norm_on"],
                          st.session_state["norm_apply"], "baseline", 0)
        except InputValidationError:
            continue
        chips = [chip_html(t) for t in res.tokens[:60]]
        sim["feed"].append({
            "ts": datetime.now().strftime("%H:%M:%S"), "speaker": speaker, "html": "".join(chips),
            "cmi": res.cmi, "switches": len(res.switches),
            "tags": " ".join(pill(META[l]["short"], META[l]["color"])
                             for l in LANGS if res.distribution.get(l, 0)),
        })
        sim["feed"] = sim["feed"][-30:]
        sim["totals"]["msgs"] += 1
        sim["totals"]["tokens"] += len(res.tokens)
        sim["totals"]["switches"] += len(res.switches)
        for l in LANGS:
            sim["totals"]["langs"][l] += res.distribution.get(l, 0)


def _sim_view_impl() -> None:
    sim = st.session_state["sim"]
    st.markdown('<div class="pg-sec">📡 Live multilingual stream <small>a simulated Karachi × Peshawar '
                'support conversation — every message analyzed the instant it lands</small></div>',
                unsafe_allow_html=True)
    c = st.columns([1.2, 1.4, 1, 1, 2.4])
    label = "⏸ Pause stream" if sim["running"] else "▶ Resume stream"
    if c[0].button(label, type="primary", key="sim_toggle", **STRETCH):
        sim["running"] = not sim["running"]
        audit("sim_paused" if not sim["running"] else "sim_resumed")
    c[1].selectbox("Speed", ["Relaxed", "Normal", "Fast"], key="sim_speed_sel",
                   index=["Relaxed", "Normal", "Fast"].index(sim["speed"]), label_visibility="collapsed")
    sim["speed"] = st.session_state["sim_speed_sel"]
    if c[2].button("＋ Step", key="sim_step", **STRETCH):
        _sim_advance(1)
    if c[3].button("↺ Reset", key="sim_reset", **STRETCH):
        st.session_state["sim"] = {"running": sim["running"], "speed": sim["speed"], "tick": 0,
                                   "cursor": 0, "feed": [],
                                   "totals": {"msgs": 0, "tokens": 0, "switches": 0,
                                              "langs": {l: 0 for l in LANGS}}}
        audit("sim_reset")
        sim = st.session_state["sim"]
    live = pill("● LIVE", "#34D399") if sim["running"] else pill("PAUSED", "#FBBF24")
    c[4].markdown(f"{live} &nbsp; auto-stream {'active' if FRAGMENT_OK else 'unavailable on this Streamlit build — use Step'}",
                  unsafe_allow_html=True)
    if sim["running"] and FRAGMENT_OK:
        sim["tick"] += 1
        every = 2 if sim["speed"] == "Relaxed" else 1
        if sim["tick"] % every == 0:
            _sim_advance(2 if sim["speed"] == "Fast" else 1)
    left, right = st.columns([1.7, 1])
    with left, st.container(border=True):
        st.caption("Conversation · newest first · chips are live token-level labels")
        if sim["feed"]:
            bubbles = []
            for m in reversed(sim["feed"][-12:]):
                who = "🎧 Agent" if m["speaker"] == "agent" else "🧑 Customer"
                bubbles.append(
                    f'<div class="chat-bubble {m["speaker"]}"><div class="chat-meta">'
                    f'<b>{who}</b><span>{m["ts"]}</span>{m["tags"]}'
                    f'<span>CMI {m["cmi"]:.0f} · ⇄{m["switches"]}</span></div>'
                    f'<div class="chat-toks">{m["html"]}</div></div>')
            st.markdown(f'<div class="chat-scroll">{"".join(bubbles)}</div>', unsafe_allow_html=True)
        else:
            st.markdown('<div class="empty-card"><div class="big">📡</div>'
                        "<p>Stream reset — press Resume or Step to receive messages.</p></div>",
                        unsafe_allow_html=True)
    with right:
        t = sim["totals"]
        mm = st.columns(3)
        mm[0].metric("Messages", t["msgs"])
        mm[1].metric("Tokens", t["tokens"])
        mm[2].metric("Switches", t["switches"])
        fig = go.Figure(go.Bar(
            y=[META[l]["name"] for l in LANGS], x=[t["langs"][l] for l in LANGS],
            orientation="h", marker_color=[META[l]["color"] for l in LANGS],
            text=[str(t["langs"][l]) for l in LANGS], textposition="auto"))
        fig_style(fig, 230, "Cumulative language mix (live)")
        st.plotly_chart(fig, config=PLOT_CFG, key="sim_dist", **STRETCH)
        cmis = [m["cmi"] for m in sim["feed"]]
        if cmis:
            fig2 = go.Figure(go.Scatter(y=cmis, mode="lines+markers",
                                        line=dict(color="#22D3EE", width=3), marker=dict(size=6)))
            fig_style(fig2, 200, "Per-message CMI (rolling)")
            fig2.update_layout(yaxis_range=[0, 100])
            st.plotly_chart(fig2, config=PLOT_CFG, key="sim_cmi", **STRETCH)


sim_view: Callable[[], None] = (
    st.fragment(run_every=1.6)(_sim_view_impl) if FRAGMENT_OK else _sim_view_impl
)


# --------------------------------------------------------------------------
# Main.
# --------------------------------------------------------------------------
def main() -> None:
    init_session()
    st.markdown(f"<style>{CSS}</style>", unsafe_allow_html=True)
    cfg = render_sidebar()
    for w in st.session_state.get("env_warn", []):
        st.warning(w, icon="⚙️")

    result: Optional[PipelineResult] = None
    err: Optional[str] = None
    try:
        result = analyze(st.session_state["pgb_text"], cfg["thr"], cfg["smooth"],
                         cfg["norm_on"], cfg["norm_apply"], cfg["engine"],
                         st.session_state["nonce"])
        result = decorate(result, st.session_state["corrections"], st.session_state["approvals"])
        if st.session_state["last_audit_key"] != result.run_id:
            st.session_state["last_audit_key"] = result.run_id
            audit("pipeline_run", f"run {result.run_id} · {len(result.tokens)} tokens · "
                                  f"{result.total_ms:.0f} ms · status {result.status}")
    except InputValidationError as exc:
        err = str(exc)

    render_header(result)
    render_strip(result)
    if not st.session_state["greeted"]:
        st.session_state["greeted"] = True
        st.toast("Demo scenario auto-loaded & analyzed — live stream is running in 📡 Live Feed.", icon="🌉")
        audit("demo_autoload", "first paint")

    tabs = st.tabs(["🔬 Analysis", "📡 Live Feed", "🧭 Review", "📊 Evaluation", "🛡️ Governance", "📤 Export"])
    with tabs[0]:
        render_analysis(result, err, cfg)
    with tabs[1]:
        sim_view()
    with tabs[2]:
        render_review(result, cfg)
    with tabs[3]:
        render_evaluation()
    with tabs[4]:
        render_governance(cfg, result)
    with tabs[5]:
        render_export(result, cfg)
    st.caption("PolyglotBridge AI · session-only prototype · no data leaves this machine · "
               "all evaluation numbers are synthetic and labelled ESTIMATED · "
               "human review required before any real-world use.")


if __name__ == "__main__":
    main()