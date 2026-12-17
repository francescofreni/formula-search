"""Space OpenAI requests across local formula-search processes."""

import math
import os
import sqlite3
import time
from contextlib import closing
from pathlib import Path


class RequestPacer:
    def __init__(self, rpm: float) -> None:
        if not math.isfinite(rpm) or rpm <= 0:
            raise ValueError(
                "FORMULA_SEARCH_OPENAI_RPM must be positive and finite"
            )
        self.interval = 60 / rpm
        cache = Path(
            os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
        )
        self.path = cache / "formula-search" / "openai-pacing.sqlite3"
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute(
                "CREATE TABLE IF NOT EXISTS pacing "
                "(id INTEGER PRIMARY KEY, next_request REAL NOT NULL)"
            )
            db.execute("INSERT OR IGNORE INTO pacing VALUES (1, 0)")

    def wait(self) -> None:
        while True:
            with closing(sqlite3.connect(self.path)) as db, db:
                db.execute("BEGIN IMMEDIATE")
                (next_request,) = db.execute(
                    "SELECT next_request FROM pacing"
                ).fetchone()
                now = time.time()
                if now >= next_request:
                    db.execute(
                        "UPDATE pacing SET next_request = ?",
                        (now + self.interval,),
                    )
                    return
            time.sleep(next_request - now)

    def defer(self, seconds: float) -> None:
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute(
                "UPDATE pacing SET next_request = max(next_request, ?)",
                (time.time() + seconds,),
            )
