#!/usr/bin/env python3
"""
Stream live UNAIDS / World Bank / Our World in Data global HIV incidence (1990-2024),
antiretroviral therapy (ART) coverage (2000-2024), and HIV prevalence (1990-2024)
directly in memory (zero raw CSVs written to disk), compute empirical tests of Parts I-IV,
and save data/validation_results.json with SHA-256 digests.
"""

from __future__ import annotations
import csv
import datetime as dt
import hashlib
import io
import json
import statistics
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
DATA_DIR.mkdir(parents=True, exist_ok=True)

URLS = {
    "owid_hiv_incidence": {
        "name": "UNAIDS / WHO / OWID Incidence of HIV (per 1,000 uninfected, ages 15-49, 1990-2024)",
        "url": "https://ourworldindata.org/grapher/incidence-of-hiv-sdgs.csv?v=1&csvType=full&useColumnShortNames=true",
        "citation": "UNAIDS / WHO Global Health Observatory via Our World in Data (1990-2024).",
    },
    "owid_hiv_art_coverage": {
        "name": "UNAIDS / World Bank / OWID Antiretroviral Therapy Coverage Among PLHIV (%, 2000-2024)",
        "url": "https://ourworldindata.org/grapher/antiretroviral-therapy-coverage-among-people-living-with-hiv.csv?v=1&csvType=full&useColumnShortNames=true",
        "citation": "UNAIDS / World Bank WDI (SH.HIV.ARTC.ZS) via Our World in Data (2000-2024).",
    },
    "owid_hiv_prevalence": {
        "name": "UNAIDS / IHME / OWID Share of Population Ages 15-49 Living with HIV (%, 1990-2024)",
        "url": "https://ourworldindata.org/grapher/share-of-population-infected-with-hiv-ihme.csv?v=1&csvType=full&useColumnShortNames=true",
        "citation": "UNAIDS / WHO via Our World in Data (1990-2024).",
    },
}


def fetch_csv(url: str) -> tuple[list[dict[str, str]], int, str]:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        raw = resp.read()
    digest = hashlib.sha256(raw).hexdigest()
    rows = list(csv.DictReader(io.StringIO(raw.decode("utf-8-sig"))))
    return rows, len(raw), digest


def pf(v: str | None) -> float | None:
    if v is None or v.strip() == "":
        return None
    try:
        return float(v)
    except ValueError:
        return None


def main() -> int:
    inc_rows, inc_bytes, inc_sha = fetch_csv(URLS["owid_hiv_incidence"]["url"])
    art_rows, art_bytes, art_sha = fetch_csv(URLS["owid_hiv_art_coverage"]["url"])
    prv_rows, prv_bytes, prv_sha = fetch_csv(URLS["owid_hiv_prevalence"]["url"])

    col_inc = "hiv_incidence__age_15_49__sex_total__estimate_central"
    col_art = "sh_hiv_artc_zs"
    col_prv = "hiv_prevalence__age_15_49__sex_total__estimate_central"

    inc_map: dict[tuple[str, int], float] = {}
    art_map: dict[tuple[str, int], float] = {}
    prv_map: dict[tuple[str, int], float] = {}
    names: dict[str, str] = {}

    for r in inc_rows:
        code = r.get("code", "")
        val = pf(r.get(col_inc))
        if len(code) == 3 and val is not None:
            inc_map[(code, int(r["year"]))] = val
            names[code] = r["entity"]
    for r in art_rows:
        code = r.get("code", "")
        val = pf(r.get(col_art))
        if len(code) == 3 and val is not None:
            art_map[(code, int(r["year"]))] = val
            names.setdefault(code, r["entity"])
    for r in prv_rows:
        code = r.get("code", "")
        val = pf(r.get(col_prv))
        if len(code) == 3 and val is not None:
            prv_map[(code, int(r["year"]))] = val
            names.setdefault(code, r["entity"])

    # --- Test 1: Latest-Year UNAIDS IPR vs ART Coverage ---
    ipr_entries = []
    for iso in sorted(names):
        for yr in [2024, 2023, 2022, 2021]:
            if (iso, yr) in art_map and (iso, yr) in inc_map and (iso, yr) in prv_map:
                prv_v = prv_map[(iso, yr)]
                if prv_v > 0:
                    inc_v = inc_map[(iso, yr)]
                    art_v = art_map[(iso, yr)]
                    ipr = inc_v / (10.0 * prv_v)
                    ipr_entries.append({
                        "country": names[iso],
                        "iso3": iso,
                        "year": yr,
                        "art_pct": round(art_v, 1),
                        "inc_per_1k": round(inc_v, 4),
                        "prev_pct": round(prv_v, 3),
                        "ipr": round(ipr, 4),
                    })
                    break

    def summarize_stratum(sub: list[dict]) -> dict:
        return {
            "n": len(sub),
            "median_ipr": round(statistics.median(x["ipr"] for x in sub), 4) if sub else None,
            "n_below_003": sum(1 for x in sub if x["ipr"] < 0.03),
            "pct_below_003": round(100.0 * sum(1 for x in sub if x["ipr"] < 0.03) / len(sub), 1) if sub else 0.0,
        }

    s_lo = [x for x in ipr_entries if x["art_pct"] < 50.0]
    s_mid = [x for x in ipr_entries if 50.0 <= x["art_pct"] < 75.0]
    s_hi = [x for x in ipr_entries if x["art_pct"] >= 75.0]

    test1 = {
        "n_countries": len(ipr_entries),
        "strata_by_art": {
            "art_lt_50": summarize_stratum(s_lo),
            "art_50_to_75": summarize_stratum(s_mid),
            "art_ge_75": summarize_stratum(s_hi),
        },
        "countries": ipr_entries,
    }

    # --- Test 2: Paired 2010 -> Latest ART Scale-Up >= +20 pp Stratified by Epidemic Type ---
    pairs = []
    for iso in sorted(names):
        if (iso, 2010) in art_map and (iso, 2010) in inc_map and (iso, 2010) in prv_map and inc_map[(iso, 2010)] > 0:
            for yr in [2024, 2023, 2022, 2021]:
                if (iso, yr) in art_map and (iso, yr) in inc_map:
                    a0, a1 = art_map[(iso, 2010)], art_map[(iso, yr)]
                    i0, i1 = inc_map[(iso, 2010)], inc_map[(iso, yr)]
                    p0 = prv_map[(iso, 2010)]
                    if a1 - a0 >= 20.0:
                        if p0 >= 1.0:
                            ep_type = "generalized_ge_1pct"
                        elif p0 >= 0.2:
                            ep_type = "intermediate_0.2_to_1pct"
                        else:
                            ep_type = "concentrated_lt_0.2pct"
                        pairs.append({
                            "country": names[iso],
                            "iso3": iso,
                            "year_end": yr,
                            "prev_2010_pct": round(p0, 3),
                            "epidemic_type": ep_type,
                            "art_2010_pct": round(a0, 1),
                            "art_end_pct": round(a1, 1),
                            "art_gain_pp": round(a1 - a0, 1),
                            "inc_2010": round(i0, 4),
                            "inc_end": round(i1, 4),
                            "inc_pct_change": round(100.0 * (i1 - i0) / i0, 1),
                        })
                    break

    def summarize_pairs(sub: list[dict]) -> dict:
        n_dec = sum(1 for x in sub if x["inc_pct_change"] < 0)
        return {
            "n": len(sub),
            "n_declined": n_dec,
            "pct_declined": round(100.0 * n_dec / len(sub), 1) if sub else 0.0,
            "n_increased_or_flat": len(sub) - n_dec,
            "median_art_gain_pp": round(statistics.median(x["art_gain_pp"] for x in sub), 1) if sub else None,
            "median_inc_pct_change": round(statistics.median(x["inc_pct_change"] for x in sub), 1) if sub else None,
        }

    test2 = {
        "overall": summarize_pairs(pairs),
        "by_epidemic_type": {
            "generalized_ge_1pct": summarize_pairs([x for x in pairs if x["epidemic_type"] == "generalized_ge_1pct"]),
            "intermediate_0.2_to_1pct": summarize_pairs([x for x in pairs if x["epidemic_type"] == "intermediate_0.2_to_1pct"]),
            "concentrated_lt_0.2pct": summarize_pairs([x for x in pairs if x["epidemic_type"] == "concentrated_lt_0.2pct"]),
        },
        "top_generalized_declines": sorted(
            [x for x in pairs if x["epidemic_type"] == "generalized_ge_1pct"],
            key=lambda x: x["inc_pct_change"],
        )[:10],
        "top_increasing_exceptions": sorted(
            [x for x in pairs if x["inc_pct_change"] >= 0],
            key=lambda x: x["inc_pct_change"],
            reverse=True,
        )[:12],
        "all_pairs": pairs,
    }

    # --- Test 3: Flagship High-Burden African Longitudinal Trajectories (2000-2024) ---
    flagships = ["ZAF", "SWZ", "BWA", "ZWE", "MWI", "KEN"]
    trajectories = {}
    for iso in flagships:
        pts = []
        for yr in range(2000, 2025):
            if (iso, yr) in art_map and (iso, yr) in inc_map:
                pts.append({
                    "year": yr,
                    "art_pct": round(art_map[(iso, yr)], 1),
                    "inc_per_1k": round(inc_map[(iso, yr)], 3),
                })
        trajectories[names.get(iso, iso)] = pts

    # --- Test 4: Theoretical Benchmarks ---
    test4 = {
        "cascade_targets": [
            {"target": "90-90-90", "stage_pct": 90.0, "net_suppression_pct": 72.9, "max_eliminable_R0_UU": round(1.0 / (1.0 - 0.729), 3)},
            {"target": "95-95-95", "stage_pct": 95.0, "net_suppression_pct": 85.7375, "max_eliminable_R0_UU": round(8000.0 / 1141.0, 4)},
            {"target": "98-98-98", "stage_pct": 98.0, "net_suppression_pct": 94.1192, "max_eliminable_R0_UU": round(1.0 / (1.0 - 0.941192), 3)},
        ],
        "anderson_may_inflation": [
            {"cv2": cv2, "R0_het_at_R0hom_2": round(2.0 * (1.0 + cv2), 2), "V_crit_UU_pct": round(100.0 * (1.0 - 1.0 / (2.0 * (1.0 + cv2))), 2)}
            for cv2 in [0.0, 0.5, 1.0, 2.0, 3.0, 5.0]
        ],
    }

    result = {
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "datasets": {
            "owid_hiv_incidence": {**URLS["owid_hiv_incidence"], "bytes": inc_bytes, "rows": len(inc_rows), "sha256": inc_sha},
            "owid_hiv_art_coverage": {**URLS["owid_hiv_art_coverage"], "bytes": art_bytes, "rows": len(art_rows), "sha256": art_sha},
            "owid_hiv_prevalence": {**URLS["owid_hiv_prevalence"], "bytes": prv_bytes, "rows": len(prv_rows), "sha256": prv_sha},
        },
        "test1_ipr_by_art_coverage": test1,
        "test2_paired_art_scaleup_stratified": test2,
        "test3_flagship_african_trajectories": trajectories,
        "test4_theoretical_benchmarks": test4,
    }

    out_path = DATA_DIR / "validation_results.json"
    out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"WROTE {out_path} ({out_path.stat().st_size} bytes)")
    print("TEST1 IPR:", test1["strata_by_art"])
    print("TEST2 OVERALL:", test2["overall"])
    print("TEST2 BY_TYPE:", test2["by_epidemic_type"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
