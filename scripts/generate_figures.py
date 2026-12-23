#!/usr/bin/env python3
"""
Generate 4 publication-grade vector SVG figures for:
HIV Treatment-as-Prevention (TasP), UNAIDS 95-95-95 Cascade Bottlenecks, Acute-Phase Barriers,
PrEP Synergy, and Core-Group Network Amplification (Lean 4 + 2010-2024 UNAIDS/WHO Validation).
"""

from __future__ import annotations
import json
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "data" / "validation_results.json"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def svg_header(w: int, h: int, title: str) -> list[str]:
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
        f"  <title>{escape(title)}</title>",
        "  <style>",
        "    .bg { fill: #ffffff; }",
        "    .panel { fill: #f8fafc; stroke: #cbd5e1; stroke-width: 1; }",
        "    .grid { stroke: #e2e8f0; stroke-width: 1; stroke-dasharray: 3,3; }",
        "    .axis { stroke: #334155; stroke-width: 1.4; }",
        "    .title { font-family: 'Segoe UI', Arial, sans-serif; font-size: 15.5px; font-weight: 700; fill: #0f172a; }",
        "    .subtitle { font-family: 'Segoe UI', Arial, sans-serif; font-size: 11.6px; fill: #475569; }",
        "    .ptitle { font-family: 'Segoe UI', Arial, sans-serif; font-size: 13px; font-weight: 700; fill: #1e293b; }",
        "    .label { font-family: 'Segoe UI', Arial, sans-serif; font-size: 11px; fill: #334155; }",
        "    .tick { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10px; fill: #475569; }",
        "    .annot { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10.2px; font-weight: 600; fill: #0f172a; }",
        "    .legend { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10px; fill: #1e293b; }",
        "  </style>",
        f'  <rect class="bg" x="0" y="0" width="{w}" height="{h}" rx="6"/>',
    ]


def polyline(points: list[tuple[float, float]], stroke: str, width: float = 2.4, dash: str = "") -> str:
    pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    d = f' stroke-dasharray="{dash}"' if dash else ""
    return f'  <polyline fill="none" stroke="{stroke}" stroke-width="{width}"{d} points="{pts}"/>'


def build_fig1() -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 1: UNAIDS Cascade Ceiling, Acute-Phase Barrier, and PrEP Rescue")
    out.append('  <text class="title" x="24" y="28">Figure 1. UNAIDS Cascade Ceilings (Part I), Acute-Phase Inflation (Part II), &amp; PrEP Rescue (Part III)</text>')
    out.append('  <text class="subtitle" x="24" y="46">95–95–95 yields 85.74% suppression (eliminates R₀ &lt; 7.01); acute transmission inflates V_crit and requires PrEP when R_a ≥ 1</text>')

    # Panel A: Cascade ceiling bar comparison (90-90-90, 95-95-95, 98-98-98) + bottleneck priority
    ax0, ay0, aw, ah = 70, 82, 400, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Multiplicative Cascade Attrition &amp; Bottleneck Priority</text>')

    def my(pct: float) -> float:
        return ay0 + ah - (pct / 100.0) * ah

    for pv in [0, 20, 40, 60, 80, 100]:
        y = my(pv)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{pv}%</text>')

    bars = [
        ("90–90–90", 72.9, "R₀≤3.69", "#64748b"),
        ("95–95–95", 85.74, "R₀≤7.01", "#2563eb"),
        ("98–98–98", 94.12, "R₀≤17.0", "#0f766e"),
        ("70→80%\n(Weakest)", 64.8, "+8.1 pp", "#d97706"),
        ("90→100%\n(Strong)", 63.0, "+6.3 pp", "#94a3b8"),
    ]
    gw = aw / len(bars)
    bw_bar = 44
    for i, (lbl, val, sub, col) in enumerate(bars):
        cx = ax0 + (i + 0.5) * gw
        yt = my(val)
        out.append(f'  <rect x="{cx-bw_bar/2:.1f}" y="{yt:.1f}" width="{bw_bar}" height="{ay0+ah-yt:.1f}" fill="{col}" fill-opacity="0.88" rx="3"/>')
        out.append(f'  <text class="annot" x="{cx:.1f}" y="{yt-15:.1f}" text-anchor="middle" fill="{col}">{val:.1f}%</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{yt-4:.1f}" text-anchor="middle">{escape(sub)}</text>')
        lines = lbl.split("\n")
        for li, ln in enumerate(lines):
            out.append(f'  <text class="tick" x="{cx:.1f}" y="{ay0+ah+15+li*12}" text-anchor="middle">{escape(ln)}</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Net Population Viral Suppression V (%)</text>')

    # Panel B: Acute-phase threshold inflation V_crit_split(R_a) for R0 = 3.0 vs PrEP rescue
    bx0, by0, bw, bh = 545, 82, 405, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Acute-Phase Threshold Inflation (R₀ = 3, U=U)</text>')

    def bx(ra: float) -> float:
        return bx0 + (ra / 1.3) * bw

    def by(v_pct: float) -> float:
        return by0 + bh - ((v_pct - 50.0) / 55.0) * bh

    for vp in [50, 60, 70, 80, 90, 100]:
        y = by(vp)
        out.append(f'  <line class="grid" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">{vp}%</text>')
    for rv in [0.0, 0.3, 0.6, 0.9, 1.0, 1.2]:
        x = bx(rv)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{by0+bh+16}" text-anchor="middle">{rv:.1f}</text>')

    # Shade impossible chronic-only region R_a >= 1.0
    out.append(f'  <rect x="{bx(1.0):.1f}" y="{by0}" width="{bx0+bw-bx(1.0):.1f}" height="{bh}" fill="#fecaca" fill-opacity="0.45"/>')
    out.append(f'  <line x1="{bx(1.0):.1f}" y1="{by0}" x2="{bx(1.0):.1f}" y2="{by0+bh}" stroke="#dc2626" stroke-width="1.6" stroke-dasharray="4,3"/>')
    out.append(f'  <text class="annot" x="{bx(1.03):.1f}" y="{by(96):.1f}" fill="#b91c1c">R_a ≥ 1:</text>')
    out.append(f'  <text class="tick" x="{bx(1.03):.1f}" y="{by(91):.1f}" fill="#b91c1c">Chronic TasP</text>')
    out.append(f'  <text class="tick" x="{bx(1.03):.1f}" y="{by(86):.1f}" fill="#b91c1c">impossible!</text>')

    # Naive homogeneous V_crit = 66.7%
    out.append(f'  <line x1="{bx0}" y1="{by(66.67):.1f}" x2="{bx(1.0):.1f}" y2="{by(66.67):.1f}" stroke="#64748b" stroke-width="2" stroke-dasharray="5,3"/>')
    out.append(f'  <text class="tick" x="{bx(0.05):.1f}" y="{by(66.67)-6:.1f}">Naive homogeneous V_crit = 66.7%</text>')

    # Split V_crit(Ra) = (3 - 1) / (3 - Ra) = 2 / (3 - Ra)
    pts_sp = [(bx(ra), by(100.0 * 2.0 / (3.0 - ra))) for ra in [i * 0.02 for i in range(51)]]
    out.append(polyline(pts_sp, "#dc2626", 2.8))

    # Split + PrEP (phi*u = 0.30): (Ra + (3-Ra)(1-V))*0.7 = 1 => 1 - V = (1/0.7 - Ra)/(3-Ra) => V = (3 - 1/0.7)/(3-Ra)
    pts_pr = [(bx(ra), by(100.0 * (3.0 - 1.0 / 0.7) / (3.0 - ra))) for ra in [i * 0.02 for i in range(65)]]
    out.append(polyline(pts_pr, "#0f766e", 2.8))

    # Witness 2 point at Ra=0.6 (V_crit=83.3%)
    out.append(f'  <circle cx="{bx(0.6):.1f}" cy="{by(83.33):.1f}" r="4.5" fill="#dc2626" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{bx(0.6)-8:.1f}" y="{by(83.33)-10:.1f}" text-anchor="end" fill="#b91c1c">W2: 66.7%→83.3%</text>')

    # Witness 3 point at Ra=1.2 with PrEP
    v_w3 = 100.0 * (3.0 - 1.0 / 0.7) / (3.0 - 1.2)
    out.append(f'  <circle cx="{bx(1.2):.1f}" cy="{by(v_w3):.1f}" r="4.5" fill="#0f766e" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{bx(1.18):.1f}" y="{by(v_w3)-10:.1f}" text-anchor="end" fill="#0f766e">W3 PrEP Rescue (φu=30%)</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" x="{bx0+bw/2}" y="{by0+bh+36}" text-anchor="middle">Acute-Phase Reproduction Number R_a</text>')
    out.append(f'  <text class="label" transform="rotate(-90 498 {by0+bh/2})" x="498" y="{by0+bh/2}" text-anchor="middle">Required Chronic Viral Suppression V_crit (%)</text>')

    out.append("</svg>")
    (FIG_DIR / "fig1_cascade_bottleneck_and_acute_barrier.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig2(data: dict) -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 2: UNAIDS ART Coverage vs Incidence-to-Prevalence Ratio (IPR)")
    out.append('  <text class="title" x="24" y="28">Figure 2. Global ART Coverage vs. UNAIDS Incidence-to-Prevalence Ratio (IPR, n = 136 Countries)</text>')
    out.append('  <text class="subtitle" x="24" y="46">Median IPR drops 63% across ART strata (0.0917 → 0.0617 → 0.0340), yet 57% of ART ≥ 75% countries remain above the 0.03 transition threshold</text>')

    countries = data["test1_ipr_by_art_coverage"]["countries"]
    strata = data["test1_ipr_by_art_coverage"]["strata_by_art"]

    # Panel A: Scatter ART (%) vs IPR (clamped to 0.25)
    ax0, ay0, aw, ah = 72, 82, 410, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. ART Coverage (%) vs. Latest-Year IPR (n = 136)</text>')

    def mx(art: float) -> float:
        return ax0 + (art / 100.0) * aw

    def my(ipr: float) -> float:
        return ay0 + ah - (min(0.22, ipr) / 0.22) * ah

    for iv in [0.0, 0.03, 0.06, 0.10, 0.15, 0.20]:
        y = my(iv)
        cls = "axis" if iv == 0.03 else "grid"
        col = ' stroke="#0f766e" stroke-width="1.6" stroke-dasharray="4,3"' if iv == 0.03 else ""
        if iv == 0.03:
            out.append(f'  <line x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"{col}/>')
        else:
            out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{iv:.2f}</text>')
    for av in [0, 25, 50, 75, 100]:
        x = mx(av)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{ay0}" x2="{x:.1f}" y2="{ay0+ah}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{ay0+ah+16}" text-anchor="middle">{av}%</text>')

    out.append(f'  <text class="annot" x="{ax0+8}" y="{my(0.03)-5:.1f}" fill="#0f766e">UNAIDS Transition Benchmark (IPR = 0.03)</text>')

    for c in countries:
        col = "#0f766e" if c["ipr"] < 0.03 else ("#2563eb" if c["art_pct"] >= 75 else "#dc2626")
        out.append(f'  <circle cx="{mx(c["art_pct"]):.1f}" cy="{my(c["ipr"]):.1f}" r="3.4" fill="{col}" fill-opacity="0.78" stroke="#ffffff" stroke-width="0.6"/>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" x="{ax0+aw/2}" y="{ay0+ah+36}" text-anchor="middle">ART Coverage Among PLHIV (%)</text>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Incidence-to-Prevalence Ratio (IPR)</text>')

    # Panel B: Stratified Median IPR & % Achieving IPR < 0.03
    bx0, by0, bw, bh = 550, 82, 400, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Median IPR &amp; Transition Share by ART Stratum</text>')

    def by(ipr: float) -> float:
        return by0 + bh - (ipr / 0.11) * bh

    for iv in [0.0, 0.02, 0.04, 0.06, 0.08, 0.10]:
        y = by(iv)
        out.append(f'  <line class="grid" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">{iv:.2f}</text>')
    out.append(f'  <line x1="{bx0}" y1="{by(0.03):.1f}" x2="{bx0+bw}" y2="{by(0.03):.1f}" stroke="#0f766e" stroke-width="1.6" stroke-dasharray="4,3"/>')

    s_bars = [
        ("ART < 50%", strata["art_lt_50"], "#dc2626"),
        ("ART 50–75%", strata["art_50_to_75"], "#d97706"),
        ("ART ≥ 75%", strata["art_ge_75"], "#0f766e"),
    ]
    gw = bw / 3.0
    bw_bar = 70
    for i, (lbl, st, col) in enumerate(s_bars):
        cx = bx0 + (i + 0.5) * gw
        yt = by(st["median_ipr"])
        out.append(f'  <rect x="{cx-bw_bar/2:.1f}" y="{yt:.1f}" width="{bw_bar}" height="{by0+bh-yt:.1f}" fill="{col}" fill-opacity="0.88" rx="3"/>')
        out.append(f'  <text class="annot" x="{cx:.1f}" y="{yt-16:.1f}" text-anchor="middle" fill="{col}">IPR = {st["median_ipr"]:.4f}</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{yt-4:.1f}" text-anchor="middle">&lt;0.03: {st["n_below_003"]}/{st["n"]} ({st["pct_below_003"]}%)</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{by0+bh+16}" text-anchor="middle">{escape(lbl)} (n={st["n"]})</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" transform="rotate(-90 500 {by0+bh/2})" x="500" y="{by0+bh/2}" text-anchor="middle">Median Incidence-to-Prevalence Ratio</text>')

    out.append("</svg>")
    (FIG_DIR / "fig2_unaids_art_vs_ipr_transition.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig3(data: dict) -> None:
    w, h = 980, 450
    out = svg_header(w, h, "Figure 3: Generalized vs Concentrated Epidemics under ART Scale-Up")
    out.append('  <text class="title" x="24" y="28">Figure 3. 2010–2024 ART Scale-Up (≥ +20 pp, n = 124): Generalized vs. Concentrated Epidemics</text>')
    out.append('  <text class="subtitle" x="24" y="46">Generalized epidemics declined 95.5% (median −68.0%); concentrated high-variance networks resisted aggregate ART (+4.0% median)</text>')

    t2 = data["test2_paired_art_scaleup_stratified"]
    bt = t2["by_epidemic_type"]

    # Panel A: Median Incidence Change by Epidemic Type
    ax0, ay0, aw, ah = 72, 82, 395, 305
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Median Incidence Change by 2010 Epidemic Type</text>')

    def my(pct: float) -> float:
        return ay0 + ah - ((pct + 85.0) / 110.0) * ah

    y0 = my(0.0)
    for pv in [-80, -60, -40, -20, 0, 20]:
        y = my(pv)
        cls = "axis" if pv == 0 else "grid"
        out.append(f'  <line class="{cls}" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{pv:+d}%</text>')

    ep_bars = [
        ("Generalized\n(≥1% prev)", bt["generalized_ge_1pct"], "#0f766e"),
        ("Intermediate\n(0.2–1%)", bt["intermediate_0.2_to_1pct"], "#2563eb"),
        ("Concentrated\n(<0.2% prev)", bt["concentrated_lt_0.2pct"], "#dc2626"),
    ]
    gw = aw / 3.0
    bw_bar = 72
    for i, (lbl, st, col) in enumerate(ep_bars):
        cx = ax0 + (i + 0.5) * gw
        val = st["median_inc_pct_change"]
        yt = min(y0, my(val))
        bh_bar = abs(my(val) - y0)
        out.append(f'  <rect x="{cx-bw_bar/2:.1f}" y="{yt:.1f}" width="{bw_bar}" height="{max(3.0, bh_bar):.1f}" fill="{col}" fill-opacity="0.88" rx="3"/>')
        ty = my(val) + 15 if val < 0 else my(val) - 8
        out.append(f'  <text class="annot" x="{cx:.1f}" y="{ty:.1f}" text-anchor="middle" fill="{col}">{val:+.1f}%</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{(ty+12 if val<0 else ty-12):.1f}" text-anchor="middle">{st["n_declined"]}/{st["n"]} dec ({st["pct_declined"]}%)</text>')
        l1, l2 = lbl.split("\n")
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{ay0+ah+15}" text-anchor="middle">{escape(l1)}</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{ay0+ah+27}" text-anchor="middle">{escape(l2)}</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Median HIV Incidence Change (2010→Latest)</text>')

    # Panel B: Top 6 Generalized Declines vs 2 Generalized Exceptions & 4 Top Concentrated Exceptions
    bx0, by0, bw, bh = 550, 82, 405, 305
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Flagship Generalized Declines vs. Increasing Exceptions</text>')

    top_dec = t2["top_generalized_declines"][:6]
    gen_exc = [x for x in t2["all_pairs"] if x["epidemic_type"] == "generalized_ge_1pct" and x["inc_pct_change"] >= 0]
    conc_exc = [x for x in t2["top_increasing_exceptions"] if x["country"] in {"Philippines", "Madagascar", "Maldives", "Iraq"}][:4]
    rows = top_dec + gen_exc + conc_exc

    def bx(pct: float) -> float:
        left = bx0 + 112
        span = bw - 126
        clamped = max(-100.0, min(450.0, pct))
        return left + ((clamped + 100.0) / 550.0) * span

    xz = bx(0.0)
    out.append(f'  <line class="axis" x1="{xz:.1f}" y1="{by0}" x2="{xz:.1f}" y2="{by0+bh}"/>')
    for tick in [-100, 0, 200, 400]:
        tx = bx(tick)
        out.append(f'  <line class="grid" x1="{tx:.1f}" y1="{by0}" x2="{tx:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{tx:.1f}" y="{by0+bh+16}" text-anchor="middle">{tick:+d}%</text>')

    rh = bh / len(rows)
    for i, item in enumerate(rows):
        cy = by0 + (i + 0.5) * rh
        val = item["inc_pct_change"]
        col = "#0f766e" if val < 0 else ("#d97706" if item["epidemic_type"] == "generalized_ge_1pct" else "#dc2626")
        x1 = min(xz, bx(val))
        blen = abs(bx(val) - xz)
        out.append(f'  <rect x="{x1:.1f}" y="{cy-7.5:.1f}" width="{max(2.0, blen):.1f}" height="15" fill="{col}" fill-opacity="0.86" rx="2"/>')
        nm = item["country"].replace("Papua New Guinea", "Papua N.G.")
        out.append(f'  <text class="tick" x="{bx0+106}" y="{cy+3.5:.1f}" text-anchor="end">{escape(nm)}</text>')
        lbl_x = bx(val) + 4 if val >= 0 else xz + 4
        out.append(f'  <text class="tick" x="{lbl_x:.1f}" y="{cy+3.5:.1f}" fill="{col}" font-weight="600">{val:+.1f}%</text>')

    out.append(f'  <text class="label" x="{bx0+112+(bw-126)/2:.1f}" y="{by0+bh+36}" text-anchor="middle">HIV Incidence Change (%) During ≥+20 pp ART Scale-Up</text>')
    out.append("</svg>")
    (FIG_DIR / "fig3_art_scaleup_generalized_vs_concentrated.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig4(data: dict) -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 4: Anderson-May Core-Group Amplification & African TasP Trajectories")
    out.append('  <text class="title" x="24" y="28">Figure 4. Core-Group Network Inflation (Part IV) &amp; 2000–2024 African TasP Incidence Collapse</text>')
    out.append('  <text class="subtitle" x="24" y="46">Partner-rate variance CV² inflates V_crit past 95–95–95 (Panel A); synchronized ART scale-up drove 76–94% incidence drops across Southern/Eastern Africa (Panel B)</text>')

    # Panel A: V_crit(CV^2) for R0_hom = 2.0 + 95-95-95 ceiling line (85.74%)
    ax0, ay0, aw, ah = 70, 82, 395, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Core-Group Variance CV² vs. Required V_crit (R₀_hom=2)</text>')

    def mx(cv2: float) -> float:
        return ax0 + (cv2 / 5.0) * aw

    def my(vp: float) -> float:
        return ay0 + ah - ((vp - 45.0) / 55.0) * ah

    for vp in [50, 60, 70, 80, 90, 100]:
        y = my(vp)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{vp}%</text>')
    for cv in [0, 1, 2, 3, 4, 5]:
        x = mx(cv)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{ay0}" x2="{x:.1f}" y2="{ay0+ah}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{ay0+ah+16}" text-anchor="middle">{cv}</text>')

    # 95-95-95 ceiling line at 85.74%
    out.append(f'  <line x1="{ax0}" y1="{my(85.74):.1f}" x2="{ax0+aw}" y2="{my(85.74):.1f}" stroke="#2563eb" stroke-width="2" stroke-dasharray="5,3"/>')
    out.append(f'  <text class="annot" x="{ax0+8}" y="{my(85.74)-5:.1f}" fill="#1d4ed8">UNAIDS 95–95–95 Ceiling (85.74%)</text>')

    pts = [(mx(i * 0.05), my(100.0 * (1.0 - 1.0 / (2.0 * (1.0 + i * 0.05))))) for i in range(101)]
    out.append(polyline(pts, "#dc2626", 2.8))

    # Witness 4 point at CV^2=3 (V_crit = 87.5%)
    out.append(f'  <circle cx="{mx(3.0):.1f}" cy="{my(87.5):.1f}" r="4.8" fill="#dc2626" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{mx(3.0)-6:.1f}" y="{my(87.5)+18:.1f}" text-anchor="middle" fill="#b91c1c">W4 (CV²=3): V_crit = 87.5% &gt; 95–95–95</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" x="{ax0+aw/2}" y="{ay0+ah+36}" text-anchor="middle">Partner-Rate Squared Coefficient of Variation CV² = σ²/μ²</text>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Required Viral Suppression V_crit (%)</text>')

    # Panel B: 2000-2024 African HIV Incidence Collapse trajectories
    bx0, by0, bw, bh = 545, 82, 405, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Flagship African HIV Incidence Trajectories (2000–2024)</text>')

    trajs = data["test3_flagship_african_trajectories"]
    palette = [
        ("Eswatini", "#dc2626"),
        ("Botswana", "#2563eb"),
        ("South Africa", "#7c3aed"),
        ("Zimbabwe", "#0f766e"),
        ("Malawi", "#d97706"),
        ("Kenya", "#475569"),
    ]

    def bx(yr: int) -> float:
        return bx0 + ((yr - 2000.0) / 24.0) * bw

    def by(inc: float) -> float:
        return by0 + bh - (min(46.0, inc) / 46.0) * bh

    for iv in [0, 10, 20, 30, 40]:
        y = by(iv)
        out.append(f'  <line class="grid" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">{iv}</text>')
    for yr in [2000, 2006, 2012, 2018, 2024]:
        x = bx(yr)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{by0+bh+16}" text-anchor="middle">{yr}</text>')

    for nm, col in palette:
        pts_t = trajs.get(nm, [])
        if pts_t:
            out.append(polyline([(bx(p["year"]), by(p["inc_per_1k"])) for p in pts_t], col, 2.3))

    out.append(f'  <rect x="{bx0+228}" y="{by0+12}" width="166" height="106" fill="#ffffff" fill-opacity="0.93" stroke="#cbd5e1" rx="4"/>')
    for idx, (nm, col) in enumerate(palette):
        yy = by0 + 26 + idx * 16
        pts_t = trajs.get(nm, [])
        art_end = int(round(pts_t[-1]["art_pct"])) if pts_t else 0
        out.append(f'  <line x1="{bx0+236}" y1="{yy}" x2="{bx0+256}" y2="{yy}" stroke="{col}" stroke-width="2.4"/>')
        out.append(f'  <text class="legend" x="{bx0+262}" y="{yy+3.5}">{escape(nm)} (ART {art_end}%)</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" x="{bx0+bw/2}" y="{by0+bh+36}" text-anchor="middle">Year</text>')
    out.append(f'  <text class="label" transform="rotate(-90 498 {by0+bh/2})" x="498" y="{by0+bh/2}" text-anchor="middle">HIV Incidence (per 1,000, ages 15–49)</text>')

    out.append("</svg>")
    (FIG_DIR / "fig4_core_group_network_and_africa_trajectories.svg").write_text("\n".join(out), encoding="utf-8")


def main() -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    build_fig1()
    build_fig2(data)
    build_fig3(data)
    build_fig4(data)
    for p in sorted(FIG_DIR.glob("*.svg")):
        print(f"WROTE {p.name} ({p.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
