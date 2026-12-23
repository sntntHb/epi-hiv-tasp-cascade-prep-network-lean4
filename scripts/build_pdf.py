#!/usr/bin/env python3
"""
Build a self-contained print-ready HTML manuscript with embedded vector SVGs
for headless Chrome PDF export (paper/manuscript.pdf).
"""

from __future__ import annotations
from pathlib import Path
import base64

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
FIG_DIR = ROOT / "figures"


def embed_svg(name: str) -> str:
    raw = (FIG_DIR / name).read_bytes()
    b64 = base64.b64encode(raw).decode("ascii")
    return f"data:image/svg+xml;base64,{b64}"


def main() -> int:
    fig1 = embed_svg("fig1_cascade_bottleneck_and_acute_barrier.svg")
    fig2 = embed_svg("fig2_unaids_art_vs_ipr_transition.svg")
    fig3 = embed_svg("fig3_art_scaleup_generalized_vs_concentrated.svg")
    fig4 = embed_svg("fig4_core_group_network_and_africa_trajectories.svg")

    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>HIV Treatment-as-Prevention (TasP), UNAIDS 95-95-95 Cascade, PrEP Synergy, and Core-Group Network Amplification</title>
<style>
  @page {{ size: A4; margin: 18mm 17mm 18mm 17mm; }}
  body {{ font-family: 'Georgia', 'Times New Roman', serif; color: #0f172a; line-height: 1.5; font-size: 10.4pt; margin: 0; }}
  h1 {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 16.5pt; line-height: 1.25; margin: 0 0 6pt 0; color: #0f172a; }}
  .subtitle {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 10.8pt; color: #334155; margin-bottom: 10pt; font-weight: 600; }}
  .meta {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.9pt; color: #475569; border-bottom: 1.5px solid #cbd5e1; padding-bottom: 8pt; margin-bottom: 12pt; }}
  h2 {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 12.2pt; color: #1e3a8a; border-bottom: 1px solid #e2e8f0; padding-bottom: 3pt; margin-top: 14pt; margin-bottom: 7pt; page-break-after: avoid; }}
  h3 {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 10.6pt; color: #0f172a; margin-top: 9pt; margin-bottom: 4pt; page-break-after: avoid; }}
  p {{ margin: 0 0 7pt 0; text-align: justify; }}
  .abstract {{ background: #f8fafc; border-left: 3.5px solid #1d4ed8; padding: 9pt 11pt; margin: 10pt 0 12pt 0; font-size: 9.7pt; }}
  table {{ width: 100%; border-collapse: collapse; margin: 8pt 0 10pt 0; font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.7pt; }}
  th, td {{ border: 1px solid #cbd5e1; padding: 4.5pt 6pt; text-align: left; }}
  th {{ background: #f1f5f9; font-weight: 700; color: #0f172a; }}
  figure {{ margin: 10pt 0 12pt 0; page-break-inside: avoid; text-align: center; }}
  figure img {{ width: 100%; height: auto; border: 1px solid #e2e8f0; border-radius: 4px; }}
  figcaption {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.4pt; color: #475569; margin-top: 4pt; text-align: left; }}
  code {{ font-family: 'Consolas', 'Courier New', monospace; font-size: 8.6pt; background: #f1f5f9; padding: 1pt 3pt; border-radius: 2px; }}
  ul {{ margin: 4pt 0 8pt 16pt; padding: 0; }}
  li {{ margin-bottom: 3.5pt; }}
  .callout {{ background: #fff7ed; border-left: 3.5px solid #ea580c; padding: 8pt 10pt; margin: 9pt 0; font-size: 9.5pt; }}
</style>
</head>
<body>
<h1>HIV Treatment-as-Prevention (TasP), UNAIDS 95–95–95 Cascade Bottlenecks, Acute-Phase Barriers, PrEP Synergy, and Core-Group Network Amplification</h1>
<div class="subtitle">Lean 4 Formalization and 2010–2024 Global UNAIDS/WHO Open-Data Validation</div>
<div class="meta">
  <strong>Author:</strong> Keito Takeyama &nbsp;|&nbsp;
  <strong>Date:</strong> December 24, 2026 &nbsp;|&nbsp;
  <strong>Lean 4.36.0:</strong> 1,733 lines · 170 theorems/lemmas · 512 audited declarations · 0 non-standard axioms<br/>
  <strong>Repository:</strong> https://github.com/sntntHb/epi-hiv-tasp-cascade-prep-network-lean4 (Release v1.0.0)
</div>

<div class="abstract">
  <strong>Abstract.</strong> We present a standalone, machine-checked Lean 4.36.0 formalization (<code>HivTaspCascadePrepNetwork.lean</code>, 1,733 lines, 170 theorems and lemmas, zero external imports beyond <code>Init</code>, zero non-standard axioms across 512 audited declarations) of four structural pillars of HIV mathematical epidemiology over a custom ordered-field class (<code>HivEpidemicField</code>) instantiated on an exact rational quotient field (<code>RatQ</code>): (1) UNAIDS 3-stage care cascade thresholds, exact 95–95–95 ceiling (6859/8000 = 85.7375%), and weakest-stage bottleneck priority; (2) the acute-phase elimination barrier (R<sub>a</sub> &ge; 1) and chronic threshold inflation; (3) multiplicative TasP + PrEP combination dominance and acute-barrier rescue; and (4) Anderson–May core-group variance inflation and targeted core-group super-efficiency. Confronting these theorems with live 1990–2024 UNAIDS/World Bank/OWID HIV datasets (n = 136 countries for IPR; n = 124 paired 2010&rarr;latest ART scale-ups &ge; +20 pp), median IPR falls 63% across ART strata (0.0917 &rarr; 0.0617 &rarr; 0.0340), while 42/44 (95.5%) generalized epidemics declined (median &minus;68.0%) versus only 21/46 (45.7%) concentrated epidemics (median +4.0%).
</div>

<h2>1. Formal Verification Architecture (Lean 4.36.0)</h2>
<p><code>HivTaspCascadePrepNetwork.lean</code> is standalone (<code>Init</code>-only) with a verified polynomial normalizer (<code>poly_eq_of_norm</code>) and exact rational quotient field (<code>RatQ</code>) certifying five concrete witnesses. Independent verification in <code>verify_all.py</code> confirms all 5 witnesses and 10,000 exact <code>fractions.Fraction</code> randomized trials.</p>

<table>
  <thead><tr><th>Formalization Metric</th><th>Verified Result</th><th>Audit Status</th></tr></thead>
  <tbody>
    <tr><td>Toolchain &amp; Dependencies</td><td>Lean 4.36.0 (<code>Init</code>-only, 0 external imports)</td><td>Pass</td></tr>
    <tr><td>Source Size &amp; Declarations</td><td>1,733 lines · 170 theorems/lemmas · 45 defs/structures · 11 instances</td><td>Pass</td></tr>
    <tr><td>Axiom Hygiene (<code>Audit.lean</code>)</td><td>512 audited declarations · 0 non-standard axioms</td><td>Pass (<code>BAD_AXIOMS=0</code>)</td></tr>
    <tr><td>Forbidden Tokens</td><td>0 occurrences of <code>sorry</code>, <code>admit</code>, <code>axiom</code>, <code>unsafe</code>, <code>partial</code></td><td>Pass</td></tr>
  </tbody>
</table>

<h2>2. Machine-Checked Theorems (Parts I–IV)</h2>
<p><strong>Parts I–III:</strong> Theorems <code>tasp_elimination_iff</code>, <code>cascade_bottleneck_priority_iff</code>, <code>acute_phase_elimination_impossible</code>, <code>acute_phase_raises_threshold</code>, <code>tasp_prep_strictly_dominates_single</code>, and <code>prep_rescues_acute_barrier</code> prove the exact cascade threshold, weakest-stage allocation priority, acute-phase irreducibility when R<sub>a</sub> &ge; 1, and multiplicative PrEP rescue.</p>

<figure>
  <img src="{fig1}" alt="Figure 1: Cascade Ceilings and Acute-Phase Barrier"/>
  <figcaption><strong>Figure 1.</strong> UNAIDS multiplicative cascade ceilings and bottleneck priority (Panel A), paired with acute-phase threshold inflation and PrEP rescue of the R<sub>a</sub> &ge; 1 barrier (Panel B).</figcaption>
</figure>

<p><strong>Part IV:</strong> Theorems <code>core_group_raises_vcrit</code> and <code>targeted_core_beats_noncore_and_uniform</code> prove that partner-rate variance CV&sup2; = &sigma;&sup2;/&mu;&sup2; strictly inflates V<sub>crit</sub> (exceeding even 95–95–95 when CV&sup2; = 3 at R<sub>0,hom</sub> = 2, Witness 4) and that targeting core groups strictly beats uniform and non-core allocation.</p>

<figure>
  <img src="{fig4}" alt="Figure 4: Core-Group Inflation and African Trajectories"/>
  <figcaption><strong>Figure 4.</strong> Anderson–May variance inflation of V<sub>crit</sub> past 95–95–95 (Panel A) and 2000–2024 HIV incidence collapses under ART scale-up across six high-burden African nations (Panel B).</figcaption>
</figure>

<h2>3. Empirical Open-Data Validation (2000–2024 UNAIDS / WHO / OWID)</h2>
<p><code>scripts/validate_open_data.py</code> streamed live HIV incidence (5,298 rows, SHA-256 <code>420c6f964402431c...</code>), ART coverage (3,647 rows, SHA-256 <code>579db53ecebd69f2...</code>), and prevalence (5,514 rows, SHA-256 <code>ea8a5377918cda84...</code>) CSVs in memory.</p>

<table>
  <thead><tr><th>Empirical Test (UNAIDS / WHO / OWID)</th><th>Sample</th><th>Key Observed Metric</th></tr></thead>
  <tbody>
    <tr><td>Latest IPR — ART &lt; 50%</td><td>n = 21</td><td>Median IPR <strong>0.0917</strong> · 0/21 (0.0%) &lt; 0.03</td></tr>
    <tr><td>Latest IPR — ART 50–75%</td><td>n = 54</td><td>Median IPR <strong>0.0617</strong> · 3/54 (5.6%) &lt; 0.03</td></tr>
    <tr><td>Latest IPR — ART &ge; 75%</td><td>n = 61</td><td>Median IPR <strong>0.0340</strong> · 26/61 (42.6%) &lt; 0.03</td></tr>
    <tr><td>2010&rarr;Latest ART &ge;+20 pp (Generalized &ge;1%)</td><td>n = 44</td><td><strong>42/44 (95.5%)</strong> declined · median <strong>&minus;68.0%</strong></td></tr>
    <tr><td>2010&rarr;Latest ART &ge;+20 pp (Concentrated &lt;0.2%)</td><td>n = 46</td><td>21/46 (45.7%) declined · median <strong>+4.0%</strong> (25/46 rose/flat)</td></tr>
  </tbody>
</table>

<figure>
  <img src="{fig2}" alt="Figure 2: ART Coverage vs IPR"/>
  <figcaption><strong>Figure 2.</strong> Latest-year ART coverage vs. UNAIDS Incidence-to-Prevalence Ratio across n = 136 countries (Panel A) and stratified median IPR with share below 0.03 (Panel B).</figcaption>
</figure>

<figure>
  <img src="{fig3}" alt="Figure 3: Generalized vs Concentrated Epidemics"/>
  <figcaption><strong>Figure 3.</strong> 2010–2024 ART scale-up (&ge;+20 pp, n = 124) stratified by 2010 baseline prevalence (Panel A), contrasting flagship generalized declines against generalized and concentrated exceptions (Panel B).</figcaption>
</figure>

<h2>4. Scope, Empirical Exceptions &amp; Limitations</h2>
<div class="callout">
  <strong>Scientific Scope Note:</strong> Machine-checked Lean 4 theorems verify deductive properties of the cascade, acute-phase, PrEP, and Anderson–May models. They do <em>not</em> constitute a "Formal Resolution" of real-world HIV elimination.
</div>
<ul>
  <li><strong>Empirical Exceptions:</strong> Only 2/44 generalized epidemics rose despite &ge;+20 pp ART expansion (<strong>Guyana</strong> +12.6%, <strong>Papua New Guinea</strong> +40.0%), whereas 25/46 concentrated epidemics rose or remained flat (including <strong>Philippines</strong> +425.7%, <strong>Iraq</strong>, <strong>Saudi Arabia</strong>, <strong>UAE</strong>, <strong>Maldives</strong>, and intermediate-burden <strong>Madagascar</strong> +165.8%), reflecting high-variance key-population networks, late diagnosis, and surveillance changes.</li>
  <li><strong>Model Idealizations:</strong> National ART coverage aggregates diagnosis and linkage without separating viral suppression; real sexual networks exhibit assortative mixing, concurrency, and age-disparate partnerships beyond a single variance parameter.</li>
</ul>

<h2>References</h2>
<p style="font-size: 8.9pt; line-height: 1.4;">
[1] Anderson, R. M., &amp; May, R. M. (1988). Epidemiological parameters of HIV transmission. <em>Nature</em>, 333, 514–519.<br/>
[2] Hollingsworth, T. D., Anderson, R. M., &amp; Fraser, C. (2008). HIV-1 transmission, by stage of infection. <em>J. Infect. Dis.</em>, 198(5), 687–693.<br/>
[3] Granich, R. M. et al. (2009). Universal voluntary HIV testing with immediate antiretroviral therapy. <em>The Lancet</em>, 373, 48–57.<br/>
[4] Cohen, M. S. et al. (2011). Prevention of HIV-1 infection with early antiretroviral therapy. <em>NEJM</em>, 365(6), 493–505.<br/>
[5] UNAIDS (2024). <em>Global AIDS Update 2024</em> (via World Bank WDI &amp; Our World in Data).
</p>
</body>
</html>
"""
    out_html = PAPER_DIR / "manuscript_print.html"
    out_html.write_text(doc, encoding="utf-8")
    print(f"WROTE {out_html} ({out_html.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
