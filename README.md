# HIV Treatment-as-Prevention (TasP), UNAIDS 95–95–95 Cascade, PrEP Synergy & Core-Group Network Amplification

[![Verify Lean 4](https://github.com/sntntHb/epi-hiv-tasp-cascade-prep-network-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/epi-hiv-tasp-cascade-prep-network-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25575149.svg)](https://doi.org/10.5281/zenodo.25575149)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

A standalone, zero-dependency **Lean 4.36.0** formalization of four foundational structural theorems in HIV mathematical epidemiology, paired with live open-data validation against **1990–2024 UNAIDS / WHO / World Bank / Our World in Data** global HIV surveillance datasets.

> **Scientific Scope Note:** Lean 4 certifies that Parts I–IV follow deductively from the algebraic assumptions of the multiplicative cascade, acute/chronic split, TasP+PrEP, and Anderson–May network models. Formal verification does *not* constitute a "Formal Resolution" of real-world HIV elimination; empirical agreement and all exceptions are reported transparently.

## Highlights

- **Standalone Lean 4.36.0 Formalization** (`HivTaspCascadePrepNetwork.lean`):
  - **1,733 lines**, **170 theorems/lemmas**, **45 definitions/structures/classes/inductives**, **11 instances**
  - **Zero external imports** (`Init`-only), **512 audited declarations**, **0 non-standard axioms** (`[propext, Classical.choice, Quot.sound]` only), **0** `sorry`/`admit`/`axiom`/`unsafe`/`partial`
  - Custom ordered-field abstraction `HivEpidemicField` + kernel-reflected polynomial normalizer (`poly_eq_of_norm`) + exact rational quotient field `RatQ`
- **Four Machine-Checked Theorem Families:**
  1. **Part I (`tasp_elimination_iff`, `cascade_bottleneck_priority_iff`):** Multiplicative 3-stage cascade threshold $V = p_1 p_2 p_3 > (R_0 - 1)/(\epsilon R_0)$, exact 95–95–95 ceiling $6859/8000 = 85.7375\%$, and weakest-stage bottleneck allocation priority.
  2. **Part II (`acute_phase_elimination_impossible`, `acute_phase_raises_threshold`):** Acute-phase irreducibility whenever $R_a \ge 1$ and strict threshold inflation $V_{\text{crit}}^{\text{split}} > V_{\text{crit}}^{\text{hom}}$.
  3. **Part III (`tasp_prep_strictly_dominates_single`, `prep_rescues_acute_barrier`):** Multiplicative TasP+PrEP dominance, exact inclusion-exclusion decomposition, and PrEP rescue of $R_a \ge 1$ acute barriers.
  4. **Part IV (`core_group_raises_vcrit`, `targeted_core_beats_noncore_and_uniform`):** Anderson–May partner-rate variance inflation $R_0^{\text{het}} = R_0^{\text{hom}}(1 + \sigma^2/\mu^2)$ and strict super-efficiency of targeting high-activity core groups ($M_{\text{core}} < M_{\text{uniform}} < M_{\text{noncore}}$).
  5. **Part V:** Five kernel-decided `RatQ` witnesses cross-checked by `verify_all.py` across 10,000 exact `fractions.Fraction` randomized trials.
- **2000–2024 UNAIDS/WHO/OWID Open-Data Validation (`data/validation_results.json`):**
  - **Latest-Year IPR Across ART Strata ($n=136$):** Median IPR falls 63% (`0.0917` for ART `<50%` [`0/21 < 0.03`] → `0.0617` for `50–75%` [`3/54 < 0.03`] → `0.0340` for `≥75%` [`26/61 < 0.03`]).
  - **2010→Latest ART Scale-Up ($\ge +20$ pp, $n=124$) Generalized vs. Concentrated Bifurcation:** **42/44 (95.5%)** generalized epidemics ($\ge 1\%$ prevalence) declined (median **`−68.0%`**; 2 exceptions: Guyana `+12.6%`, Papua New Guinea `+40.0%`), whereas **25/46 (54.3%)** concentrated epidemics ($< 0.2\%$ prevalence) increased or remained flat (median **`+4.0%`**).

## Quick Verification

```bash
lean HivTaspCascadePrepNetwork.lean
python verify_all.py
python scripts/generate_figures.py
```

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25575149`](https://doi.org/10.5281/zenodo.25575149)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25575148`](https://doi.org/10.5281/zenodo.25575148)
