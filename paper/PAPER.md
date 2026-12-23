# HIV Treatment-as-Prevention (TasP), UNAIDS 95–95–95 Cascade Bottlenecks, Acute-Phase Barriers, PrEP Synergy, and Core-Group Network Amplification

**Lean 4 Formalization and 2010–2024 Global UNAIDS/WHO Open-Data Validation**

**Author:** Keito Takeyama  
**Date:** December 24, 2026  
**Formal Verification:** Lean 4.36.0 (`Init`-only, zero external imports, 1,733 lines, 170 theorems/lemmas, 512 audited declarations, 0 non-standard axioms)  
**Repository:** [https://github.com/sntntHb/epi-hiv-tasp-cascade-prep-network-lean4](https://github.com/sntntHb/epi-hiv-tasp-cascade-prep-network-lean4)

---

## Abstract

Global HIV elimination strategies rest on Treatment-as-Prevention (TasP), the UNAIDS 95–95–95 care cascade, Undetectable=Untransmittable (U=U), and Pre-Exposure Prophylaxis (PrEP). Yet global incidence trajectories reveal a stark divergence: generalized epidemics in Southern and Eastern Africa have plummeted by 76–94% under ART scale-up, whereas many concentrated epidemics have risen despite expanding ART coverage. We present a standalone, machine-checked Lean 4.36.0 formalization (`HivTaspCascadePrepNetwork.lean`, 1,733 lines, 170 theorems and lemmas, zero external imports beyond `Init`, zero non-standard axioms across 512 audited declarations) of four core structural theorems over a custom ordered-field class (`HivEpidemicField`), instantiated on an exact rational quotient field (`RatQ`):

1. **UNAIDS 3-Stage Care Cascade & Bottleneck Priority (`tasp_elimination_iff`, `cascade_bottleneck_priority_iff`):** Multiplicative suppression $V = p_1 p_2 p_3$ achieves $R_{\text{eff}} < 1 \iff V > (R_0 - 1)/(\epsilon R_0)$, is strictly bounded above by every stage, caps 95–95–95 at exactly $6859/8000 = 85.7375\%$ (eliminating $R_0 < 7.0114$ under U=U), and gains strictly more from boosting the weakest stage by $+\delta$ than boosting any stronger stage.
2. **Acute-Phase Transmission Barrier (`acute_phase_elimination_impossible`, `acute_phase_raises_threshold`):** Splitting $R_0 = R_a + R_c$ proves that chronic-only TasP cannot eliminate HIV whenever $R_a \ge 1$, and strictly inflates the suppression threshold $V_{\text{crit}}^{\text{split}} > V_{\text{crit}}^{\text{hom}}$ whenever $R_a > 0$.
3. **TasP + PrEP Multiplicative Combination Prevention (`tasp_prep_strictly_dominates_single`, `prep_rescues_acute_barrier`):** Combining TasP and PrEP strictly dominates either intervention alone and restores elimination even when $R_a \ge 1$ blocks chronic-only TasP.
4. **Anderson–May Core-Group Amplification & Targeted Super-Efficiency (`core_group_raises_vcrit`, `targeted_core_beats_noncore_and_uniform`):** Partner-rate variance $\sigma^2 > 0$ strictly inflates $R_0^{\text{het}} = R_0^{\text{hom}}(1 + \sigma^2/\mu^2)$ and $V_{\text{crit}}$, while targeting a fixed intervention budget $\delta$ to the high-activity core strictly outperforms uniform and non-core allocation.

We confront these predictions with live 1990–2024 UNAIDS / World Bank / Our World in Data HIV incidence, ART coverage, and prevalence datasets ($n = 136$ countries for latest-year IPR; $n = 124$ paired 2010→latest ART scale-ups $\ge +20$ pp). Empirically, median Incidence-to-Prevalence Ratio (IPR) drops **63%** across ART strata (`0.0917` for ART `<50%` [$0/21 < 0.03$], `0.0617` for `50–75%` [$3/54 < 0.03$], `0.0340` for `≥75%` [$26/61 < 0.03$]), yet **57.4%** of high-ART countries remain above the UNAIDS `0.03` transition benchmark. Crucially, stratifying 2010→latest ART scale-ups by 2010 prevalence reveals the exact core-group bifurcation: **42/44 (95.5%)** generalized epidemics ($\ge 1\%$ prevalence) declined (median **$-68.0\%$**), whereas **25/46 (54.3%)** concentrated epidemics ($< 0.2\%$ prevalence) increased or remained flat (median **$+4.0\%$**).

---

## 1. Introduction & Scientific Positioning

HIV elimination differs structurally from short-generation respiratory epidemics because antiretroviral therapy (ART) converts an untreatable chronic infection into a durably non-infectious state (Undetectable=Untransmittable, U=U), while untreated acute infection and extreme sexual-network degree heterogeneity create persistent pockets of transmission. Four classical theoretical insights—Granich et al. (2009) on universal test-and-treat cascades, Hollingsworth–Anderson–Fraser (2008) on acute-phase transmission, multiplicative TasP+PrEP combination prevention, and Anderson–May (1988) on sexual-network variance $c_{\text{eff}} = \mu + \sigma^2/\mu$—explain why identical national ART expansions yield dramatically different epidemic outcomes across generalized versus concentrated epidemics.

We formalize all four pillars in standalone Lean 4.36.0 and evaluate their macroscopic predictions against 2000–2024 UNAIDS/WHO/OWID open data, explicitly separating machine-checked deductive theorems from empirical surveillance observations and documenting all exceptions transparently.

---

## 2. Formal Mathematical Architecture (`HivTaspCascadePrepNetwork.lean`)

| Metric | Verified Value |
| :--- | :--- |
| Lean Toolchain | `leanprover/lean4:v4.36.0` |
| External Imports | `0` (`Init`-only) |
| Lines of Lean Code | `1,733` |
| Theorems & Lemmas | `170` |
| Definitions / Structures / Classes / Inductives | `45` |
| Typeclass Instances | `11` |
| Audited Declarations (`Audit.lean`) | `512` |
| Non-Standard Axioms | `0` (`[propext, Classical.choice, Quot.sound]` only) |
| Forbidden Tokens (`sorry`, `admit`, `axiom`, `unsafe`, `partial`) | `0` |

### 2.1 Part I — UNAIDS 3-Stage Cascade & Bottleneck Priority
For diagnosis $p_1$, ART linkage $p_2$, and viral suppression $p_3$, net suppression is $V = p_1 p_2 p_3$ and $R_{\text{eff}} = R_0(1 - \epsilon V)$. We prove:
- `tasp_elimination_iff`: $R_{\text{eff}} < 1 \iff (R_0 - 1)/(\epsilon R_0) < p_1 p_2 p_3$.
- `cascade_weakest_link_bound`: $p_1 p_2 p_3 < \min(p_1, p_2, p_3)$ on $(0,1)^3$.
- `cascade_bottleneck_priority_iff`: $(p_1 + \delta) p_2 p_3 > p_1 (p_2 + \delta) p_3 \iff p_1 < p_2$.
- Witness 1 certifies the exact 95–95–95 ceiling $V = 6859/8000 = 85.7375\%$, eliminating $R_0 = 7$ under U=U while failing at $R_0 = 8$.

### 2.2 Part II — Acute-Phase Barrier & Threshold Inflation
For $R_{\text{eff}}^{\text{split}} = R_a + R_c (1 - \epsilon V)$, we prove:
- `acute_phase_elimination_impossible`: $R_a \ge 1 \land \epsilon V \le 1 \implies R_{\text{eff}}^{\text{split}} \ge 1$ (strictly $> 1$ if $\epsilon V < 1$).
- `acute_phase_raises_threshold`: $V_{\text{crit}}^{\text{hom}}(R_a + R_c) < V_{\text{crit}}^{\text{split}}(R_a, R_c)$ for all $R_a, R_c, \epsilon > 0$ with $R_a + R_c > 1$.

### 2.3 Part III — TasP + PrEP Combination Prevention & Acute-Barrier Rescue
For $R_{\text{comb}} = R_0 (1 - \epsilon V)(1 - \phi u)$ and $R_{\text{comb}}^{\text{split}} = (R_a + R_c(1 - \epsilon V))(1 - \phi u)$, we prove `tasp_prep_exact_decomposition`, `tasp_prep_strictly_dominates_single`, and `prep_rescues_acute_barrier` (showing PrEP with $R_a(1-\phi u) < 1$ breaks an otherwise irreducible $R_a \ge 1$ barrier).

![Figure 1: UNAIDS Cascade Ceilings, Acute-Phase Inflation, and PrEP Rescue](../figures/fig1_cascade_bottleneck_and_acute_barrier.svg)

### 2.4 Part IV — Anderson–May Core-Group Amplification & Targeted Allocation
For $R_0^{\text{het}} = R_0^{\text{hom}}(1 + \sigma^2/\mu^2)$, we prove `core_group_strictly_amplifies` and `core_group_raises_vcrit`. In a two-group core/non-core network ($k_1 > k_2 > 0$, core share $f_1 \in (0,1)$), Theorem `targeted_core_beats_noncore_and_uniform` proves that allocating budget $\delta > 0$ to the core strictly outperforms uniform and non-core allocation:
$$M_{\text{core}}(\delta) < M_{\text{uniform}}(\delta) < M_{\text{noncore}}(\delta).$$

---

## 3. Empirical Open-Data Validation (2000–2024 UNAIDS / WHO / OWID)

`scripts/validate_open_data.py` streams three live public CSVs in memory and records exact SHA-256 digests in `data/validation_results.json`:

| Dataset | Source | Rows | SHA-256 (prefix) |
| :--- | :--- | :---: | :--- |
| HIV Incidence (per 1,000, ages 15–49, 1990–2024) | UNAIDS / WHO / OWID | 5,298 | `420c6f964402431c...` |
| ART Coverage Among PLHIV (%, 2000–2024) | UNAIDS / World Bank (`SH.HIV.ARTC.ZS`) / OWID | 3,647 | `579db53ecebd69f2...` |
| HIV Prevalence (%, ages 15–49, 1990–2024) | UNAIDS / IHME / OWID | 5,514 | `ea8a5377918cda84...` |

### 3.1 Test 1: UNAIDS Incidence-to-Prevalence Ratio (IPR) by ART Stratum ($n = 136$)
Across $n = 136$ countries with latest paired ART, incidence, and prevalence data:

| ART Coverage Stratum | Countries ($n$) | Median IPR | Below UNAIDS `0.03` Benchmark |
| :--- | :---: | :---: | :---: |
| **Low ART** (`< 50%`) | 21 | **0.0917** | `0 / 21` (`0.0%`) |
| **Moderate ART** (`50–75%`) | 54 | **0.0617** | `3 / 54` (`5.6%`) |
| **High ART** (`≥ 75%`) | 61 | **0.0340** | `26 / 61` (`42.6%`) |

![Figure 2: Global ART Coverage vs. UNAIDS IPR Transition Benchmark](../figures/fig2_unaids_art_vs_ipr_transition.svg)

### 3.2 Test 2: 2010→Latest ART Scale-Up ($\ge +20$ pp) — Generalized vs. Concentrated Bifurcation ($n = 124$)
Stratifying all $n = 124$ countries with $\ge +20$ pp ART expansion since 2010 by 2010 baseline HIV prevalence reveals a stark bifurcation matching Part IV:

| 2010 Epidemic Type | Countries ($n$) | Declined (%) | Median ART Gain | Median Incidence Change |
| :--- | :---: | :---: | :---: | :---: |
| **Generalized** ($\ge 1.0\%$ prev) | 44 | **42/44 (95.5%)** | `+55.5 pp` | **−68.0%** |
| **Intermediate** ($0.2\text{--}1.0\%$) | 34 | 22/34 (64.7%) | `+41.0 pp` | −17.6% |
| **Concentrated** ($< 0.2\%$ prev) | 46 | **21/46 (45.7%)** | `+37.5 pp` | **+4.0%** |

![Figure 3: Generalized vs. Concentrated Epidemics under ART Scale-Up](../figures/fig3_art_scaleup_generalized_vs_concentrated.svg)

### 3.3 Test 3: Flagship High-Burden African Trajectories (2000–2024)
Synchronized ART scale-up across Southern and Eastern Africa coincided with massive incidence collapses: **Malawi** (ART `0%→90%`, incidence `15.25→0.92`, `−94.0%`), **Zimbabwe** (`2%→95%`, `20.02→1.44`, `−92.8%`), **Kenya** (`0%→87%`, `6.00→0.53`, `−91.2%`), **Botswana** (`0%→95%`, `30.66→3.06`, `−90.0%`), **Eswatini** (`0%→94%`, `44.06→7.49`, `−83.0%`), and **South Africa** (`0%→81%`, `21.88→5.25`, `−76.0%`).

![Figure 4: Core-Group Network Inflation and African TasP Trajectories](../figures/fig4_core_group_network_and_africa_trajectories.svg)

---

## 4. Scope, Empirical Exceptions & Limitations

1. **Formal Proof Scope vs. Empirical Attribution:** Lean 4 certifies that Parts I–IV follow deductively from the algebraic assumptions of the multiplicative cascade, acute/chronic split, TasP+PrEP, and Anderson–May network models. Formal verification does *not* constitute a "Formal Resolution" of real-world HIV elimination.
2. **Honest Empirical Exceptions:**
   - **Generalized Epidemic Exceptions (2/44):** Incidence rose despite $\ge +20$ pp ART gain in **Guyana** (`+23.0 pp` ART, `+12.6%` incidence) and **Papua New Guinea** (`+32.0 pp` ART, `+40.0%` incidence), reflecting health-system attrition, low viral-load testing coverage, and sub-national key-population clusters.
   - **Concentrated Epidemic Increases (25/46):** Rapid incidence increases occurred in concentrated settings including **Saudi Arabia**, **Iraq**, **Philippines** (`+35 pp` ART, `+425.7%` incidence), **UAE**, **Maldives**, and **Madagascar** (`+165.8%`), driven by expanding key-population networks (high $\sigma^2/\mu^2$), late diagnosis, stigma barriers, and improved surveillance detection.
   - **High-ART IPR Ceiling:** `35/61` (`57.4%`) of countries with `ART ≥ 75%` remain above `IPR = 0.03`, reflecting cascade gaps between ART initiation and viral suppression, acute-phase transmission, and unequal coverage in core groups.
3. **Model Idealizations:** National ART coverage (`SH.HIV.ARTC.ZS`) aggregates $p_1 p_2$ without separately reporting viral suppression $p_3$; real sexual networks exhibit assortative mixing, concurrency, and age-disparate transmission beyond a single variance ratio $\sigma^2/\mu^2$.

---

## 5. Reproducibility

```bash
lean HivTaspCascadePrepNetwork.lean
python verify_all.py
python scripts/validate_open_data.py
python scripts/generate_figures.py
```

---

## References

1. Anderson, R. M., & May, R. M. (1988). Epidemiological parameters of HIV transmission. *Nature*, 333(6173), 514–519.
2. Hollingsworth, T. D., Anderson, R. M., & Fraser, C. (2008). HIV-1 transmission, by stage of infection. *Journal of Infectious Diseases*, 198(5), 687–693.
3. Granich, R. M., Gilks, C. F., Dye, C., De Cock, K. M., & Williams, B. G. (2009). Universal voluntary HIV testing with immediate antiretroviral therapy as a strategy for elimination of HIV transmission. *The Lancet*, 373(9657), 48–57.
4. Cohen, M. S., et al. (2011). Prevention of HIV-1 infection with early antiretroviral therapy (HPTN 052). *NEJM*, 365(6), 493–505.
5. UNAIDS (2024). *Global AIDS Update 2024* (accessed via World Bank WDI & Our World in Data).
