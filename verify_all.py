#!/usr/bin/env python3
"""
Exact rational (fractions.Fraction) randomized and witness verification suite
for HivTaspCascadePrepNetwork.lean.
"""

from __future__ import annotations
from fractions import Fraction
from pathlib import Path
import random
import re
import sys


def cascade_supp(p1: Fraction, p2: Fraction, p3: Fraction) -> Fraction:
    return p1 * p2 * p3


def tasp_reff(R0: Fraction, p1: Fraction, p2: Fraction, p3: Fraction, eps: Fraction) -> Fraction:
    return R0 * (1 - eps * cascade_supp(p1, p2, p3))


def tasp_vcrit(R0: Fraction, eps: Fraction) -> Fraction:
    return (R0 - 1) / (eps * R0)


def split_reff(Ra: Fraction, Rc: Fraction, V: Fraction, eps: Fraction) -> Fraction:
    return Ra + Rc * (1 - eps * V)


def split_vcrit(Ra: Fraction, Rc: Fraction, eps: Fraction) -> Fraction:
    return (Ra + Rc - 1) / (eps * Rc)


def comb_reff(R0: Fraction, eps: Fraction, V: Fraction, phi: Fraction, u: Fraction) -> Fraction:
    return R0 * (1 - eps * V) * (1 - phi * u)


def comb_split_reff(Ra: Fraction, Rc: Fraction, eps: Fraction, V: Fraction, phi: Fraction, u: Fraction) -> Fraction:
    return (Ra + Rc * (1 - eps * V)) * (1 - phi * u)


def het_r0(R0hom: Fraction, mu: Fraction, var: Fraction) -> Fraction:
    return R0hom * (1 + var / (mu * mu))


def two_group_moment(f1: Fraction, k1: Fraction, k2: Fraction) -> Fraction:
    return f1 * k1 * k1 + (1 - f1) * k2 * k2


def two_group_core(f1: Fraction, k1: Fraction, k2: Fraction, delta: Fraction) -> Fraction:
    return (f1 - delta) * k1 * k1 + (1 - f1) * k2 * k2


def two_group_noncore(f1: Fraction, k1: Fraction, k2: Fraction, delta: Fraction) -> Fraction:
    return f1 * k1 * k1 + ((1 - f1) - delta) * k2 * k2


def two_group_uniform(f1: Fraction, k1: Fraction, k2: Fraction, delta: Fraction) -> Fraction:
    return (1 - delta) * two_group_moment(f1, k1, k2)


def verify_witnesses() -> None:
    # Witness 1: 95-95-95 ceiling and bottleneck priority
    p95 = Fraction(95, 100)
    assert cascade_supp(p95, p95, p95) == Fraction(6859, 8000)
    assert tasp_reff(Fraction(7), p95, p95, p95, Fraction(1)) < 1
    assert 1 < tasp_reff(Fraction(8), p95, p95, p95, Fraction(1))
    assert cascade_supp(Fraction(7, 10), Fraction(10, 10), Fraction(9, 10)) < cascade_supp(
        Fraction(8, 10), Fraction(9, 10), Fraction(9, 10)
    )

    # Witness 2: Acute-phase threshold inflation
    Ra, Rc = Fraction(3, 5), Fraction(12, 5)
    assert tasp_vcrit(Ra + Rc, Fraction(1)) == Fraction(2, 3)
    assert split_vcrit(Ra, Rc, Fraction(1)) == Fraction(5, 6)
    assert tasp_vcrit(Ra + Rc, Fraction(1)) < split_vcrit(Ra, Rc, Fraction(1))

    # Witness 3: PrEP rescues acute barrier
    Ra3, Rc3 = Fraction(6, 5), Fraction(2)
    assert 1 < split_reff(Ra3, Rc3, Fraction(1), Fraction(1))
    assert comb_split_reff(Ra3, Rc3, Fraction(1), Fraction(1), Fraction(9, 10), Fraction(1, 3)) == Fraction(21, 25) < 1

    # Witness 4: Anderson-May core-group inflation
    R0h, mu, var = Fraction(2), Fraction(2), Fraction(12)
    assert het_r0(R0h, mu, var) == Fraction(8)
    assert tasp_vcrit(R0h, Fraction(1)) == Fraction(1, 2)
    assert tasp_vcrit(het_r0(R0h, mu, var), Fraction(1)) == Fraction(7, 8)
    assert cascade_supp(p95, p95, p95) < tasp_vcrit(het_r0(R0h, mu, var), Fraction(1))

    # Witness 5: Targeted core beats uniform & non-core
    f1, k1, k2, d = Fraction(1, 5), Fraction(10), Fraction(1), Fraction(1, 10)
    assert two_group_core(f1, k1, k2, d) < two_group_uniform(f1, k1, k2, d) < two_group_noncore(f1, k1, k2, d)


def verify_randomized(n_trials: int = 10_000) -> None:
    rng = random.Random(20261224)
    for _ in range(n_trials):
        # Part I: Cascade weakest link & bottleneck priority
        p1 = Fraction(rng.randint(1, 9), 10)
        p2 = Fraction(rng.randint(1, 9), 10)
        p3 = Fraction(rng.randint(1, 9), 10)
        v = cascade_supp(p1, p2, p3)
        assert v < p1 and v < p2 and v < p3
        d = Fraction(rng.randint(1, 10), 100)
        if p1 < p2:
            assert cascade_supp(p1, p2 + d, p3) < cascade_supp(p1 + d, p2, p3)

        # Part II: Acute-phase threshold inflation & barrier
        Ra = Fraction(rng.randint(1, 9), 10)
        Rc = Fraction(rng.randint(11, 40), 10)
        eps = Fraction(rng.randint(5, 10), 10)
        assert tasp_vcrit(Ra + Rc, eps) < split_vcrit(Ra, Rc, eps)
        Ra_hi = Fraction(rng.randint(10, 20), 10)
        assert 1 <= split_reff(Ra_hi, Rc, v, eps)

        # Part III: TasP + PrEP combination dominance & inclusion-exclusion
        R0 = Fraction(rng.randint(2, 12), 2)
        phi = Fraction(rng.randint(5, 9), 10)
        u = Fraction(rng.randint(1, 8), 10)
        rc = comb_reff(R0, eps, v, phi, u)
        assert 0 < rc < R0 * (1 - eps * v) and rc < R0 * (1 - phi * u)
        assert R0 - rc == R0 * (eps * v + phi * u - eps * v * phi * u)

        # Part IV: Anderson-May amplification & core-group targeting
        mu = Fraction(rng.randint(1, 10), 2)
        var = Fraction(rng.randint(1, 20), 2)
        assert R0 < het_r0(R0, mu, var)
        assert tasp_vcrit(R0, eps) < tasp_vcrit(het_r0(R0, mu, var), eps)
        f1 = Fraction(rng.randint(1, 9), 10)
        k2 = Fraction(rng.randint(1, 5))
        k1 = k2 + Fraction(rng.randint(1, 15))
        delta = Fraction(rng.randint(1, 9), 100)
        assert two_group_core(f1, k1, k2, delta) < two_group_uniform(f1, k1, k2, delta) < two_group_noncore(f1, k1, k2, delta)


def verify_lean_hygiene() -> None:
    lean_path = Path(__file__).resolve().parent / "HivTaspCascadePrepNetwork.lean"
    text = lean_path.read_text(encoding="utf-8")
    forbidden = ["sorry", "admit", "axiom", "unsafe", "partial", "implemented_by", "extern", "OrderedFieldCore"]
    hits = [tok for tok in forbidden if re.search(rf"\b{re.escape(tok)}\b", text)]
    assert not hits, f"Forbidden tokens found in Lean file: {hits}"


def main() -> int:
    verify_lean_hygiene()
    verify_witnesses()
    verify_randomized(10_000)
    print("ALL CHECKS PASSED: 5 certified RatQ witnesses + 10,000 exact Fraction randomized trials + Lean hygiene clean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
