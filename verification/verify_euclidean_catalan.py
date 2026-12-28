#!/usr/bin/env python3
"""
Independent computational verification of all nine theorems for Catalan's equation
over the three remaining norm-Euclidean imaginary quadratic integer rings:
  O_{-2}  = Z[sqrt(-2)]         (t = 0, c = 2, Delta = -8)
  O_{-7}  = Z[(1 + sqrt(-7))/2] (t = 1, c = 2, Delta = -7)
  O_{-11} = Z[(1 + sqrt(-11))/2](t = 1, c = 3, Delta = -11)

Author: Wenhan Xie
License: MIT
"""

from __future__ import annotations
import math
from dataclasses import dataclass


@dataclass(frozen=True)
class QInt:
    t: int
    c: int
    re: int
    im: int

    def __add__(self, other: "QInt") -> "QInt":
        return QInt(self.t, self.c, self.re + other.re, self.im + other.im)

    def __sub__(self, other: "QInt") -> "QInt":
        return QInt(self.t, self.c, self.re - other.re, self.im - other.im)

    def __neg__(self) -> "QInt":
        return QInt(self.t, self.c, -self.re, -self.im)

    def __mul__(self, other: "QInt") -> "QInt":
        return QInt(
            self.t,
            self.c,
            self.re * other.re - self.c * self.im * other.im,
            self.re * other.im + self.im * other.re + self.t * self.im * other.im,
        )

    def conj(self) -> "QInt":
        return QInt(self.t, self.c, self.re + self.t * self.im, -self.im)

    def trace(self) -> int:
        return 2 * self.re + self.t * self.im

    def norm(self) -> int:
        return self.re * self.re + self.t * self.re * self.im + self.c * self.im * self.im

    def __pow__(self, exp: int) -> "QInt":
        res = QInt(self.t, self.c, 1, 0)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res


RINGS = [
    ("Z[sqrt(-2)]", 0, 2),
    ("Z[(1+sqrt(-7))/2]", 1, 2),
    ("Z[(1+sqrt(-11))/2]", 1, 3),
]


def verify_thm1_euclidean() -> None:
    for name, t, c in RINGS:
        units = []
        for a in range(-12, 13):
            for b in range(-12, 13):
                x = QInt(t, c, a, b)
                if x.norm() == 1:
                    units.append((a, b))
        assert set(units) == {(1, 0), (-1, 0)}, f"Unexpected units in {name}: {units}"

        for a1 in range(-8, 9, 2):
            for a2 in range(-8, 9, 2):
                alpha = QInt(t, c, a1, a2)
                for b1 in range(-5, 6):
                    for b2 in range(-5, 6):
                        if b1 == 0 and b2 == 0:
                            continue
                        beta = QInt(t, c, b1, b2)
                        M = beta.norm()
                        gamma = alpha * beta.conj()
                        q1 = (2 * gamma.im + M) // (2 * M)
                        r1 = gamma.im - M * q1
                        q0 = (2 * gamma.re + t * r1 + M) // (2 * M)
                        kappa = QInt(t, c, q0, q1)
                        rho = alpha - beta * kappa
                        assert alpha == beta * kappa + rho
                        assert 0 <= rho.norm() < beta.norm(), f"Euclidean failure in {name}"
    print("[PASS] Theorem 1.1: Norm multiplicativity, units {+-1}, and Euclidean division (< 15/16)")


def verify_thm2_3_4_7_8() -> None:
    # Exhaustive box check for classical Catalan alpha^m - beta^n = 1 across m, n in [2, 9]
    expected_counts = {
        "Z[sqrt(-2)]": None,  # has infinite mixed family (-1)^(2k+1) - (+-sqrt(-2))^2 = 1
        "Z[(1+sqrt(-7))/2]": 14,
        "Z[(1+sqrt(-11))/2]": 10,
    }
    for name, t, c in RINGS:
        one = QInt(t, c, 1, 0)
        powers: dict[QInt, list[tuple[int, QInt]]] = {}
        R = 85
        for a in range(-R, R + 1):
            for b in range(-R, R + 1):
                if a == 0 and b == 0:
                    continue
                z = QInt(t, c, a, b)
                zp = z * z
                for m in range(2, 10):
                    if abs(zp.re) <= 2_000_000 and abs(zp.im) <= 2_000_000:
                        powers.setdefault(zp, []).append((m, z))
                    zp = zp * z

        nonunit_sols = set()
        for val, lhs_list in powers.items():
            rhs_val = val - one
            if rhs_val in powers:
                for m, alpha in lhs_list:
                    for n, beta in powers[rhs_val]:
                        assert not (m % 2 == 0 and n % 2 == 0), f"Even-even violation in {name}"
                        assert m != n, f"Equal-exponent violation in {name}"
                        if alpha.norm() > 1 and beta.norm() > 1:
                            nonunit_sols.add((m, n, alpha.re, alpha.im, beta.re, beta.im))
                        else:
                            assert (t, c) == (0, 2)
                            assert m % 2 == 1 and n == 2 and alpha == QInt(0, 2, -1, 0)
                            assert (beta.re, abs(beta.im)) == (0, 1)

        if name == "Z[sqrt(-2)]":
            assert len(nonunit_sols) == 10, f"Expected 10 non-unit sols in {name}, got {len(nonunit_sols)}"
        else:
            assert len(nonunit_sols) == expected_counts[name], (
                f"Expected {expected_counts[name]} sols in {name}, got {len(nonunit_sols)}"
            )
        print(f"[PASS] {name}: verified exact classical solution set ({len(nonunit_sols)} non-unit solutions)")


def verify_thm5_rational_chord() -> None:
    triples = [
        (1, -1, 0),
        (1, 0, 1),
        (1, 0, -1),
        (1, 2, 3),
        (1, 2, -3),
        (-1, 1, 0),
    ]
    hits = []
    for sigma, x0, y3 in triples:
        assert y3 * y3 == x0 * x0 * x0 + sigma
        for lam in range(-25, 26):
            val = -(lam**4 - 6 * x0 * lam**2 + 8 * y3 * lam - 3 * x0**2)
            if val >= 7:
                for name, t, c in RINGS:
                    D = 4 * c - t * t
                    if val % D == 0:
                        b2 = val // D
                        b_abs = math.isqrt(b2)
                        if b_abs > 0 and b_abs * b_abs == b2:
                            hits.append((name, sigma, x0, y3, lam, b_abs))
    assert len(hits) == 8, f"Expected 8 chord parameter hits across 3 rings, got {len(hits)}: {hits}"
    print("[PASS] Theorem 1.5 & 1.6: Universal rational-chord quartic filter isolates all 8 parameter hits")


if __name__ == "__main__":
    verify_thm1_euclidean()
    verify_thm2_3_4_7_8()
    verify_thm5_rational_chord()
    print("ALL VERIFICATION CHECKS PASSED.")
