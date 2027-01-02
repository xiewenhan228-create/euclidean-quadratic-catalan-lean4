# Catalan's Equation over the Remaining Norm-Euclidean Imaginary Quadratic Rings $\mathbb{Z}[\sqrt{-2}]$, $\mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$, and $\mathbb{Z}[\frac{1+\sqrt{-11}}{2}]$ (Lean 4 `v4.37.1`)

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1_(Init_only)-blue)](https://github.com/leanprover/lean4)
[![Code License: MIT](https://img.shields.io/badge/Code_License-MIT-green.svg)](LICENSE)
[![Manuscript: CC BY 4.0](https://img.shields.io/badge/Manuscript-CC_BY_4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25725930.svg)](https://doi.org/10.5281/zenodo.25725930)
[![Hexagon](https://img.shields.io/badge/Hexagon-2612.10561-purple)](https://hexagonmath.org/2612.10561)

- **Author**: Wenhan Xie (`Independent Researcher, Langfang, Hebei 065600, China`, ORCID: [0009-0003-1037-3361](https://orcid.org/0009-0003-1037-3361))
- **Repository**: `https://github.com/xiewenhan228-create/euclidean-quadratic-catalan-lean4`
- **Zenodo DOI**: [`10.5281/zenodo.25725930`](https://doi.org/10.5281/zenodo.25725930)
- **Hexagon Preprint**: [`hexagon:2612.10561`](https://hexagonmath.org/2612.10561)

Together with the companion formalizations over $\mathbb{Z}[\zeta_3]$ (`PALOMAR-2026-12-22-000093` v2) and $\mathbb{Z}[i]$ (`PALOMAR-2026-12-24-000233` v1), this repository completes a unified, **100% dependency-free Lean 4 (`v4.37.1`, `Init` only)** treatment across all five norm-Euclidean imaginary quadratic integer rings ($d \in \{-3, -1, -2, -7, -11\}$), unifying the remaining three non-cyclotomic rings via the parametric integral basis $\mathcal{O}_{t,c} = \mathbb{Z}[\theta]/(\theta^2 - t\theta + c)$:

- $\mathcal{O}_{-2} = \mathbb{Z}[\sqrt{-2}]$ (`ZSqrtNeg2 := QInt 0 2`, $\Delta = -8$, $N(a+b\theta) = a^2 + 2b^2$);
- $\mathcal{O}_{-7} = \mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$ (`ZOmega7 := QInt 1 2`, $\Delta = -7$, $N(a+b\omega_7) = a^2 + ab + 2b^2$);
- $\mathcal{O}_{-11} = \mathbb{Z}[\frac{1+\sqrt{-11}}{2}]$ (`ZOmega11 := QInt 1 3`, $\Delta = -11$, $N(a+b\omega_{11}) = a^2 + ab + 3b^2$).

**Unconditional vs. Conditional Scope:** Theorems 1–8 and the first three clauses of Theorem 9 (establishing that the $34$ cataloged non-unit pairs and the classical mixed family $(-1)^{2k+1} - (\pm\sqrt{-2})^2 = 1$ in $\mathbb{Z}[\sqrt{-2}]$ are **verified solutions** to $\alpha^m - \beta^n = 1$) are proved completely unconditionally in core Lean 4. Global exhaustiveness across all nonzero bases ($\alpha \neq 0, \beta \neq 0$) and exponents $m, n \ge 2$ depends on the explicit residual hypothesis `ChThreeRingsResidualSpec` (covering higher-exponent regimes and low-exponent real-base twists such as $(2, 3)$ with a real cube base in $\mathcal{O}_{-7}$) and is formalized conditionally in the fourth clause of Theorem 9.

## Kernel-Verified Main Theorems (`Challenge.lean` / `Solution.lean`)

1. **`chal_thm1_norm_euclidean_and_units` (Unconditional):** Norm multiplicativity, unit group $\mathcal{O}_d^\times = \{\pm 1\}$, and norm-Euclidean division guaranteeing a remainder $\rho$ of nonnegative norm strictly below the divisor norm ($0 \le N(\rho) < N(\beta)$) uniformly across all three rings. The quantitative centered-rounding remainder bound $16 N(\rho) \le 15 N(\beta)$ (factor $\le 15/16$) is established separately in `EuclideanCatalan.euclidean_div_fifteen_sixteenths` (`EuclideanCatalan/Basic.lean`, Remark 2.2).
2. **`chal_thm2_unit_and_mixed_trichotomy` (Unconditional):** Unit-base classification with explicit sign scope ($m, n \ge 2$, $\alpha, \beta \neq 0$): for the classical difference equation $\alpha^m - \beta^n = 1$ over $\mathbb{Z}[\sqrt{-2}]$, solutions with $\alpha$ or $\beta$ a unit are uniquely the infinite mixed family $(-1)^{2k+1} - (\pm\sqrt{-2})^2 = 1$ ($k \ge 1$); over $\mathcal{O}_{-7}$ and $\mathcal{O}_{-11}$, the signed equation $\varepsilon \alpha^m + \delta \beta^n = 1$ excludes unit bases for either choice of signs $\varepsilon, \delta \in \{\pm 1\}$ (forcing $N(\alpha), N(\beta) \ge 2$ in $\mathcal{O}_{-7}$ and $N(\alpha), N(\beta) \ge 3$ in $\mathcal{O}_{-11}$).
3. **`chal_thm3_even_even_and_pell_dichotomy` (Unconditional):** Classical even-even impossibility $\alpha^{2k} - \beta^{2\ell} \neq 1$ ($\alpha, \beta \neq 0$) contrasted with unbounded-norm plus-signed Pell families $\alpha^2 + \beta^2 = 1$ in all three rings.
4. **`chal_thm4_no_equal_odd_signed_catalan` (Unconditional):** Equal odd-exponent impossibility $\varepsilon \alpha^{2r+1} + \delta \beta^{2r+1} \neq 1$ for all $r \ge 1$, $\varepsilon,\delta \in \{\pm 1\}$, and nonzero $\alpha, \beta \neq 0$ via norm-gap bounds and zero-division Lucas-Waring trace divisibility.
5. **`chal_thm5_nonreal_cube_2_3_all_three` (Unconditional):** Complete classification of all non-real-cube $(2,3)$ solutions ($\alpha \neq 0$, $\operatorname{Im}(\beta) \neq 0$) to $\varepsilon \alpha^2 + \delta \beta^3 = 1$ via rational $2$-isogeny infinite descent on $V^2 = U^3 + \sigma Z^6$ and the universal degree-$4$ rational-chord equation $(4c-t^2)b^2 + \lambda^4 - 6x_0\lambda^2 + 8y_3\lambda - 3x_0^2 = 0$.
6. **`chal_thm6_classical_2_3_sqrt2_and_omega11` (Unconditional):** Complete classification of nonzero-base solutions ($\alpha \neq 0$ and $\beta \neq 0$, removing the $\operatorname{Im}(\beta) \neq 0$ restriction while excluding zero-base triples $(\pm 1, 0), (0, -1)$) to classical $\alpha^2 - \beta^3 = 1$ over $\mathbb{Z}[\sqrt{-2}]$ ($2$ nonzero-base solutions) and $\mathcal{O}_{-11}$ ($6$ nonzero-base solutions, including $(\pm(13+8\omega_{11}), 6+2\omega_{11})$ and $(\pm(21-8\omega_{11}), 8-2\omega_{11})$).
7. **`chal_thm7_odd_prime_diff_two_all_three` (Unconditional):** Characterization of nonzero-base solutions ($\gamma_1, \gamma_2 \neq 0$) to $\gamma_2^p - \gamma_1^p = 2$ for all primes $p \ge 5$ in $\mathcal{O}_{-7}, \mathcal{O}_{-11}$, at $p = 5$ in $\mathbb{Z}[\sqrt{-2}]$ (capturing $3^5 - 2\cdot 11^2 = 1$), and for all primes $p \equiv 3 \pmod 4$, $p \ge 7$ in $\mathbb{Z}[\sqrt{-2}]$.
8. **`chal_thm8_no_mixed_3_p_coprime_three` (Unconditional):** Impossibility of $\varepsilon \alpha^3 + \delta \beta^p = 1$ for all primes $p \ge 5$ and nonzero $\alpha, \beta \neq 0$ when $\gcd(\beta, 3) = 1$ via consecutive $p$-th power trace-norm squeezing.
9. **`chal_thm9_global_classical_three_rings` (Unconditional Verification of Listed Solutions + Conditional Global Completeness):** Unconditional kernel verification that the $34$ cataloged non-unit pairs ($10$ in $\mathbb{Z}[\sqrt{-2}]$, $14$ in $\mathcal{O}_{-7}$, $10$ in $\mathcal{O}_{-11}$) and the classical mixed family $(-1)^{2k+1} - (\pm\sqrt{-2})^2 = 1$ ($k \ge 1$) in $\mathbb{Z}[\sqrt{-2}]$ are **verified solutions** to $\alpha^m - \beta^n = 1$, together with conditional bidirectional global completeness across all nonzero bases ($\alpha \neq 0, \beta \neq 0$) and exponents $m, n \ge 2$ under the explicit hypothesis `ChThreeRingsResidualSpec` (which covers higher-exponent cases and low-exponent real-base twists such as $(2, 3)$ with a real cube base in $\mathcal{O}_{-7}$).

## Open Conjectures Formulated in Accompanying Manuscript (`paper/main.pdf`, Section 6)

- **Conjecture 6.2 (Global Classical Catalan Completeness over $\mathcal{O}_{-2}$, $\mathcal{O}_{-7}$, and $\mathcal{O}_{-11}$):** Unconditional validity of `ChThreeRingsResidualSpec`, i.e., the $34$ verified non-unit solutions together with the classical mixed family $(-1)^{2k+1} - (\pm\sqrt{-2})^2 = 1$ ($k \ge 1$) exhaust all nonzero-base solutions ($\alpha, \beta \neq 0$) to $\alpha^m - \beta^n = 1$ ($m, n \ge 2$) across the three rings.
- **Conjecture 6.3 (Unified Non-Unit Odd-Odd Catalan Conjecture over Class-Number-One Imaginary Quadratic Rings):** Across all nine Stark-Heegner UFD imaginary quadratic integer rings $\mathcal{O}_d$ ($d \in \{-1, -2, -3, -7, -11, -19, -43, -67, -163\}$), all integers $k, \ell \ge 1$, and all signs $\varepsilon, \delta \in \{\pm 1\}$, the odd-odd signed Catalan equation $\varepsilon \alpha^{2k+1} + \delta \beta^{2\ell+1} = 1$ admits no nonzero solutions with $\alpha, \beta$ not both units (and no nonzero solutions whatsoever for $d \neq -3$); verified computationally across all $169,208$ non-unit elements of norm $\le 10^4$ up to $N(\alpha)^{2k+1} \le 10^{18}$.

## Verification Commands

```bash
lake build
lake env lean AuditAxioms.lean
python verification/verify_euclidean_catalan.py
```

All theorems in `Solution.lean` depend strictly on standard Lean 4 axioms `{propext, Quot.sound, Classical.choice}`, with zero `sorry` and zero `Lean.ofReduceBool`.

## License

Released under the [MIT License](LICENSE). Accompanying manuscript `paper/main.pdf` licensed under CC-BY-4.0.
