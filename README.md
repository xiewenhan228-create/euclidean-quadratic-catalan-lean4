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

## Kernel-Verified Main Theorems (`Challenge.lean` / `Solution.lean`)

1. **`chal_thm1_norm_euclidean_and_units` (Unconditional):** Norm multiplicativity, unit group $\mathcal{O}_d^\times = \{\pm 1\}$, and centered norm-Euclidean division with strict remainder factor $\le 15/16 < 1$ uniformly across all three rings.
2. **`chal_thm2_unit_and_mixed_trichotomy` (Unconditional):** Complete unit and mixed unit/non-unit solution trichotomy, isolating $(-1)^{2k+1} - (\pm\sqrt{-2})^2 = 1$ ($k \ge 1$) in $\mathbb{Z}[\sqrt{-2}]$ and proving zero unit/mixed solutions in $\mathcal{O}_{-7}$ ($N \ge 2$) and $\mathcal{O}_{-11}$ ($N \ge 3$).
3. **`chal_thm3_even_even_and_pell_dichotomy` (Unconditional):** Classical even-even impossibility $\alpha^{2k} - \beta^{2\ell} \neq 1$ contrasted with unbounded-norm plus-signed Pell families $\alpha^2 + \beta^2 = 1$ in all three rings.
4. **`chal_thm4_no_equal_odd_signed_catalan` (Unconditional):** Equal odd-exponent impossibility $\varepsilon \alpha^{2r+1} + \delta \beta^{2r+1} \neq 1$ for all $r \ge 1$ and $\varepsilon,\delta \in \{\pm 1\}$ via norm-gap bounds and zero-division Lucas-Waring trace divisibility.
5. **`chal_thm5_nonreal_cube_2_3_all_three` (Unconditional):** Complete classification of all non-real-cube $(2,3)$ solutions ($\operatorname{Im}(\beta) \neq 0$) to $\varepsilon \alpha^2 + \delta \beta^3 = 1$ via rational $2$-isogeny infinite descent on $V^2 = U^3 + \sigma Z^6$ and the universal degree-$4$ rational-chord equation $(4c-t^2)b^2 + \lambda^4 - 6x_0\lambda^2 + 8y_3\lambda - 3x_0^2 = 0$.
6. **`chal_thm6_classical_2_3_sqrt2_and_omega11` (Unconditional):** Unrestricted classical $\alpha^2 - \beta^3 = 1$ over $\mathbb{Z}[\sqrt{-2}]$ ($2$ solutions) and $\mathcal{O}_{-11}$ ($6$ solutions, including $(\pm(13+8\omega_{11}), 6+2\omega_{11})$ and $(\pm(21-8\omega_{11}), 8-2\omega_{11})$).
7. **`chal_thm7_odd_prime_diff_two_all_three` (Unconditional):** Characterization of $\gamma_2^p - \gamma_1^p = 2$ for all primes $p \ge 5$ in $\mathcal{O}_{-7}, \mathcal{O}_{-11}$, at $p = 5$ in $\mathbb{Z}[\sqrt{-2}]$ (capturing $3^5 - 2\cdot 11^2 = 1$), and for all primes $p \equiv 3 \pmod 4$, $p \ge 7$ in $\mathbb{Z}[\sqrt{-2}]$.
8. **`chal_thm8_no_mixed_3_p_coprime_three` (Unconditional):** Impossibility of $\varepsilon \alpha^3 + \delta \beta^p = 1$ for all primes $p \ge 5$ when $\gcd(\beta, 3) = 1$ via consecutive $p$-th power trace-norm squeezing.
9. **`chal_thm9_global_classical_three_rings` (Unconditional Solution Verification + Conditional Global Completeness):** Kernel verification of all $34$ non-unit classical solutions ($10$ in $\mathbb{Z}[\sqrt{-2}]$, $14$ in $\mathcal{O}_{-7}$, $10$ in $\mathcal{O}_{-11}$) plus the infinite mixed family in $\mathbb{Z}[\sqrt{-2}]$, and bidirectional global completeness under `ChThreeRingsResidualSpec`.

## Verification Commands

```bash
lake build
lake env lean AuditAxioms.lean
python verification/verify_euclidean_catalan.py
```

All theorems in `Solution.lean` depend strictly on standard Lean 4 axioms `{propext, Quot.sound, Classical.choice}`, with zero `sorry` and zero `Lean.ofReduceBool`.

## License

Released under the [MIT License](LICENSE). Accompanying manuscript `paper/main.pdf` licensed under CC-BY-4.0.
