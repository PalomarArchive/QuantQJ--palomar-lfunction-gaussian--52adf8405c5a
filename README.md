# A Gaussian explicit formula and Gaussian criteria for Dirichlet L-functions

Lean 4 / Mathlib proof of the explicit formula with Gaussian test functions for a primitive
Dirichlet L-function, and of statements equivalent to the Riemann hypothesis for that L-function,
as in

> James Campbell Ross Stuart Kerr, *A Gaussian form of Weil's positivity criterion for Dirichlet
> L-functions*, Zenodo, 2026, [doi:10.5281/zenodo.24875223](https://doi.org/10.5281/zenodo.24875223).

The project depends on Mathlib only. It contains a copy of the part of the folder `zeta23` of
[anthropics/formal-math](https://github.com/anthropics/formal-math) that the proof uses (105 files,
Apache-2.0, Copyright 2026 Anthropic, PBC; see `NOTICE` and `PORTING.md`). That library supplies the
explicit formula for compactly supported test functions; the passage to Gaussians and the criteria
are the work of this repository.

## What is proved

`χ` is a primitive Dirichlet character modulo `q > 1`, `κ = 0` if `χ` is even and `1` if it is odd.
The nontrivial zeros `ρ` of `L(s, χ)` are those with `0 < Re ρ < 1`, `m_ρ` is the multiplicity and
`γ_ρ = (ρ − 1/2)/i`. For `b > 0` and real `α`:

```
g(u)  = exp (−b u² − i α u)                                              gauss b α u
G(z)  = ∫ g(u) · exp (i z u) du = √(π/b) · exp (−(z − α)² / (4b))        gaussHat b α z
W     = (1/2π) ∫ G(r) · Re ψ(1/4 + κ/2 + i r/2) dr,   ψ = Γ'/Γ           archTerm κ b α
S     = ∑ₙ Λ(n)/√n · (χ(n) · g(log n) + conj χ(n) · g(−log n))           primePowerSum χ b α
T     = the same sum over primes only (log p in place of Λ)              primeSum χ b α
A     = W + log (q/π) − S                                                arithSide χ b α
```

`GRH χ` is the statement that every zero `s` of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2`.
The compared theorems (namespace `LFunctionGaussian`, files `Challenge.lean` and `Solution.lean`):

| Paper | Statement | Theorem |
|---|---|---|
| Section 1 | `G(z) = √(π/b) · exp (−(z − α)² / (4b))` for `b > 0` | `gaussHat_eq` |
| Theorem 1 | The integral in `W`, the series `S` and the sum over zeros converge absolutely, for `b > 0` | `integrable_archTerm`, `summable_primePowerSum`, `summable_zero_sum` |
| Theorem 1 | `∑_ρ m_ρ · G(γ_ρ) = A` for `b > 0` | `gaussian_explicit_formula` |
| Theorem 2 | `GRH χ` ⇔ `Re A ≥ 0` for all `0 < b ≤ 1` and all `α` | `GRH_iff_arithSide_nonneg` |
| Theorem 3(a) | Under `GRH χ`, for all `b > 0`, `α`, `h`: `(Re A(α+h))² ≤ exp (h²/(2b)) · Re A(α) · Re A(α+2h)` | `twoPoint_of_GRH` |
| Theorem 3(b) | Hypothesis: for every `0 < b ≤ 1` there is `α₀` with `Re A(α₀) > 0`. Under it, `GRH χ` ⇔ the inequality of 3(a) for all `0 < b ≤ 1`, `α`, `h` | `GRH_iff_twoPoint` |
| Theorem 4(i) | `GRH χ` ⇔ for every `α` there is `C` with `|A| ≤ √(π/b) · C` for all `0 < b ≤ 1` | `GRH_iff_arithSide_bound` |
| Theorem 4(ii) | The same with `S` | `GRH_iff_primePowerSum_bound` |
| Theorem 4(iii) | The same with `T` | `GRH_iff_primeSum_bound` |
| Theorem 4 | For `κ ≤ 1` there is `C ≥ 0` with `|W| ≤ √(π/b) · C · (9 + 2α²)` for all `α`, `0 < b ≤ 1` | `norm_archTerm_le` |

Theorem 3(b) is conditional on the hypothesis stated in its row; the hypothesis is an argument of
the Lean theorem. The other rows have no hypothesis beyond `χ` primitive modulo `q > 1`.

Each of these twelve theorems depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

### Also proved, not among the compared theorems

Theorem 5 of the paper, for the product `ζ(s) · L(s, χ₅)` with `χ₅` the quadratic character modulo
5, is proved in `LGauss/Product.lean` and `LGauss/Sqrt5.lean` (`zeta_gaussian_explicit_formula`,
`gaussian_explicit_formula_K`, `RHzetaL5_iff_arithSideK_nonneg`, `twoPoint_of_RHzetaL5`,
`RHzetaL5_iff_twoPoint`, `RHzetaL5_iff_arithSideK_bound`, `RHzetaL5_iff_pole_primeSumK_bound`,
all in the namespace `LGauss`). These statements use definitions of the proof modules and are not
restated in `Challenge.lean`; `Verify.lean` and `AxiomCheck.lean` print their axioms (the same
three). Proposition 6 of the paper is `AbstractGaussianCriterion.lean`.

### Not formalized

- The rewriting `S = 2 Re ∑ₙ Λ(n) χ(n) n^(−1/2−iα) exp (−b log² n)`.
- The form of `W` after the substitution `r = α + 2√b·u`.
- The rewriting of the sum over primes for `ζ(s) · L(s, χ₅)` as a sum over the prime ideals of
  `ℤ[(1+√5)/2]`.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | The definitions and the twelve statements, with `sorry` in place of the proofs. Imports only Mathlib. |
| `Solution.lean` | The same text with the proofs, each one the theorem of the same name in the proof modules. |
| `comparator.json` | Comparator configuration: `Challenge` against `Solution`, the twelve theorems. |
| `Statements.lean` | The same definitions and the twelve claims as `Prop`s. Imports only Mathlib; no proof, no `sorry`. |
| `Verify.lean` | Proves the `Prop`s of `Statements.lean` from the proof modules and from `Solution.lean`, proves that the three copies of each definition are equal, and prints the axioms. |
| `LGauss.lean`, `LGauss/` (5 files), `AbstractGaussianCriterion.lean`, `PrimePowerBound.lean`, `GaussianTest.lean`, `TestFunctions.lean`, `Reduction.lean`, `ExplicitFormula.lean`, `HorizontalDecay.lean`, `RealSideBound.lean`, `ExpSumLowerBound.lean`, `AxiomCheck.lean` | The proof: the sixteen files of [QuantQJ/lfunction-gaussian-lean](https://github.com/QuantQJ/lfunction-gaussian-lean), ported to Lean 4.35.0 and to the module system with no change other than the module header (`PORTING.md`). |
| `Zeta23/` (105 files) | The modules of anthropics/formal-math, folder `zeta23`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, that the proof imports, under their original names, ported to Lean 4.35.0 / Mathlib v4.35.0 and to the module system. 14 of them needed edits beyond the module header, 26 places in all; no statement was changed. `PORTING.md` lists each one. |
| `formalization.yaml` | Metadata in the `formalization.yaml` v0.4 format. |
| `verification/` | Build log, axiom printout, the port scripts and the port check. |

The only `sorry` in the repository are the twelve placeholder proofs of `Challenge.lean`.

## Outline of the proof

1. `Zeta23.ThmE.EF_lit_chi_L` (from zeta23): for every twice continuously differentiable `k` of
   compact support, `∑_ρ m_ρ · k̂(γ_ρ)` converges absolutely and equals
   `−∑ₙ Λ(n)/√n · (χ(n) k(log n) + conj χ(n) k(−log n)) + (1/2π) ∫ k̂(r) (Re ψ(1/4 + κ/2 + ir/2) + log (q/π)) dr`,
   where `k̂(z) = ∫ k(u) e^{izu} du`.
2. `LGauss/Limit.lean`: with `g_R = c_R · g`, `c_R` a smooth cutoff equal to 1 on `[−R/2, R/2]`,
   each of the three sides converges as `R → ∞` by dominated convergence. The majorants come from
   two integrations by parts, the local count of zeros and the bound for the gamma factor in
   zeta23, and `|χ(n)| ≤ 1`.
3. `LGauss/Abstract.lean`, `LGauss/Dirichlet.lean`: this gives `gaussian_explicit_formula`.
4. `AbstractGaussianCriterion.lean`: for a family `(t_x)` of complex numbers with `|Im t_x| < 1/2`
   and `∑ 1/(1 + (Re t_x)²) < ∞`, the sums `∑ G(t_x)` have nonnegative real part for all
   `0 < b ≤ 1`, `α` if and only if every `t_x` is real; likewise for the `O(b^{-1/2})` bound and
   for the two-point inequality with the positivity hypothesis. Applied to the `γ_ρ` listed with
   multiplicity, this gives Theorems 2, 3 and 4(i).
5. `PrimePowerBound.lean`, `LGauss/Dirichlet.lean`: `W`, `log (q/π)` and the contribution of the
   proper prime powers to `S` are each `O(√(π/b))` at fixed `α`, which gives 4(ii) and 4(iii).

## Build

Lean `v4.35.0` and Mathlib `v4.35.0` (`lean-toolchain`, `lake-manifest.json`); no other dependency.

```bash
lake exe cache get
lake build
```

`lake build` compiles every `.lean` file of the repository except the two print scripts in
`verification/`. `verification/README.md` records a build.

## Related formal work

- [anthropics/formal-math](https://github.com/anthropics/formal-math), folder `zeta23`: the Lean
  development accompanying L. Alpöge and R. Furman, *More than two thirds of the zeta zeros are
  simple and on the critical line* ([arXiv:2608.13637](https://arxiv.org/abs/2608.13637)). The
  proof here is built on it: the explicit formula for compactly supported test functions, the
  local count of zeros and the bounds for the gamma factor are its theorems. The copy in `Zeta23/`
  is a port; upstream is on Lean v4.33.0-rc2.
- [QuantQJ/lfunction-gaussian-lean](https://github.com/QuantQJ/lfunction-gaussian-lean): the
  repository of the paper, by the same author. There the sixteen proof files are compiled against
  zeta23 on Lean v4.33.0-rc2.
- [QuantQJ/weil-gaussian-lean](https://github.com/QuantQJ/weil-gaussian-lean): the same criteria
  for ζ, by the same author. Seven of the sixteen files come from it, and the declarations of
  `PrimePowerBound.lean` are copied from two of its files.
- [ChironTheCentaur/rh-lab-littlewood-mod4](https://github.com/ChironTheCentaur/rh-lab-littlewood-mod4):
  another Lean development that applies `Zeta23.ThmE.EF_lit_chi_L`, to the character modulo 4 with
  a test function of Ingham.
- Mathlib's Dirichlet L-functions: D. Loeffler and M. Stoll, *Formalizing zeta and L-functions in
  Lean* ([arXiv:2503.00959](https://arxiv.org/abs/2503.00959)).

## Authorship

James Campbell Ross Stuart Kerr (GitHub: QuantQJ). The Lean development was prepared with the
assistance of AI systems; every formal statement is checked by the Lean kernel. The port to Lean
4.35.0 and to the module system and the packaging files of this repository were produced with an
AI coding agent (Claude Code).

## License

Apache-2.0 (`LICENSE`). Third-party code is credited in `NOTICE`.
