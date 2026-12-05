module

public import Mathlib

/-!
# Statements

The claims of this repository that are compared by `comparator.json`, stated with Mathlib notions
only. No proofs. One `Prop` per theorem; hypotheses are written as `∀ … →`.

Notation of the paper (James Campbell Ross Stuart Kerr, *A Gaussian form of Weil's
positivity criterion for Dirichlet L-functions*,
Zenodo, 2026, doi:10.5281/zenodo.24875223):
`q > 1` an integer, `χ` a primitive Dirichlet character modulo `q`, `κ = 0` if `χ` is even and `1`
if `χ` is odd; the nontrivial zeros `ρ` of `L(s, χ)` are those with `0 < Re ρ < 1`, `m_ρ` is the
multiplicity and `γ_ρ = (ρ − 1/2)/i`. For `b > 0` and real `α`:

* `g_{b,α}(u) = exp (−b u² − i α u)` (`gauss`), `G_{b,α}(z) = ∫ g_{b,α}(u) e^{izu} du` (`gaussHat`);
* `W^κ_b(α)` (`archTerm`), `S^χ_b(α)` (`primePowerSum`), `T^χ_b(α)` (`primeSum`),
  `A^χ_b(α) = W^κ_b(α) + log (q/π) − S^χ_b(α)` (`arithSide`);
* `GRH χ`: every zero `s` of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2`.

Everything is stated with Mathlib notions: `DirichletCharacter`, `DirichletCharacter.LFunction`,
`DirichletCharacter.IsPrimitive`, `DirichletCharacter.Even`, `analyticOrderAt`, `Complex.digamma`,
`ArithmeticFunction.vonMangoldt`, the Bochner integral and `tsum`. The condition `0 < b` is a
hypothesis of each statement, not part of the definitions. A `tsum` or an integral that does not
converge is `0` in Mathlib; the three convergence statements of Theorem 1 are separate theorems.

`Verify.lean` proves each `Prop` from the proof modules and from `Solution.lean`, proves that the
definitions below agree with the copies used there, and prints the axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Statements

/-- The Gaussian `g_{b,α}(u) = exp (−b u² − i α u)`. -/
def gauss (b α : ℝ) (u : ℝ) : ℂ :=
  Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - Complex.I * (α : ℂ) * (u : ℂ))

/-- Its transform `G_{b,α}(z) = ∫ g_{b,α}(u) e^{izu} du`, for complex `z`. -/
def gaussHat (b α : ℝ) (z : ℂ) : ℂ := ∫ u : ℝ, gauss b α u * Complex.exp (Complex.I * z * u)

/-- `γ_ρ = (ρ − 1/2)/i`. -/
def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

/-- `Re ψ(1/4 + κ/2 + i r/2)`, `ψ = Γ'/Γ` (Mathlib's `Complex.digamma`). -/
def digammaWeight (κ : ℕ) (r : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re

/-- The archimedean term `W^κ_b(α) = (1/2π) ∫ G_{b,α}(r) · Re ψ(1/4 + κ/2 + i r/2) dr`. -/
def archTerm (κ : ℕ) (b α : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, gaussHat b α r * (digammaWeight κ r : ℂ)

variable {q : ℕ} [NeZero q]

/-- `ρ` is a nontrivial zero of `L(s, χ)`: `L(ρ, χ) = 0` and `0 < Re ρ < 1`. `χ.LFunction` is
Mathlib's `DirichletCharacter.LFunction`. -/
def IsNontrivialZeroL (χ : DirichletCharacter ℂ q) (ρ : ℂ) : Prop :=
  χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- The multiplicity `m_ρ`: the order of vanishing of `L(·, χ)` at `ρ`. -/
def zeroMultL (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ := (analyticOrderAt χ.LFunction ρ).toNat

open scoped Classical in
/-- `κ`: `0` if `χ` is even, `1` otherwise. -/
def parity (χ : DirichletCharacter ℂ q) : ℕ := if χ.Even then 0 else 1

/-- The sum over prime powers
`S^χ_b(α) = ∑ₙ Λ(n) n^{-1/2} (χ(n) g(log n) + conj χ(n) g(−log n))`, `g = gauss b α`. -/
def primePowerSum (χ : DirichletCharacter ℂ q) (b α : ℝ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
    * (χ (n : ZMod q) * gauss b α (Real.log n)
      + (starRingEnd ℂ) (χ (n : ZMod q)) * gauss b α (-Real.log n))

/-- The sum over primes
`T^χ_b(α) = ∑_p log p · p^{-1/2} (χ(p) g(log p) + conj χ(p) g(−log p))`, `g = gauss b α`. -/
def primeSum (χ : DirichletCharacter ℂ q) (b α : ℝ) : ℂ :=
  ∑' n : ℕ, (((if n.Prime then Real.log n else 0) / Real.sqrt n : ℝ) : ℂ)
    * (χ (n : ZMod q) * gauss b α (Real.log n)
      + (starRingEnd ℂ) (χ (n : ZMod q)) * gauss b α (-Real.log n))

/-- The arithmetic side `A^χ_b(α) = W^κ_b(α) + log (q/π) − S^χ_b(α)`, `κ = parity χ`. -/
def arithSide (χ : DirichletCharacter ℂ q) (b α : ℝ) : ℂ :=
  archTerm (parity χ) b α + ((Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ) - primePowerSum χ b α

/-- `GRH(χ)`: every zero `s` of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2`. -/
def GRH (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ s : ℂ, χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Closed form of the transform (Section 1 of the paper): `G_{b,α}(z) = √(π/b) · exp (−(z − α)² / (4b))`
for `b > 0`, real `α` and complex `z`.
Source: the paper, as cited in the module docstring; Lean proof:
`GaussianTest.gaussHat_eq` (`GaussianTest.lean`). -/
def GaussHatEq : Prop :=
  ∀ b : ℝ, 0 < b → ∀ (α : ℝ) (z : ℂ),
    gaussHat b α z = (Real.sqrt (Real.pi / b) : ℂ) * Complex.exp (-(z - α) ^ 2 / (4 * b))

/-- Theorem 1, convergence of the archimedean integral: for `κ ∈ {0, 1}`, `b > 0` and real `α`
the integrand of `archTerm κ b α` is integrable.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.integrable_archTerm` (`LGauss/Dirichlet.lean`). -/
def IntegrableArchTerm : Prop :=
  ∀ κ : ℕ, κ ≤ 1 → ∀ b : ℝ, 0 < b → ∀ α : ℝ,
    Integrable (fun r : ℝ => gaussHat b α r * (digammaWeight κ r : ℂ))

/-- Theorem 1, convergence of the series over prime powers: for every Dirichlet character `χ`
modulo `q`, `b > 0` and real `α`, the series defining `primePowerSum χ b α` is summable (for
complex series, `Summable` is absolute convergence).
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.summable_primePowerSum` (`LGauss/Dirichlet.lean`). -/
def SummablePrimePowerSum : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (b : ℝ), 0 < b → ∀ α : ℝ,
    Summable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (χ (n : ZMod q) * gauss b α (Real.log n)
        + (starRingEnd ℂ) (χ (n : ZMod q)) * gauss b α (-Real.log n)))

/-- Theorem 1, convergence of the sum over zeros: for `χ` primitive modulo `q > 1`, `b > 0` and
real `α`, the family `m_ρ · G_{b,α}(γ_ρ)` over the nontrivial zeros `ρ` of `L(s, χ)` is summable.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.summable_zero_sum` (`LGauss/Dirichlet.lean`). -/
def SummableZeroSum : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ b : ℝ, 0 < b → ∀ α : ℝ,
    Summable (fun ρ : {ρ : ℂ | IsNontrivialZeroL χ ρ} =>
      (zeroMultL χ ρ : ℂ) * gaussHat b α (gammaOf ρ))

/-- **Theorem 1 (Gaussian explicit formula).** For `χ` primitive modulo `q > 1`, `b > 0` and real
`α`: `∑_ρ m_ρ · G_{b,α}(γ_ρ) = A^χ_b(α)`, the sum over the nontrivial zeros `ρ` of `L(s, χ)`.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.gaussian_explicit_formula` (`LGauss/Dirichlet.lean`). -/
def GaussianExplicitFormula : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ b : ℝ, 0 < b → ∀ α : ℝ,
    ∑' ρ : {ρ : ℂ | IsNontrivialZeroL χ ρ}, (zeroMultL χ ρ : ℂ) * gaussHat b α (gammaOf ρ)
      = arithSide χ b α

/-- **Theorem 2 (sign criterion).** For `χ` primitive modulo `q > 1`: `GRH χ` holds if and only if
`Re A^χ_b(α) ≥ 0` for all `0 < b ≤ 1` and all real `α`.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.GRH_iff_arithSide_nonneg` (`LGauss/Dirichlet.lean`). -/
def SignCriterion : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    (GRH χ ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (arithSide χ b α).re)

/-- **Theorem 3(a).** For `χ` primitive modulo `q > 1`: under `GRH χ` the two-point inequality
holds for every `b > 0` and all real `α`, `h`.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.twoPoint_of_GRH` (`LGauss/Dirichlet.lean`). -/
def TwoPointOfGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → GRH χ →
    ∀ b : ℝ, 0 < b → ∀ α h : ℝ,
      (arithSide χ b (α + h)).re ^ 2
        ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSide χ b α).re * (arithSide χ b (α + 2 * h)).re

/-- **Theorem 3(b) (two-point criterion).** For `χ` primitive modulo `q > 1`, under the hypothesis
`hseed` that for every `0 < b ≤ 1` there is `α₀` with `Re A^χ_b(α₀) > 0`: `GRH χ` holds if and only
if the two-point inequality holds for all `0 < b ≤ 1` and all real `α`, `h`.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.GRH_iff_twoPoint` (`LGauss/Dirichlet.lean`). -/
def TwoPointCriterion : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    (∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (arithSide χ b α₀).re) →
    (GRH χ ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      (arithSide χ b (α + h)).re ^ 2
        ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSide χ b α).re * (arithSide χ b (α + 2 * h)).re)

/-- **Theorem 4(i).** For `χ` primitive modulo `q > 1`: `GRH χ` holds if and only if for every real
`α` there is `C` with `|A^χ_b(α)| ≤ √(π/b) · C` for all `0 < b ≤ 1`.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.GRH_iff_arithSide_bound` (`LGauss/Dirichlet.lean`). -/
def ArithSideBoundCriterion : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    (GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖arithSide χ b α‖ ≤ Real.sqrt (Real.pi / b) * C)

/-- **Theorem 4(ii).** The same with the sum over prime powers `S^χ_b(α)`.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.GRH_iff_primePowerSum_bound` (`LGauss/Dirichlet.lean`). -/
def PrimePowerSumBoundCriterion : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    (GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖primePowerSum χ b α‖ ≤ Real.sqrt (Real.pi / b) * C)

/-- **Theorem 4(iii).** The same with the sum over primes `T^χ_b(α)`: `GRH χ` holds if and only if
for every real `α` there is `C` with `|T^χ_b(α)| ≤ √(π/b) · C` for all `0 < b ≤ 1`.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.GRH_iff_primeSum_bound` (`LGauss/Dirichlet.lean`). -/
def PrimeSumBoundCriterion : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    (GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖primeSum χ b α‖ ≤ Real.sqrt (Real.pi / b) * C)

/-- Theorem 4, last sentence: for `κ ∈ {0, 1}` there is `C ≥ 0` with
`|W^κ_b(α)| ≤ √(π/b) · C · (9 + 2α²)` for all real `α` and `0 < b ≤ 1`.
Source: the paper, as cited in the module docstring; Lean proof:
`LGauss.norm_archTerm_le` (`LGauss/Dirichlet.lean`). -/
def NormArchTermLe : Prop :=
  ∀ κ : ℕ, κ ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ (α b : ℝ), 0 < b → b ≤ 1 →
      ‖archTerm κ b α‖ ≤ Real.sqrt (Real.pi / b) * (C * (9 + 2 * α ^ 2))

end Statements

end
