module

public import Mathlib
import LGauss

/-!
# Solution: Gaussian explicit formula and Gaussian criteria for Dirichlet L-functions

The definitions and the statements are the text of `Challenge.lean`. Each proof is the theorem of
the same name in the proof modules (namespace `LGauss`, files `LGauss/Dirichlet.lean` and
`GaussianTest.lean`), whose statement uses definitions with the same bodies
(`GaussianTest.gauss`, `GaussianTest.gaussHat`, `Zeta23.gammaOf`, `Zeta23.ThmE.IsNontrivialZeroL`,
`Zeta23.ThmE.zeroMultL`, `Zeta23.ThmE.parity`, `LGauss.archTerm`, `LGauss.primePowerSum`,
`LGauss.primeSum`, `LGauss.arithSide`, `LGauss.GRH`); the statements are definitionally equal.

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
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LFunctionGaussian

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
for `b > 0`, real `α` and complex `z`. -/
theorem gaussHat_eq {b : ℝ} (hb : 0 < b) (α : ℝ) (z : ℂ) :
    gaussHat b α z = (Real.sqrt (Real.pi / b) : ℂ) * Complex.exp (-(z - α) ^ 2 / (4 * b)) :=
  GaussianTest.gaussHat_eq hb α z

/-- Theorem 1, convergence of the archimedean integral: for `κ ∈ {0, 1}`, `b > 0` and real `α`
the integrand of `archTerm κ b α` is integrable. -/
theorem integrable_archTerm {κ : ℕ} (hκ : κ ≤ 1) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Integrable (fun r : ℝ => gaussHat b α r * (digammaWeight κ r : ℂ)) :=
  LGauss.integrable_archTerm hκ hb α

omit [NeZero q] in
/-- Theorem 1, convergence of the series over prime powers: for every Dirichlet character `χ`
modulo `q`, `b > 0` and real `α`, the series defining `primePowerSum χ b α` is summable (for
complex series, `Summable` is absolute convergence). -/
theorem summable_primePowerSum (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (χ (n : ZMod q) * gauss b α (Real.log n)
        + (starRingEnd ℂ) (χ (n : ZMod q)) * gauss b α (-Real.log n))) :=
  LGauss.summable_primePowerSum χ hb α

/-- Theorem 1, convergence of the sum over zeros: for `χ` primitive modulo `q > 1`, `b > 0` and
real `α`, the family `m_ρ · G_{b,α}(γ_ρ)` over the nontrivial zeros `ρ` of `L(s, χ)` is summable. -/
theorem summable_zero_sum (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive)
    {b : ℝ} (hb : 0 < b) (α : ℝ) :
    Summable (fun ρ : {ρ : ℂ | IsNontrivialZeroL χ ρ} =>
      (zeroMultL χ ρ : ℂ) * gaussHat b α (gammaOf ρ)) :=
  LGauss.summable_zero_sum hq hprim hb α

/-- **Theorem 1 (Gaussian explicit formula).** For `χ` primitive modulo `q > 1`, `b > 0` and real
`α`: `∑_ρ m_ρ · G_{b,α}(γ_ρ) = A^χ_b(α)`, the sum over the nontrivial zeros `ρ` of `L(s, χ)`. -/
theorem gaussian_explicit_formula (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive)
    {b : ℝ} (hb : 0 < b) (α : ℝ) :
    ∑' ρ : {ρ : ℂ | IsNontrivialZeroL χ ρ}, (zeroMultL χ ρ : ℂ) * gaussHat b α (gammaOf ρ)
      = arithSide χ b α :=
  LGauss.gaussian_explicit_formula hq hprim hb α

/-- **Theorem 2 (sign criterion).** For `χ` primitive modulo `q > 1`: `GRH χ` holds if and only if
`Re A^χ_b(α) ≥ 0` for all `0 < b ≤ 1` and all real `α`. -/
theorem GRH_iff_arithSide_nonneg (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (arithSide χ b α).re :=
  LGauss.GRH_iff_arithSide_nonneg hq hprim

/-- **Theorem 3(a).** For `χ` primitive modulo `q > 1`: under `GRH χ` the two-point inequality
holds for every `b > 0` and all real `α`, `h`. -/
theorem twoPoint_of_GRH (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive)
    (hG : GRH χ) {b : ℝ} (hb : 0 < b) (α h : ℝ) :
    (arithSide χ b (α + h)).re ^ 2
      ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSide χ b α).re * (arithSide χ b (α + 2 * h)).re :=
  LGauss.twoPoint_of_GRH hq hprim hG hb α h

/-- **Theorem 3(b) (two-point criterion).** For `χ` primitive modulo `q > 1`, under the hypothesis
`hseed` that for every `0 < b ≤ 1` there is `α₀` with `Re A^χ_b(α₀) > 0`: `GRH χ` holds if and only
if the two-point inequality holds for all `0 < b ≤ 1` and all real `α`, `h`. -/
theorem GRH_iff_twoPoint (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive)
    (hseed : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ α₀ : ℝ, 0 < (arithSide χ b α₀).re) :
    GRH χ ↔ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α h : ℝ,
      (arithSide χ b (α + h)).re ^ 2
        ≤ Real.exp (h ^ 2 / (2 * b)) * (arithSide χ b α).re * (arithSide χ b (α + 2 * h)).re :=
  LGauss.GRH_iff_twoPoint hq hprim hseed

/-- **Theorem 4(i).** For `χ` primitive modulo `q > 1`: `GRH χ` holds if and only if for every real
`α` there is `C` with `|A^χ_b(α)| ≤ √(π/b) · C` for all `0 < b ≤ 1`. -/
theorem GRH_iff_arithSide_bound (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖arithSide χ b α‖ ≤ Real.sqrt (Real.pi / b) * C :=
  LGauss.GRH_iff_arithSide_bound hq hprim

/-- **Theorem 4(ii).** The same with the sum over prime powers `S^χ_b(α)`. -/
theorem GRH_iff_primePowerSum_bound (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖primePowerSum χ b α‖ ≤ Real.sqrt (Real.pi / b) * C :=
  LGauss.GRH_iff_primePowerSum_bound hq hprim

/-- **Theorem 4(iii).** The same with the sum over primes `T^χ_b(α)`: `GRH χ` holds if and only if
for every real `α` there is `C` with `|T^χ_b(α)| ≤ √(π/b) · C` for all `0 < b ≤ 1`. -/
theorem GRH_iff_primeSum_bound (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive) :
    GRH χ ↔ ∀ α : ℝ, ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖primeSum χ b α‖ ≤ Real.sqrt (Real.pi / b) * C :=
  LGauss.GRH_iff_primeSum_bound hq hprim

/-- Theorem 4, last sentence: for `κ ∈ {0, 1}` there is `C ≥ 0` with
`|W^κ_b(α)| ≤ √(π/b) · C · (9 + 2α²)` for all real `α` and `0 < b ≤ 1`. -/
theorem norm_archTerm_le {κ : ℕ} (hκ : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α b : ℝ), 0 < b → b ≤ 1 →
      ‖archTerm κ b α‖ ≤ Real.sqrt (Real.pi / b) * (C * (9 + 2 * α ^ 2)) :=
  LGauss.norm_archTerm_le hκ

end LFunctionGaussian

end
