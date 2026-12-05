module

public import Statements
public import Solution
public import LGauss

/-!
# Verify

Proves each statement of `Statements.lean` from the proof modules and from `Solution.lean`, proves
that the definitions of `Statements.lean` agree with the copies used by the proof modules and by
`Solution.lean`, and prints the axioms.
-/

@[expose] public section

namespace Verify

/-! ## Bridges: `Statements` and the proof modules -/

theorem bridge_gauss : Statements.gauss = GaussianTest.gauss := rfl

theorem bridge_gaussHat : Statements.gaussHat = GaussianTest.gaussHat := rfl

theorem bridge_gammaOf : Statements.gammaOf = Zeta23.gammaOf := rfl

theorem bridge_digammaWeight : Statements.digammaWeight = LGauss.digammaWeight := rfl

theorem bridge_archTerm : Statements.archTerm = LGauss.archTerm := rfl

theorem bridge_IsNontrivialZeroL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.IsNontrivialZeroL χ = Zeta23.ThmE.IsNontrivialZeroL χ := rfl

theorem bridge_zeroMultL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.zeroMultL χ = Zeta23.ThmE.zeroMultL χ := rfl

theorem bridge_parity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.parity χ = Zeta23.ThmE.parity χ := rfl

theorem bridge_primePowerSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.primePowerSum χ = LGauss.primePowerSum χ := rfl

theorem bridge_primeSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.primeSum χ = LGauss.primeSum χ := rfl

theorem bridge_arithSide {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.arithSide χ = LGauss.arithSide χ := rfl

theorem bridge_GRH {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.GRH χ = LGauss.GRH χ := rfl

/-! ## Bridges: `Statements` and `Solution` (namespace `LFunctionGaussian`) -/

theorem solution_bridge_gauss : Statements.gauss = LFunctionGaussian.gauss := rfl

theorem solution_bridge_gaussHat : Statements.gaussHat = LFunctionGaussian.gaussHat := rfl

theorem solution_bridge_gammaOf : Statements.gammaOf = LFunctionGaussian.gammaOf := rfl

theorem solution_bridge_digammaWeight : Statements.digammaWeight = LFunctionGaussian.digammaWeight := rfl

theorem solution_bridge_archTerm : Statements.archTerm = LFunctionGaussian.archTerm := rfl

theorem solution_bridge_IsNontrivialZeroL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.IsNontrivialZeroL χ = LFunctionGaussian.IsNontrivialZeroL χ := rfl

theorem solution_bridge_zeroMultL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.zeroMultL χ = LFunctionGaussian.zeroMultL χ := rfl

theorem solution_bridge_parity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.parity χ = LFunctionGaussian.parity χ := rfl

theorem solution_bridge_primePowerSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.primePowerSum χ = LFunctionGaussian.primePowerSum χ := rfl

theorem solution_bridge_primeSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.primeSum χ = LFunctionGaussian.primeSum χ := rfl

theorem solution_bridge_arithSide {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.arithSide χ = LFunctionGaussian.arithSide χ := rfl

theorem solution_bridge_GRH {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Statements.GRH χ = LFunctionGaussian.GRH χ := rfl

/-! ## The statements, from the proof modules -/

theorem gaussHat_eq : Statements.GaussHatEq :=
  fun _ hb α z => GaussianTest.gaussHat_eq hb α z

theorem integrable_archTerm : Statements.IntegrableArchTerm :=
  fun _ hκ _ hb α => LGauss.integrable_archTerm hκ hb α

theorem summable_primePowerSum : Statements.SummablePrimePowerSum :=
  fun _ χ _ hb α => LGauss.summable_primePowerSum χ hb α

theorem summable_zero_sum : Statements.SummableZeroSum :=
  fun _ _ _ hq hprim _ hb α => LGauss.summable_zero_sum hq hprim hb α

theorem gaussian_explicit_formula : Statements.GaussianExplicitFormula :=
  fun _ _ _ hq hprim _ hb α => LGauss.gaussian_explicit_formula hq hprim hb α

theorem GRH_iff_arithSide_nonneg : Statements.SignCriterion :=
  fun _ _ _ hq hprim => LGauss.GRH_iff_arithSide_nonneg hq hprim

theorem twoPoint_of_GRH : Statements.TwoPointOfGRH :=
  fun _ _ _ hq hprim hG _ hb α h => LGauss.twoPoint_of_GRH hq hprim hG hb α h

theorem GRH_iff_twoPoint : Statements.TwoPointCriterion :=
  fun _ _ _ hq hprim hseed => LGauss.GRH_iff_twoPoint hq hprim hseed

theorem GRH_iff_arithSide_bound : Statements.ArithSideBoundCriterion :=
  fun _ _ _ hq hprim => LGauss.GRH_iff_arithSide_bound hq hprim

theorem GRH_iff_primePowerSum_bound : Statements.PrimePowerSumBoundCriterion :=
  fun _ _ _ hq hprim => LGauss.GRH_iff_primePowerSum_bound hq hprim

theorem GRH_iff_primeSum_bound : Statements.PrimeSumBoundCriterion :=
  fun _ _ _ hq hprim => LGauss.GRH_iff_primeSum_bound hq hprim

theorem norm_archTerm_le : Statements.NormArchTermLe :=
  fun _ hκ => LGauss.norm_archTerm_le hκ

/-! ## The statements, from `Solution.lean` -/

theorem solution_gaussHat_eq : Statements.GaussHatEq :=
  fun _ hb α z => LFunctionGaussian.gaussHat_eq hb α z

theorem solution_integrable_archTerm : Statements.IntegrableArchTerm :=
  fun _ hκ _ hb α => LFunctionGaussian.integrable_archTerm hκ hb α

theorem solution_summable_primePowerSum : Statements.SummablePrimePowerSum :=
  fun _ χ _ hb α => LFunctionGaussian.summable_primePowerSum χ hb α

theorem solution_summable_zero_sum : Statements.SummableZeroSum :=
  fun _ _ χ hq hprim _ hb α => LFunctionGaussian.summable_zero_sum χ hq hprim hb α

theorem solution_gaussian_explicit_formula : Statements.GaussianExplicitFormula :=
  fun _ _ χ hq hprim _ hb α => LFunctionGaussian.gaussian_explicit_formula χ hq hprim hb α

theorem solution_GRH_iff_arithSide_nonneg : Statements.SignCriterion :=
  fun _ _ χ hq hprim => LFunctionGaussian.GRH_iff_arithSide_nonneg χ hq hprim

theorem solution_twoPoint_of_GRH : Statements.TwoPointOfGRH :=
  fun _ _ χ hq hprim hG _ hb α h => LFunctionGaussian.twoPoint_of_GRH χ hq hprim hG hb α h

theorem solution_GRH_iff_twoPoint : Statements.TwoPointCriterion :=
  fun _ _ χ hq hprim hseed => LFunctionGaussian.GRH_iff_twoPoint χ hq hprim hseed

theorem solution_GRH_iff_arithSide_bound : Statements.ArithSideBoundCriterion :=
  fun _ _ χ hq hprim => LFunctionGaussian.GRH_iff_arithSide_bound χ hq hprim

theorem solution_GRH_iff_primePowerSum_bound : Statements.PrimePowerSumBoundCriterion :=
  fun _ _ χ hq hprim => LFunctionGaussian.GRH_iff_primePowerSum_bound χ hq hprim

theorem solution_GRH_iff_primeSum_bound : Statements.PrimeSumBoundCriterion :=
  fun _ _ χ hq hprim => LFunctionGaussian.GRH_iff_primeSum_bound χ hq hprim

theorem solution_norm_archTerm_le : Statements.NormArchTermLe :=
  fun _ hκ => LFunctionGaussian.norm_archTerm_le hκ

end Verify

#print axioms LFunctionGaussian.gaussHat_eq
#print axioms LFunctionGaussian.integrable_archTerm
#print axioms LFunctionGaussian.summable_primePowerSum
#print axioms LFunctionGaussian.summable_zero_sum
#print axioms LFunctionGaussian.gaussian_explicit_formula
#print axioms LFunctionGaussian.GRH_iff_arithSide_nonneg
#print axioms LFunctionGaussian.twoPoint_of_GRH
#print axioms LFunctionGaussian.GRH_iff_twoPoint
#print axioms LFunctionGaussian.GRH_iff_arithSide_bound
#print axioms LFunctionGaussian.GRH_iff_primePowerSum_bound
#print axioms LFunctionGaussian.GRH_iff_primeSum_bound
#print axioms LFunctionGaussian.norm_archTerm_le
#print axioms Verify.gaussHat_eq
#print axioms Verify.integrable_archTerm
#print axioms Verify.summable_primePowerSum
#print axioms Verify.summable_zero_sum
#print axioms Verify.gaussian_explicit_formula
#print axioms Verify.GRH_iff_arithSide_nonneg
#print axioms Verify.twoPoint_of_GRH
#print axioms Verify.GRH_iff_twoPoint
#print axioms Verify.GRH_iff_arithSide_bound
#print axioms Verify.GRH_iff_primePowerSum_bound
#print axioms Verify.GRH_iff_primeSum_bound
#print axioms Verify.norm_archTerm_le
#print axioms Verify.solution_gaussHat_eq
#print axioms Verify.solution_integrable_archTerm
#print axioms Verify.solution_summable_primePowerSum
#print axioms Verify.solution_summable_zero_sum
#print axioms Verify.solution_gaussian_explicit_formula
#print axioms Verify.solution_GRH_iff_arithSide_nonneg
#print axioms Verify.solution_twoPoint_of_GRH
#print axioms Verify.solution_GRH_iff_twoPoint
#print axioms Verify.solution_GRH_iff_arithSide_bound
#print axioms Verify.solution_GRH_iff_primePowerSum_bound
#print axioms Verify.solution_GRH_iff_primeSum_bound
#print axioms Verify.solution_norm_archTerm_le

-- Theorem 5 of the paper (ζ(s)·L(s, χ₅)) and the other theorems listed in README.md: not part of
-- the compared statements; their axioms are printed here from the proof modules.

#print axioms LGauss.zeros_stripFamily
#print axioms LGauss.GRH_iff_im_eq_zero
#print axioms LGauss.GRH_of_twoPoint
#print axioms LGauss.zeta_gaussian_explicit_formula
#print axioms LGauss.χ₅_isPrimitive
#print axioms LGauss.χ₅_even
#print axioms LGauss.zerosK_stripFamily
#print axioms LGauss.gaussian_explicit_formula_K
#print axioms LGauss.RHzetaL5_iff_arithSideK_nonneg
#print axioms LGauss.twoPoint_of_RHzetaL5
#print axioms LGauss.RHzetaL5_of_twoPoint
#print axioms LGauss.RHzetaL5_iff_twoPoint
#print axioms LGauss.RHzetaL5_iff_arithSideK_bound
#print axioms LGauss.RHzetaL5_iff_pole_primeSumK_bound
