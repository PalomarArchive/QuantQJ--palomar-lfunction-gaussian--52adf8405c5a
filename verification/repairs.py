#!/usr/bin/env python3
"""The edits that are not mechanical (PORTING.md, "Non-mechanical changes"), applied to the output
of port.py. Usage: repairs.py <this repository>. Each entry: file, old text, new text, number of
occurrences; the script stops if the old text does not occur exactly that many times."""
import os, sys
dst = sys.argv[1]
POS_OLD = '(Real.continuousAt_log (by positivity))'
POS_NEW = '(Real.continuousAt_log (by simp only [id_eq]; positivity))'
R = [
 # imports that Mathlib v4.35.0 no longer provides transitively
 ('Zeta23/FromPNTPlus/EulerMaclaurin.lean', 'public import Mathlib.NumberTheory.AbelSummation\n',
  'public import Mathlib.NumberTheory.AbelSummation\npublic import Mathlib.MeasureTheory.Function.Floor\n', 1),
 ('Zeta23/FromPNTPlus/Mertens.lean', 'public import Mathlib.Algebra.Group.Submonoid.BigOperators\n',
  'public import Mathlib.Algebra.Group.Submonoid.BigOperators\npublic import Mathlib.Algebra.Order.Floor.Semifield\n', 1),
 ('Zeta23/FromPNTPlus/StrongPNTPrefix.lean', 'public import Mathlib.Analysis.Complex.BorelCaratheodory\n',
  'public import Mathlib.Analysis.Complex.BorelCaratheodory\npublic import Mathlib.Analysis.Complex.RemovableSingularity\n', 1),
 ('Zeta23/FromPNTPlus/ZetaBounds.lean', 'public import Mathlib.NumberTheory.LSeries.Nonvanishing\n',
  'public import Mathlib.NumberTheory.LSeries.Nonvanishing\npublic import Mathlib.Analysis.PSeriesComplex\n', 1),
 ('Zeta23/GammaFacts/StirlingVert.lean', 'public import Mathlib.Analysis.PSeries\n',
  'public import Mathlib.Analysis.PSeries\npublic import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv\n', 1),
 # the tactic `additive_combination` (file Tactic/AdditiveCombination.lean, not copied)
 ('Zeta23/FromPNTPlus/ResidueCalcOnRectangles.lean', 'public import Zeta23.FromPNTPlus.Tactic.AdditiveCombination\n', '', 1),
 ('Zeta23/FromPNTPlus/ResidueCalcOnRectangles.lean', '  additive_combination h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈',
  '  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈', 1),
 # `logDeriv_mul` / `logDeriv_prod` are now stated for `f * g` / `∏ i ∈ s, f i`; the `fun` forms have new names
 ('Zeta23/Analytic/RectangleLogDeriv.lean', 'rw [e1, logDeriv_mul (f :=', 'rw [e1, logDeriv_fun_mul (f :=', 1),
 ('Zeta23/Analytic/RectangleLogDeriv.lean', 'rw [hF, logDeriv_mul (f :=', 'rw [hF, logDeriv_fun_mul (f :=', 1),
 ('Zeta23/RvM/GammaSide.lean', 'rw [e, logDeriv_mul (f :=', 'rw [e, logDeriv_fun_mul (f :=', 1),
 ('Zeta23/ThmE/CountByIntegralChi.lean', 'rw [logDeriv_mul (f :=', 'rw [logDeriv_fun_mul (f :=', 1),
 ('Zeta23/ThmE/CountByIntegralChi.lean', 'rw [e1, logDeriv_mul (f :=', 'rw [e1, logDeriv_fun_mul (f :=', 1),
 ('Zeta23/ThmE/GammaSideChi.lean', 'rw [e, logDeriv_mul (f :=', 'rw [e, logDeriv_fun_mul (f :=', 1),
 ('Zeta23/WeilEF/GammaRBracket.lean', 'rw [hfun, logDeriv_mul s', 'rw [hfun, logDeriv_fun_mul s', 1),
 ('Zeta23/WeilEF/Landau.lean', 'rw [logDeriv_prod (f := fun ρ w', 'rw [logDeriv_fun_prod (f := fun ρ w', 1),
 # `Finset.prod_le_prod` / `Finset.prod_le_one` for ordered semirings are now `…₀`
 ('Zeta23/FromPNTPlus/StrongPNTPrefix.lean', 'apply Finset.prod_le_prod\n', 'apply Finset.prod_le_prod₀\n', 2),
 ('Zeta23/WeilEF/Landau.lean', 'refine Finset.prod_le_prod (fun', 'refine Finset.prod_le_prod₀ (fun', 1),
 ('Zeta23/WeilEF/Landau.lean', 'refine Finset.prod_le_one (fun', 'refine Finset.prod_le_one₀ (fun', 1),
 # the side goal is now `id τ / (2 * π) ≠ 0`
 ('Zeta23/GammaFacts/IntMu.lean', POS_OLD, POS_NEW, 4),
 ('Zeta23/ThmE/IntMuChi.lean', POS_OLD, POS_NEW, 2),
 # `field_simp; ring` no longer closes this identity
 ('Zeta23/FromPNTPlus/StrongPNTPrefix.lean', '''      4 * M * (R + r) ^ 2 / (R - r) ^ 3 := by field_simp; ring
''', '''      4 * M * (R + r) ^ 2 / (R - r) ^ 3 := by
    rw [div_eq_div_iff (mul_ne_zero (by linarith) (pow_ne_zero _ (by linarith)))
      (pow_ne_zero _ (by linarith))]
    ring
''', 1),
]
for path, old, new, count in R:
    p = os.path.join(dst, path); s = open(p, encoding='utf-8').read()
    assert s.count(old) == count, (path, old, s.count(old))
    open(p, 'w', encoding='utf-8').write(s.replace(old, new))
print('applied', len(R), 'entries,', sum(r[3] for r in R), 'edit sites, in', len(set(r[0] for r in R)), 'files')
