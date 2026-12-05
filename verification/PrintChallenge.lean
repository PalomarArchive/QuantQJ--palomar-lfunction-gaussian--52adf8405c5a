module

import Challenge

/-! Prints, fully elaborated, the definitions and the types of the theorems of `Challenge.lean`.
Run: `lake env lean verification/PrintChallenge.lean`. The two printouts are compared in
`verification/README.md`. -/

set_option pp.all true
#print LFunctionGaussian.gauss
#print LFunctionGaussian.gaussHat
#print LFunctionGaussian.gammaOf
#print LFunctionGaussian.digammaWeight
#print LFunctionGaussian.archTerm
#print LFunctionGaussian.IsNontrivialZeroL
#print LFunctionGaussian.zeroMultL
#print LFunctionGaussian.parity
#print LFunctionGaussian.primePowerSum
#print LFunctionGaussian.primeSum
#print LFunctionGaussian.arithSide
#print LFunctionGaussian.GRH
#check @LFunctionGaussian.gaussHat_eq
#check @LFunctionGaussian.integrable_archTerm
#check @LFunctionGaussian.summable_primePowerSum
#check @LFunctionGaussian.summable_zero_sum
#check @LFunctionGaussian.gaussian_explicit_formula
#check @LFunctionGaussian.GRH_iff_arithSide_nonneg
#check @LFunctionGaussian.twoPoint_of_GRH
#check @LFunctionGaussian.GRH_iff_twoPoint
#check @LFunctionGaussian.GRH_iff_arithSide_bound
#check @LFunctionGaussian.GRH_iff_primePowerSum_bound
#check @LFunctionGaussian.GRH_iff_primeSum_bound
#check @LFunctionGaussian.norm_archTerm_le
