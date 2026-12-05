module

public import LGauss.Limit
public import LGauss.Abstract
public import LGauss.Dirichlet
public import LGauss.Product
public import LGauss.Sqrt5

@[expose] public section

/-!
# Gaussian explicit formula and Gaussian criteria for Dirichlet L-functions

* `LGauss.Limit` : passage from compactly supported tests to Gaussians (zero side, prime side,
  archimedean side).
* `LGauss.Abstract` : Gaussian explicit formula and the three criteria for a zero configuration.
* `LGauss.Dirichlet` : primitive Dirichlet characters modulo `q > 1`.
* `LGauss.Product` : two zero configurations together; the zeta side.
* `LGauss.Sqrt5` : `ζ(s) · L(s, χ₅)`.
-/
