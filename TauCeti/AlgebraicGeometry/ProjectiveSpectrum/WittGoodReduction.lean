/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GoodReduction.Witt
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective spaces over $`\mathbb{Q}` have everywhere Witt good reduction

For a finite-dimensional $`\mathbb{Q}`-vector space $`V`, the projective space
$`\operatorname{Proj}(\operatorname{Sym} V)` over $`\mathbb{Q}` is the generic fibre of the
projective space
$`\mathbb{P}^{n-1}_{\mathbb{Z}} = \operatorname{Proj}(\operatorname{Sym} \mathbb{Z}^n)` with
$`n = \dim V`, which is smooth ({name}`TauCeti.SymmetricAlgebra.instSmoothProjToSpec`) and proper
over $`\mathbb{Z}`. Hence $`\operatorname{Proj}(\operatorname{Sym} V)` has Witt good reduction at
every prime ({forward}`TauCeti.SymmetricAlgebra.hasEverywhereWittGoodReduction_proj`). This covers
$`\mathbb{P}^n_{\mathbb{Q}}` for every $`n \ge 0`, and also the empty scheme for $`V = 0`.

Since $`\mathbb{P}^n_{\mathbb{Q}}` has the nonzero Hodge groups $`H^i(\mathbb{P}^n, \Omega^i)` for
$`i \le n`, the vanishing of $`H^j(X, \Omega^i)` in low degrees for smooth proper
$`\mathbb{Q}`-schemes with everywhere good reduction can only hold for $`i \ne j`.

## References

* J.-M. Fontaine, _Schémas propres et lisses sur Z_, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; Theorem 1 and Remark (a).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

/-- *Projective spaces over $`\mathbb{Q}` have everywhere Witt good reduction.* For a
finite-dimensional $`\mathbb{Q}`-vector space {lean}`V`, the projective space
$`\operatorname{Proj}(\operatorname{Sym} V)` is the generic fibre of the smooth proper
$`\mathbb{Z}`-scheme $`\operatorname{Proj}(\operatorname{Sym} \mathbb{Z}^n)` (that is,
$`\mathbb{P}^{n-1}_{\mathbb{Z}}`), $`n = \dim V`, so it has Witt good reduction at every prime. -/
theorem hasEverywhereWittGoodReduction_proj (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] :
    HasEverywhereWittGoodReduction (Proj (homogeneousSubmodule ℚ V) ↘ Spec (.of ℚ)) := by
  let n := Module.finrank ℚ V
  -- the coordinates of `ℙⁿ_ℤ` become coordinates of `Proj (Sym V)` after extending scalars to `ℚ`
  let e : ℚ ⊗[ℤ] (Fin n → ℤ) ≃ₗ[ℚ] V :=
    (TensorProduct.piScalarRight ℤ ℚ ℚ (Fin n)).trans (Module.finBasis ℚ V).equivFun.symm
  rw [over_eq_projToSpec,
    hasEverywhereWittGoodReduction_iff_of_iso (Proj.symmetricAlgebraMapIso ℚ e)
      (Proj.symmetricAlgebraMapIso_hom_projToSpec ℚ e)]
  exact .of_int (projToSpec ℤ (Fin n → ℤ)) _
    (Proj.isPullback_symmetricAlgebra_baseChange ℤ ℚ (Fin n → ℤ))

end TauCeti.SymmetricAlgebra
