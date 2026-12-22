/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
public import TauCeti.RingTheory.Derivation.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The gauge action of the general linear group on connection matrices

For $`G = \operatorname{GL}_n` the tangent space at the identity is the matrix algebra
({name}`TauCeti.GeneralLinear.tangentMatrix`). This file computes the logarithmic derivative and the
gauge action of points of $`\operatorname{GL}_n` ({name}`Derivation.pointRightLogDeriv`,
{name}`Derivation.pointGauge`) in these terms: along a derivation $`D` of $`B`, the logarithmic
derivative of $`g \in \operatorname{GL}_n(B)` is the matrix $`(Dg)\, g^{-1}`, and the gauge action
on tangent matrices is the classical $`g M g^{-1} - (Dg)\, g^{-1}` of
{name}`Derivation.matrixGauge`. So the gauge action defined intrinsically from the Hopf algebra
recovers the gauge action on connection matrices.

## Main results

* {forward}`TauCeti.GeneralLinear.tangentMatrix_pointRightLogDeriv`:
  $`\operatorname{dlog}(g) = (Dg)\, g^{-1}`.
* {forward}`TauCeti.GeneralLinear.tangentMatrix_pointGauge`: the gauge action of
  $`\operatorname{GL}_n` is $`g M g^{-1} - (Dg)\, g^{-1}`.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (n : ℕ) (D : Derivation R B B)

/-- *The logarithmic derivative of a point of $`\operatorname{GL}_n` is the matrix
$`(Dg)\, g^{-1}`.* -/
@[simp]
theorem tangentMatrix_pointRightLogDeriv
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B)) :
    tangentMatrix n (D.pointRightLogDeriv g) = D.matrixRightLogDeriv (pointsMulEquiv n g) := by
  ext i j
  rw [tangentMatrix_apply, Derivation.algEquivSelf_pointRightLogDeriv_apply, ofConv_convMul_apply_X,
    Derivation.matrixRightLogDeriv_def, Matrix.mul_apply, ← map_inv]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Derivation.coeFn_coe, Matrix.map_apply, pointsMulEquiv_apply, pointToGeneralLinear_apply]

/-- *The gauge action of $`\operatorname{GL}_n` on tangent matrices is
$`g M g^{-1} - (Dg)\, g^{-1}`.* -/
@[simp]
theorem tangentMatrix_pointGauge (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B))
    (A : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    tangentMatrix n (D.pointGauge g A) =
      D.matrixGauge (pointsMulEquiv n g) (tangentMatrix n A) := by
  rw [Derivation.pointGauge_def, map_sub, tangentMatrix_adDerivation,
    tangentMatrix_pointRightLogDeriv, Derivation.matrixGauge_eq_conj_sub_matrixRightLogDeriv,
    counitPointsMulEquiv_eq_pointsMulEquiv,
    ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue, MulEquiv.apply_symm_apply]

end TauCeti.GeneralLinear
