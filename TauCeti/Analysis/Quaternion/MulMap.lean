/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Algebra.Quaternion.MulMatrix
import TauCeti.Analysis.Normed.Operator.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of bounded quaternion multiplication

For a quaternion $`a`, left multiplication $`L_a`, given by {name}`ContinuousLinearMap.mul` over
$`\mathbb{R}` and $`\mathbb{H}` applied to $`a`, and right multiplication $`R_a`, given by
{name}`ContinuousLinearMap.flip` of {name}`ContinuousLinearMap.mul`
over $`\mathbb{R}` and $`\mathbb{H}`, applied to $`a`, are the real-linear maps
$`q \mapsto a \cdot q` and $`q \mapsto q \cdot a` of the four-dimensional real space $`\mathbb{H}`;
they are the real Fréchet derivatives of functions with a right, respectively left, quotient
derivative. Both have determinant $`\|a\|^4`, the square of
{forward_lean (ns := Quaternion)}`normSq a = ‖a‖ ^ 2`: this is the Jacobian of the linear changes of
variables $`q \mapsto a \cdot q` and $`q \mapsto q \cdot a` of $`\mathbb{H}`, nonnegative for every
$`a`.

The remaining identities for these maps hold in every normed algebra and are stated there: the
composition rules $`L_{ab} = L_a \circ L_b` and $`R_{ab} = R_b \circ R_a`
({name}`ContinuousLinearMap.mul_apply_mul`, {name}`ContinuousLinearMap.flip_mul_apply_mul`), the
commutation of $`L_a` with $`R_b` ({name}`ContinuousLinearMap.commute_mul_apply_flip_mul_apply`),
the inverses $`L_a^{-1} = L_{a^{-1}}` and $`R_a^{-1} = R_{a^{-1}}`
({name}`ContinuousLinearMap.inverse_mul_apply`, {name}`ContinuousLinearMap.inverse_flip_mul_apply`),
and the operator norms $`\|L_a\| = \|R_a\| = \|a\|` ({name}`ContinuousLinearMap.opNorm_mul_apply`,
{name}`ContinuousLinearMap.opNorm_mul_flip_apply_of_normOneClass`; since $`\mathbb{H}` is also a
C⋆-ring, Mathlib's
{name (scope := "Mathlib.Analysis.CStarAlgebra.Unitization")}`ContinuousLinearMap.opNorm_mul_flip_apply`
gives the latter too). Pointwise, $`\|a \cdot q\| = \|a\| \cdot \|q\|` and
$`\|q \cdot a\| = \|q\| \cdot \|a\|` are {name}`norm_mul`.

## Main results

* {forward}`Quaternion.det_mul_apply`: $`\det L_a = \|a\|^4`.
* {forward}`Quaternion.det_flip_mul_apply`: $`\det R_a = \|a\|^4`.

## References

* Igor Frenkel and Matvei Libine, _Quaternionic analysis, representation theory and physics_,
  Adv. Math. 218 (2008), arXiv:0711.2699v5, §2.1, for the multiplicativity of the norm.
-/

public section

open scoped Quaternion

namespace Quaternion

/-- The determinant of the real-linear map $`q \mapsto a \cdot q` of $`\mathbb{H}` is $`\|a\|^4`. -/
theorem det_mul_apply (a : ℍ) : (ContinuousLinearMap.mul ℝ ℍ a).det = ‖a‖ ^ 4 := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_mul_eq_mulLeft, det_mulLeft,
    normSq_eq_norm_mul_self]
  ring

/-- The determinant of the real-linear map $`q \mapsto q \cdot a` of $`\mathbb{H}` is $`\|a\|^4`. -/
theorem det_flip_mul_apply (a : ℍ) : ((ContinuousLinearMap.mul ℝ ℍ).flip a).det = ‖a‖ ^ 4 := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_flip_mul_eq_mulRight, det_mulRight,
    normSq_eq_norm_mul_self]
  ring

end Quaternion
