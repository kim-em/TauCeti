/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import scripts.DocRoles

set_option doc.verso true

/-!
# Points killed by $`3` on the projective Weierstrass model

Let $`W` be an elliptic Weierstrass curve over a commutative ring $`R`, with projective model
$`E = \operatorname{projModel}(W)` over $`\operatorname{Spec} R`, and let $`(x, y)` be a solution of
the affine Weierstrass equation over $`R`. This file shows that the point $`P = [x : y : 1]` of $`E`
with values in $`R` is killed by multiplication by $`3`, as a morphism
$`\operatorname{Spec} R \longrightarrow E`, exactly when $`x` is a root of the $`3`-division
polynomial $`\Psi_3 = 3X^4 + b_2X^3 + 3b_4X^2 + 3b_6X + b_8`
({forward}`WeierstrassCurve.projModelAffinePoint_projModelMulBy_three_eq_projModelZero_iff`).

No hypothesis on $`R` is needed. In particular $`R` may be nonreduced, so the statement is an
equality of morphisms of schemes and not merely of their values at the points of
$`\operatorname{Spec} R`. The pointwise statement, that $`3P` misses the zero section over a point
$`s` of $`\operatorname{Spec} R` exactly when $`\Psi_3(x) \notin s`, is
{name}`WeierstrassCurve.projModelAffinePoint_projModelMulBy_ne_projModelZero_iff`.

The proof computes $`2P` on homogeneous coordinates. Write $`\psi_2 = 2y + a_1x + a_3`. If $`\psi_2`
is a unit of $`R`, the second Bosma–Lenstra addition law, whose diagonal is the doubling formula
{name}`WeierstrassCurve.Projective.dblXYZ`, computes the addition morphism at $`(P, P)`
({name}`WeierstrassCurve.lift_projModelPoint_additionMorphism_of_isUnit_dblAddXYZ`), and on the
curve

  $`\operatorname{dblXYZ}[x : y : 1] = \psi_2^3 \cdot [x : -y - a_1 x - a_3 : 1] - \Psi_3(x) \cdot [\psi_2 : W_X(x, y) - a_1 \psi_2 : 0]`,

where $`W_X = a_1y - (3x^2 + 2a_2x + a_4)` is the partial derivative of the Weierstrass equation in
$`x`. The first term represents $`-P`, so $`2P = -P`, equivalently $`3P = 0`, exactly when
$`\Psi_3(x) = 0`. The unit hypothesis on $`\psi_2` costs nothing. If $`3P = 0`, then $`2P = -P`
misses the zero section everywhere, which makes $`\psi_2` a unit
({name}`WeierstrassCurve.isUnit_evalEval_ψ_iff`). Conversely, $`\Psi_3(x) = 0` makes $`\psi_2` a
unit on an elliptic curve ({name}`WeierstrassCurve.isUnit_evalEval_ψ₂_of_eval_Ψ₃_eq_zero`).

This is the scheme-theoretic counterpart, over an arbitrary base ring, of the equation-level
description of points of order $`3` as the points with $`\Psi_3(x) = 0`. It identifies the condition
$`\Psi_3(x) = 0` in the equation-level description of a basis of the $`3`-torsion
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.LevelThreeNormalForm")}`WeierstrassCurve.IsThreeTorsionBasis`),
on which the level-three normal form rests, with the scheme-theoretic condition $`3P = 0`.

## Main results

* {forward}`WeierstrassCurve.projModelAffinePoint_projModelMulBy_three_eq_projModelZero_iff`: the
  point $`[x : y : 1]` is killed by $`3` if and only if $`\Psi_3(x) = 0`.

The two equation-level inputs are {name}`WeierstrassCurve.Projective.dblXYZ_some`, the doubling
formula at $`[x : y : 1]` displayed above, and
{name}`WeierstrassCurve.isUnit_evalEval_ψ₂_of_eval_Ψ₃_eq_zero`.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], Exercise 3.7, for
  the division polynomials and the points of order $`3`.
* W. Bosma and H. W. Lenstra, Jr., _Complete systems of two addition laws for elliptic curves_,
  J. Number Theory 53 (1995), 229–240.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj Polynomial

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] {W : WeierstrassCurve R} [W.IsElliptic]

-- If `ψ₂(x, y)` is a unit, then `2P = -P` exactly when `Ψ₃(x) = 0`.
private theorem projModelAffinePoint_projModelMulBy_two_eq_projModelNeg_iff {x y : R}
    (h : W.toAffine.Equation x y) (hψ₂ : IsUnit (W.ψ₂.evalEval x y)) :
    W.projModelAffinePoint h ≫ W.projModelMulBy 2 = W.projModelAffinePoint h ≫ W.projModelNeg ↔
      W.Ψ₃.eval x = 0 := by
  rw [projModelAffinePoint_projModelNeg,
    projModelAffinePoint_projModelMulBy_two_eq_iff h hψ₂ ((W.toAffine.equation_neg x y).mpr h),
    Projective.dblXYZ_some h]
  refine ⟨fun hu ↦ ?_, fun h₃ ↦ by simp [h₃]⟩
  have hx := congrFun hu 0
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at hx
  exact hψ₂.mul_left_eq_zero.mp (by linear_combination -hx)

/-- *Points killed by $`3`.* Let {lean}`W` be an elliptic Weierstrass curve over a commutative ring
{lean}`R` and $`(x, y)` a solution of its affine equation over {lean}`R`. The point $`[x : y : 1]`
of the projective model with values in {lean}`R` is killed by multiplication by $`3`, as a morphism
$`\operatorname{Spec} R \longrightarrow \operatorname{projModel}(W)`, if and only if {lean}`x` is a
root of the $`3`-division polynomial {name}`Ψ₃`. -/
theorem projModelAffinePoint_projModelMulBy_three_eq_projModelZero_iff {x y : R}
    (h : W.toAffine.Equation x y) :
    W.projModelAffinePoint h ≫ W.projModelMulBy 3 = W.projModelZero ↔ W.Ψ₃.eval x = 0 := by
  rw [show (3 : ℤ) = 2 + 1 by norm_num,
    comp_projModelMulBy_add_one_eq_projModelZero_iff (projModelAffinePoint_projModelOver h)]
  refine ⟨fun h₂ ↦ (projModelAffinePoint_projModelMulBy_two_eq_projModelNeg_iff h ?_).mp h₂,
    fun h₃ ↦ (projModelAffinePoint_projModelMulBy_two_eq_projModelNeg_iff h
      (isUnit_evalEval_ψ₂_of_eval_Ψ₃_eq_zero h h₃)).mpr h₃⟩
  -- `2P = -P` misses the zero section everywhere, so `ψ₂(x, y)` is a unit
  rw [← ψ_two, isUnit_evalEval_ψ_iff h 2, h₂, projModelAffinePoint_projModelNeg]
  exact fun s ↦ (ne_projModelZero_iff_mem_basicOpen (by simp) s).mpr
    (projModelAffinePoint_mem_basicOpen _ s)

end WeierstrassCurve
