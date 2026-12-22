/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
import TauCeti.Algebra.Algebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of the constant group $`\mathbb{Z}/2\mathbb{Z}`

Let $`R` be a commutative ring and $`A` a commutative $`R`-algebra. A point of the constant group
$`\mathbb{Z}/2\mathbb{Z}` with values in $`A` is an algebra map
$`(\mathbb{Z}/2\mathbb{Z} \to R) \to A`. It is determined by the image $`e` of the indicator
function $`\delta` of the nontrivial element, an idempotent of $`A`, and every idempotent arises:
the point attached to $`e` sends a function $`f` to $`f(0)(1 - e) + f(1)e`. So the points of
$`\mathbb{Z}/2\mathbb{Z}` with values in $`A` are the idempotents of $`A`
({forward}`TauCeti.ConstantGroup.zmodTwoPointsEquiv`). Under this identification the convolution
product of points is the exclusive or $`(e, e') \mapsto e + e' - 2 e e'` of idempotents, their
symmetric difference in the Boolean algebra of idempotents of $`A`, and the identity point is the
idempotent $`0`.

Constant groups are attached to groups written multiplicatively, so $`\mathbb{Z}/2\mathbb{Z}`
appears as {lean}`Multiplicative (ZMod 2)`, with nontrivial element {lean}`Multiplicative.ofAdd 1`.

## Main definitions

* {forward}`TauCeti.ConstantGroup.zmodTwoPointsEquiv`: the points of $`\mathbb{Z}/2\mathbb{Z}` with
  values in $`A` are the idempotents of $`A`.

## Main results

* {forward}`TauCeti.ConstantGroup.zmodTwo_point_ext`: a point of $`\mathbb{Z}/2\mathbb{Z}` is
  determined by its value on $`\delta`.
* {forward}`TauCeti.ConstantGroup.coe_zmodTwoPointsEquiv_mul`: the product of two points is the
  exclusive or of their idempotents.
* {forward}`TauCeti.ConstantGroup.coe_zmodTwoPointsEquiv_one`: the identity point is the idempotent
  $`0`.

## Implementation notes

Mathlib makes the subtype of idempotents of a commutative ring, the elements satisfying
{name}`IsIdempotentElem`, a Boolean algebra, but gives it no group structure for the symmetric
difference. So the identification is an {name}`Equiv` onto that subtype, together with the
formulas for the product and the identity point, rather than a {name}`MulEquiv`. The point
attached to an idempotent is the algebra map of {name}`AlgHom.prodEquivIsIdempotentElem` out of
$`R \times R`, after the values at the two elements.

## References

* B. Conrad, _Reductive group schemes_, Appendix C, (C.2.2) on p. 313: the constant group
  $`(\mathbb{Z}/2\mathbb{Z})_S` is the target of the Dickson invariant.
-/

public section

open WithConv

namespace TauCeti.ConstantGroup

universe u w

/-- The nontrivial element of `ℤ/2ℤ`, written multiplicatively. -/
local notation "τ" => Multiplicative.ofAdd (1 : ZMod 2)

variable (R : Type u) [CommRing R] {A : Type w} [CommRing A] [Algebra R A]

private theorem eq_one_or_eq_tau (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = τ := by
  revert x
  decide

private theorem one_ne_tau : (1 : Multiplicative (ZMod 2)) ≠ τ := by
  decide

/-- The indicator function of the identity of $`\mathbb{Z}/2\mathbb{Z}` is $`1 - \delta`. -/
private theorem delta_one :
    delta R (Multiplicative (ZMod 2)) 1 = 1 - delta R (Multiplicative (ZMod 2)) τ := by
  apply (functionAlgEquiv R (Multiplicative (ZMod 2))).injective
  funext x
  rcases eq_one_or_eq_tau x with rfl | rfl <;> simp [one_ne_tau, one_ne_tau.symm]

/-- The point of $`\mathbb{Z}/2\mathbb{Z}` with values in {lean}`A` attached to an idempotent
{lean}`e`: a function $`f` goes to $`(f(1), f(0)) \in R \times R`, and then to
$`f(1)e + f(0)(1 - e)` by the algebra map of {lean}`e` out of $`R \times R`
({name}`AlgHom.prodEquivIsIdempotentElem`). -/
private noncomputable def idempotentPoint (e : {e : A // IsIdempotentElem e}) :
    WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A) :=
  toConv (((AlgHom.prodEquivIsIdempotentElem A).symm e).comp
    ((eval R (Multiplicative (ZMod 2)) τ).prod (eval R (Multiplicative (ZMod 2)) 1)))

private theorem idempotentPoint_delta (e : {e : A // IsIdempotentElem e}) :
    (idempotentPoint R e).ofConv (delta R (Multiplicative (ZMod 2)) τ) = e := by
  simp [idempotentPoint]

/-- *A point of $`\mathbb{Z}/2\mathbb{Z}` is determined by its value on $`\delta`*, the indicator
function of the nontrivial element. -/
theorem zmodTwo_point_ext
    {p p' : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)}
    (h : p.ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1)) =
      p'.ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1))) : p = p' := by
  set F := functionAlgEquiv R (Multiplicative (ZMod 2))
  have hf (f : coordinateRing R (Multiplicative (ZMod 2))) :
      f = F f 1 • 1 + (F f τ - F f 1) • delta R (Multiplicative (ZMod 2)) τ := by
    apply F.injective
    funext x
    rcases eq_one_or_eq_tau x with rfl | rfl <;> simp [F, one_ne_tau]
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun f ↦ ?_
  rw [hf f]
  simp only [map_add, map_smul, _root_.map_one, h]

/-- *The points of $`\mathbb{Z}/2\mathbb{Z}` are the idempotents.* For a commutative
{lean}`R`-algebra {lean}`A`, sending a point $`p` of the constant group $`\mathbb{Z}/2\mathbb{Z}`
with values in {lean}`A` to its value $`p(\delta)` on the indicator function $`\delta` of the
nontrivial element is a bijection onto the idempotents of {lean}`A`. The point attached to an
idempotent $`e` sends a function $`f` to $`f(0)(1 - e) + f(1)e`. -/
noncomputable def zmodTwoPointsEquiv :
    WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A) ≃
      {e : A // IsIdempotentElem e} where
  toFun p := ⟨p.ofConv (delta R (Multiplicative (ZMod 2)) τ),
    (isIdempotentElem_delta R (Multiplicative (ZMod 2)) τ).map p.ofConv⟩
  invFun := idempotentPoint R
  left_inv _ := zmodTwo_point_ext R (idempotentPoint_delta R _)
  right_inv e := Subtype.ext (idempotentPoint_delta R e)

/-- The idempotent of a point {lean}`p` of $`\mathbb{Z}/2\mathbb{Z}` is its value $`p(\delta)` on
the indicator function of the nontrivial element. -/
@[simp]
theorem coe_zmodTwoPointsEquiv_apply
    (p : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    (zmodTwoPointsEquiv R p : A) = p.ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1)) := by
  rw [zmodTwoPointsEquiv, Equiv.coe_fn_mk]

/-- The point of $`\mathbb{Z}/2\mathbb{Z}` attached to an idempotent {lean}`e` takes the value
{lean}`e` on the indicator function of the nontrivial element. -/
@[simp]
theorem zmodTwoPointsEquiv_symm_apply_delta (e : {e : A // IsIdempotentElem e}) :
    ((zmodTwoPointsEquiv R).symm e).ofConv (delta R (Multiplicative (ZMod 2)) (.ofAdd 1)) = e := by
  rw [← coe_zmodTwoPointsEquiv_apply, Equiv.apply_symm_apply]

/-- *The product of points of $`\mathbb{Z}/2\mathbb{Z}` is the exclusive or of their idempotents*:
the idempotent of {lean}`p * p'` is $`e + e' - 2 e e'`, for $`e` and $`e'` the idempotents of
{lean}`p` and {lean}`p'`. -/
theorem coe_zmodTwoPointsEquiv_mul
    (p p' : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
    (zmodTwoPointsEquiv R (p * p') : A) =
      (zmodTwoPointsEquiv R p : A) + (zmodTwoPointsEquiv R p' : A) -
        2 * (zmodTwoPointsEquiv R p : A) * (zmodTwoPointsEquiv R p' : A) := by
  simp only [coe_zmodTwoPointsEquiv_apply]
  rw [AlgHom.convMul_apply, comul_delta, map_sum,
    Fintype.sum_eq_add 1 τ one_ne_tau fun x hx ↦ ((eq_one_or_eq_tau x).elim hx.1 hx.2).elim]
  simp only [Algebra.TensorProduct.lift_tmul, inv_one, one_mul, inv_mul_cancel, delta_one,
    map_sub, _root_.map_one]
  ring

/-- *The identity point of $`\mathbb{Z}/2\mathbb{Z}` is the idempotent $`0`.* -/
theorem coe_zmodTwoPointsEquiv_one :
    (zmodTwoPointsEquiv R (1 : WithConv (coordinateRing R (Multiplicative (ZMod 2)) →ₐ[R] A)) :
      A) = 0 := by
  simp

end TauCeti.ConstantGroup
