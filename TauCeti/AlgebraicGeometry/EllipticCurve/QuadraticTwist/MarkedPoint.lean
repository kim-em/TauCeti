/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic twist on which a given abscissa is rational

Let $`E` be a Weierstrass curve over a field $`K` of characteristic other than $`2`, and let
$`t \in K` with $`d = \Psi_2^{\mathrm{Sq}}(t) \ne 0`, where
$`\Psi_2^{\mathrm{Sq}} = 4X^3 + b_2X^2 + 2b_4X + b_6` is the polynomial with
$`(2y + a_1x + a_3)^2 = \Psi_2^{\mathrm{Sq}}(x)` on $`E`. Over $`K(\sqrt{d})` the curve $`E` has the
two points of abscissa $`t`, and they are not defined over $`K` unless $`d` is a square. The
quadratic twist of $`E` by $`d` is the curve on which they become rational: in the model
$`d y^2 = \Psi_2^{\mathrm{Sq}}(x)` of the twist the point is $`(t, 1)`.

Here the twist is {forward}`WeierstrassCurve.quadraticTwistAt` of $`E` at $`t`, Tau Ceti's quadratic
twist {name}`WeierstrassCurve.quadraticTwistOf` applied to $`E`, $`0` and $`-d`, the twist by the
trace $`0` and norm $`-d` of a square root of $`d`. It is the Weierstrass model
$`y^2 = x^3 + d b_2 x^2 + 8d^2 b_4 x + 16d^3 b_6` of $`d y^2 = \Psi_2^{\mathrm{Sq}}(x)`, through
$`(x, y) \mapsto (4dx, 4d^2y)`, so the marked point
{forward}`WeierstrassCurve.quadraticTwistAtPoint` of $`E` has coordinates $`(4dt, 4d^2)`. The curve
itself is defined over any commutative ring.

For $`E : y^2 = h(x)`, that is $`a_1 = a_3 = 0`, one has $`\Psi_2^{\mathrm{Sq}} = 4h`, and
{forward}`WeierstrassCurve.quadraticTwistAt` of $`E` at $`t` is the twist $`h(t) y^2 = h(x)` with
its point $`(t, 1)`: the twists by $`d = 4h(t)` and by $`h(t)` differ by a square. Letting $`t` vary
gives the family of quadratic twists of $`E` with a marked point on which the cyclic covers of the
elliptic prime switch are built.

Over a field $`F \supseteq K` containing a square root $`s` of $`d`, the twist becomes isomorphic to
$`E`. The change of variables {name}`WeierstrassCurve.quadraticTwistOfVariableChange` with scaling
$`2s` undoes the twist by $`(0, -s^2)`: it completes the square and rescales by $`2s`, and induces
the isomorphism {forward}`WeierstrassCurve.quadraticTwistAtPointEquiv` of $`E` on $`F`-points.
Composed with base change it gives an
injective homomorphism {forward}`WeierstrassCurve.quadraticTwistAtPointHom` of $`E` from the
$`K`-points of the twist to the $`F`-points of $`E`, which sends the marked point to the point
$`(t, (s - a_1t - a_3) / 2)` of $`E`, at which $`2y + a_1x + a_3 = s`
({forward (full := WeierstrassCurve.quadraticTwistAtPointHom_quadraticTwistAtPoint)}`quadraticTwistAtPointHom_quadraticTwistAtPoint`).
Through it, torsion of the marked point is torsion of a point of $`E` of abscissa $`t`.

## Main definitions and results

* {forward}`WeierstrassCurve.quadraticTwistAt`: the twist of $`E` by $`\Psi_2^{\mathrm{Sq}}(t)`.
* {forward}`WeierstrassCurve.isElliptic_quadraticTwistAt`: it is elliptic when $`E` is and
  $`\Psi_2^{\mathrm{Sq}}(t) \ne 0`.
* {forward}`WeierstrassCurve.a₁_quadraticTwistAt`, …,
  {forward}`WeierstrassCurve.a₆_quadraticTwistAt`: its coefficients.
* {forward}`WeierstrassCurve.baseChange_quadraticTwistAt`: its formation commutes with base change.
* {forward}`WeierstrassCurve.quadraticTwistAtPoint`: its marked point $`(4dt, 4d^2)`.
* {forward}`WeierstrassCurve.quadraticTwistAtPointEquiv`: over a field containing a square root of
  $`\Psi_2^{\mathrm{Sq}}(t)`, the isomorphism of $`F`-points between the twist and $`E`, with
  {forward (full := WeierstrassCurve.quadraticTwistAtPointEquiv_some)}`quadraticTwistAtPointEquiv_some`
  and the nonsingularity of the image point
  {forward (full := WeierstrassCurve.nonsingular_baseChange_of_nonsingular_quadraticTwistAt)}`nonsingular_baseChange_of_nonsingular_quadraticTwistAt`.
* {forward}`WeierstrassCurve.quadraticTwistAtPointHom`: the injective homomorphism from the
  $`K`-points of the twist to the $`F`-points of $`E`, with
  {forward (full := WeierstrassCurve.quadraticTwistAtPointHom_quadraticTwistAtPoint)}`quadraticTwistAtPointHom_quadraticTwistAtPoint`.
* {forward}`WeierstrassCurve.quadraticTwistAtBaseChangeHom`: the injective homomorphism from the
  $`K`-points of the twist at $`t` to the $`F`-points of the twist of $`E/F` at $`t`, which sends
  the marked point to the marked point
  ({forward (full := WeierstrassCurve.quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint)}`quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint`).

## References

* OpenAI, _Modularity of elliptic curves over imaginary quadratic fields_, 4 October 2026, §3,
  before Lemma 3.1, p. 5: the family $`h(t) y^2 = h(x)` with its point $`(t, 1)`.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.§2 and X.§5.
-/

public section

open Polynomial

namespace WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R] (E : WeierstrassCurve R) (t : R)

/-- The quadratic twist of {lean}`E` by $`\Psi_2^{\mathrm{Sq}}(t)`, on which the abscissa {lean}`t`
becomes rational: it is the twist {lean}`E.quadraticTwistOf 0 (-E.Ψ₂Sq.eval t)` by the trace and
norm of a square root of $`\Psi_2^{\mathrm{Sq}}(t)`. For $`E : y^2 = h(x)` it is the twist
$`h(t) y^2 = h(x)`, in a Weierstrass model. -/
noncomputable def quadraticTwistAt : WeierstrassCurve R :=
  E.quadraticTwistOf 0 (-E.Ψ₂Sq.eval t)

/-- The twist at {lean}`t` is the twist by the trace $`0` and norm {lean}`-E.Ψ₂Sq.eval t`. -/
theorem quadraticTwistAt_def : E.quadraticTwistAt t = E.quadraticTwistOf 0 (-E.Ψ₂Sq.eval t) :=
  (rfl)

/-- *Formation of the twist commutes with base change.* -/
@[simp]
theorem baseChange_quadraticTwistAt (A : Type*) [CommRing A] [Algebra R A] :
    (E.quadraticTwistAt t).baseChange A = (E.baseChange A).quadraticTwistAt (algebraMap R A t) := by
  rw [quadraticTwistAt_def, quadraticTwistAt_def, baseChange_quadraticTwistOf, map_zero, map_neg,
    eval_baseChange_Ψ₂Sq]

/-- {name}`baseChange_quadraticTwistAt` with its left side stated on {name}`WeierstrassCurve.map`,
the codomain of {name}`Affine.Point.mapAlong`. The two forms agree only after unfolding
{name}`baseChange`, so transporting points along {name}`AddEquiv.cast` needs this one for the result
to be rewritable. -/
theorem map_quadraticTwistAt (A : Type*) [CommRing A] [Algebra R A] :
    (E.quadraticTwistAt t).map (algebraMap R A) =
      (E.baseChange A).quadraticTwistAt (algebraMap R A t) :=
  E.baseChange_quadraticTwistAt t A

/-- The coefficient {name}`a₁` of the twist at {lean}`t` vanishes. -/
@[simp]
theorem a₁_quadraticTwistAt : (E.quadraticTwistAt t).a₁ = 0 := by
  simp [quadraticTwistAt_def]

/-- The coefficient {name}`a₂` of the twist at {lean}`t` is {lean}`E.Ψ₂Sq.eval t * E.b₂`. -/
@[simp]
theorem a₂_quadraticTwistAt : (E.quadraticTwistAt t).a₂ = E.Ψ₂Sq.eval t * E.b₂ := by
  simp only [quadraticTwistAt_def, a₂_quadraticTwistOf, b₂]
  ring

/-- The coefficient {name}`a₃` of the twist at {lean}`t` vanishes. -/
@[simp]
theorem a₃_quadraticTwistAt : (E.quadraticTwistAt t).a₃ = 0 := by
  simp [quadraticTwistAt_def]

/-- The coefficient {name}`a₄` of the twist at {lean}`t` is $`8 \Psi_2^{\mathrm{Sq}}(t)^2 b_4`. -/
@[simp]
theorem a₄_quadraticTwistAt : (E.quadraticTwistAt t).a₄ = 8 * E.Ψ₂Sq.eval t ^ 2 * E.b₄ := by
  simp only [quadraticTwistAt_def, a₄_quadraticTwistOf, b₄]
  ring

/-- The coefficient {name}`a₆` of the twist at {lean}`t` is $`16 \Psi_2^{\mathrm{Sq}}(t)^3 b_6`. -/
@[simp]
theorem a₆_quadraticTwistAt : (E.quadraticTwistAt t).a₆ = 16 * E.Ψ₂Sq.eval t ^ 3 * E.b₆ := by
  simp only [quadraticTwistAt_def, a₆_quadraticTwistOf, b₆]
  ring

end CommRing

variable {K : Type*} [Field K] (E : WeierstrassCurve K) (t : K)

/-- If {lean}`E` is elliptic and $`\Psi_2^{\mathrm{Sq}}(t) \ne 0`, the twist at {lean}`t` is
elliptic. -/
theorem isElliptic_quadraticTwistAt [E.IsElliptic] [NeZero (2 : K)] {t : K}
    (ht : E.Ψ₂Sq.eval t ≠ 0) : (E.quadraticTwistAt t).IsElliptic :=
  E.isElliptic_quadraticTwistOf _ _ <| by
    rw [show (0 : K) ^ 2 - 4 * -E.Ψ₂Sq.eval t = 2 * 2 * E.Ψ₂Sq.eval t by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero two_ne_zero) ht

variable {E t}

/-- The point $`(4dt, 4d^2)`, with $`d = \Psi_2^{\mathrm{Sq}}(t) \ne 0`, is a nonsingular point of
the twist. -/
theorem nonsingular_quadraticTwistAt [NeZero (2 : K)] (ht : E.Ψ₂Sq.eval t ≠ 0) :
    (E.quadraticTwistAt t).toAffine.Nonsingular (4 * E.Ψ₂Sq.eval t * t)
      (4 * E.Ψ₂Sq.eval t ^ 2) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff, a₁_quadraticTwistAt, a₃_quadraticTwistAt,
    a₂_quadraticTwistAt, a₄_quadraticTwistAt, a₆_quadraticTwistAt]
  refine ⟨?_, Or.inr ?_⟩
  · have hd : E.Ψ₂Sq.eval t = 4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ := by
      simp [Ψ₂Sq]
    linear_combination 16 * E.Ψ₂Sq.eval t ^ 3 * hd
  · have h2 : (2 : K) ≠ 0 := two_ne_zero
    rw [show 2 * (4 * E.Ψ₂Sq.eval t ^ 2) + 0 * (4 * E.Ψ₂Sq.eval t * t) + 0
      = 2 * 2 * 2 * E.Ψ₂Sq.eval t ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) (pow_ne_zero 2 ht)

variable (E) in
/-- *The marked point of the twist*: the point $`(4dt, 4d^2)` of {lean}`E.quadraticTwistAt t`, with
$`d = \Psi_2^{\mathrm{Sq}}(t) \ne 0`. It is the point $`(t, 1)` of the model
$`d y^2 = \Psi_2^{\mathrm{Sq}}(x)` of the twist, and over a square root $`s` of $`d` it becomes the
point of {lean}`E` of abscissa {lean}`t` with $`2y + a_1t + a_3 = s`
({forward}`quadraticTwistAtPointHom_quadraticTwistAtPoint`). -/
noncomputable def quadraticTwistAtPoint [NeZero (2 : K)] (ht : E.Ψ₂Sq.eval t ≠ 0) :
    (E.quadraticTwistAt t).toAffine.Point :=
  .some _ _ (nonsingular_quadraticTwistAt ht)

/-- The marked point has coordinates $`(4dt, 4d^2)`, with $`d = \Psi_2^{\mathrm{Sq}}(t)`. -/
theorem quadraticTwistAtPoint_def [NeZero (2 : K)] (ht : E.Ψ₂Sq.eval t ≠ 0) :
    E.quadraticTwistAtPoint ht = .some _ _ (nonsingular_quadraticTwistAt ht) :=
  (rfl)

/-- The marked point is not the point at infinity. -/
@[simp]
theorem quadraticTwistAtPoint_ne_zero [NeZero (2 : K)] (ht : E.Ψ₂Sq.eval t ≠ 0) :
    E.quadraticTwistAtPoint ht ≠ 0 := by
  rw [quadraticTwistAtPoint_def]
  exact Affine.Point.some_ne_zero _

section SquareRoot

variable {F : Type*} [Field F] [Algebra K F] [NeZero (2 : K)] {s : F}

private theorem two_ne_zero_and_ne_zero_of_sq_eq (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) : (2 : F) ≠ 0 ∧ s ≠ 0 := by
  refine ⟨?_, fun h ↦ ht ?_⟩
  · rw [← map_ofNat (algebraMap K F)]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  · rwa [h, zero_pow two_ne_zero, eq_comm, map_eq_zero] at hs

variable (E t) in
/-- The change of variables from {lean}`E` to its twist at {lean}`t` over a square root {lean}`s` of
$`\Psi_2^{\mathrm{Sq}}(t)`: the inverse of {name}`quadraticTwistOfVariableChange` with scaling
$`2s`, which undoes the twist by $`(0, -s^2)`. It completes the square,
$`y \mapsto y - (a_1x + a_3) / 2`, and rescales by $`(2s)^{-1}`. -/
private noncomputable def quadraticTwistAtVariableChange (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) : VariableChange F :=
  ((E.baseChange F).quadraticTwistOfVariableChange 1 0
    (Units.mk0 (2 * s) (mul_ne_zero (two_ne_zero_and_ne_zero_of_sq_eq ht hs).1
      (two_ne_zero_and_ne_zero_of_sq_eq ht hs).2)) (-s))⁻¹

/-- The coordinates of {name}`quadraticTwistAtVariableChange`. -/
private theorem quadraticTwistAtVariableChange_eq (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    ((E.quadraticTwistAtVariableChange t ht hs).u : F) = (2 * s)⁻¹ ∧
      (E.quadraticTwistAtVariableChange t ht hs).r = 0 ∧
      (E.quadraticTwistAtVariableChange t ht hs).s = -(algebraMap K F E.a₁ / 2) ∧
      (E.quadraticTwistAtVariableChange t ht hs).t = -(algebraMap K F E.a₃ / 2) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  simp only [quadraticTwistAtVariableChange, VariableChange.inv_def,
    quadraticTwistOfVariableChange_u, quadraticTwistOfVariableChange_r,
    quadraticTwistOfVariableChange_s, quadraticTwistOfVariableChange_t, Units.val_inv_eq_inv_val,
    Units.val_mk0, WeierstrassCurve.baseChange, map_a₁, map_a₃]
  refine ⟨trivial, by ring, ?_, ?_⟩ <;> field_simp
  ring

/-- {name}`quadraticTwistAtVariableChange` carries {lean}`E` to its twist at {lean}`t`. -/
private theorem quadraticTwistAtVariableChange_smul (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    E.quadraticTwistAtVariableChange t ht hs • E.baseChange F =
      (E.quadraticTwistAt t).baseChange F := by
  rw [quadraticTwistAtVariableChange, inv_smul_eq_iff, quadraticTwistAt_def,
    baseChange_quadraticTwistOf, map_zero, map_neg, ← hs, ← neg_sq,
    quadraticTwistOfVariableChange_smul_quadraticTwistOf_zero_neg_sq _ (by simp)]

/-- *The points of {lean}`E` over a square root of $`\Psi_2^{\mathrm{Sq}}(t)`*: if
$`s^2 = \Psi_2^{\mathrm{Sq}}(t) \ne 0`, then $`(t, (s - a_1t - a_3) / 2)` is a nonsingular point of
{lean}`E` over {lean}`F`, the image of the marked point of the twist. -/
theorem nonsingular_baseChange_of_sq_eq (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    (E.baseChange F).toAffine.Nonsingular (algebraMap K F t)
      ((s - algebraMap K F E.a₁ * algebraMap K F t - algebraMap K F E.a₃) / 2) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  have hψ : (E.baseChange F).ψ₂.evalEval (algebraMap K F t)
      ((s - algebraMap K F E.a₁ * algebraMap K F t - algebraMap K F E.a₃) / 2) = s := by
    rw [ψ₂, Affine.evalEval_polynomialY]
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
    field_simp
    ring
  refine (Affine.nonsingular_iff' _ _).mpr ⟨(evalEval_ψ₂_sq_eq_iff _ h2).mp ?_, Or.inr ?_⟩
  · rw [hψ, hs, eval_baseChange_Ψ₂Sq]
  · rw [← Affine.evalEval_polynomialY, ← ψ₂, hψ]
    exact hs0

/-- *Points of the twist give points of {lean}`E` over a square root of $`\Psi_2^{\mathrm{Sq}}(t)`*:
if $`s^2 = \Psi_2^{\mathrm{Sq}}(t)` and $`(x, y)` is a nonsingular point of the twist at {lean}`t`
over {lean}`F`, then $`(x / (2s)^2, y / (2s)^3 - (a_1 x / (2s)^2 + a_3) / 2)` is a nonsingular point
of {lean}`E` over {lean}`F`. These are the coordinates of the image of $`(x, y)` under the change of
variables {name}`quadraticTwistAtVariableChange`. -/
theorem nonsingular_baseChange_of_nonsingular_quadraticTwistAt (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) {x y : F}
    (h : ((E.quadraticTwistAt t).baseChange F).toAffine.Nonsingular x y) :
    (E.baseChange F).toAffine.Nonsingular (x / (2 * s) ^ 2)
      (y / (2 * s) ^ 3 - (algebraMap K F E.a₁ * (x / (2 * s) ^ 2) + algebraMap K F E.a₃) / 2) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  obtain ⟨hu, hr, hs', ht'⟩ := E.quadraticTwistAtVariableChange_eq ht hs
  have h' := (Affine.variableChange_nonsingular (E.baseChange F)
    (E.quadraticTwistAtVariableChange t ht hs) x y).mpr
      ((E.quadraticTwistAtVariableChange_smul ht hs).symm ▸ h)
  rw [hu, hr, hs', ht'] at h'
  convert h' using 1 <;> field_simp <;> ring

section DecidableEq

variable [DecidableEq F]

variable (E t) in
/-- *The twist at {lean}`t` is isomorphic to {lean}`E` over a square root of
$`\Psi_2^{\mathrm{Sq}}(t)`*: for a field {lean}`F` containing a square root {lean}`s` of
$`\Psi_2^{\mathrm{Sq}}(t)`, the isomorphism of the groups of {lean}`F`-points induced by the change
of variables {name}`quadraticTwistOfVariableChange` with scaling $`2s`, which undoes the twist by
$`(0, -s^2)`. -/
noncomputable def quadraticTwistAtPointEquiv (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    ((E.quadraticTwistAt t).baseChange F).toAffine.Point ≃+ (E.baseChange F).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
      (E.quadraticTwistAtVariableChange_smul ht hs).symm).trans
    (Affine.Point.addEquivVariableChange (E.baseChange F)
      (E.quadraticTwistAtVariableChange t ht hs))

/-- *What the isomorphism does to a point given by coordinates*: it sends $`(x, y)` to
$`(x / (2s)^2, y / (2s)^3 - (a_1 x / (2s)^2 + a_3) / 2)`. -/
@[simp]
theorem quadraticTwistAtPointEquiv_some (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) {x y : F}
    (h : ((E.quadraticTwistAt t).baseChange F).toAffine.Nonsingular x y) :
    E.quadraticTwistAtPointEquiv t ht hs (.some x y h) =
      .some (x / (2 * s) ^ 2)
        (y / (2 * s) ^ 3 - (algebraMap K F E.a₁ * (x / (2 * s) ^ 2) + algebraMap K F E.a₃) / 2)
        (nonsingular_baseChange_of_nonsingular_quadraticTwistAt ht hs h) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  obtain ⟨hu, hr, hs', ht'⟩ := E.quadraticTwistAtVariableChange_eq ht hs
  rw [quadraticTwistAtPointEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (E.quadraticTwistAtVariableChange_smul ht hs).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
    Affine.Point.some.injEq, hu, hr, hs', ht']
  constructor <;> field_simp <;> ring

/-- The image of the marked point over {lean}`F`, read on the base change
{lean}`(E.quadraticTwistAt t)⁄F`. The point
{name (full := WeierstrassCurve.Affine.Point.mapAlong)}`mapAlong` produces lies on
{lean}`(E.quadraticTwistAt t).map (algebraMap K F)`, which is {lean}`(E.quadraticTwistAt t)⁄F` by
the definition of {name}`WeierstrassCurve.baseChange`. -/
private theorem quadraticTwistAtPointEquiv_mapAlong_quadraticTwistAtPoint (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    E.quadraticTwistAtPointEquiv t ht hs (Affine.Point.mapAlong (algebraMap K F)
        (algebraMap K F).injective (E.quadraticTwistAtPoint ht)) =
      .some _ _ (nonsingular_baseChange_of_sq_eq ht hs) := by
  obtain ⟨h2, hs0⟩ := two_ne_zero_and_ne_zero_of_sq_eq ht hs
  -- `mapAlong` lands on `(E.quadraticTwistAt t).map (algebraMap K F)`; restate its value on the
  -- base change `(E.quadraticTwistAt t)⁄F`, the same curve, where the coordinate formula applies
  have hmap : (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective
      (E.quadraticTwistAtPoint ht) : ((E.quadraticTwistAt t).baseChange F).toAffine.Point) =
        .some _ _ ((Affine.map_nonsingular _ (algebraMap K F).injective _ _).mpr
          (nonsingular_quadraticTwistAt ht)) := by
    rw [quadraticTwistAtPoint_def, Affine.Point.mapAlong_some]
  rw [hmap]
  refine (quadraticTwistAtPointEquiv_some ht hs _).trans ?_
  rw [Affine.Point.some.injEq]
  simp only [map_mul, map_pow, map_ofNat, ← hs]
  constructor <;> field_simp <;> ring

variable [DecidableEq K]

variable (E t) in
/-- *The twist at {lean}`t` maps into {lean}`E` over a square root of $`\Psi_2^{\mathrm{Sq}}(t)`*:
the injective homomorphism from the {lean}`K`-points of {lean}`E.quadraticTwistAt t` to the
{lean}`F`-points of {lean}`E`, base change to {lean}`F` followed by
{name}`quadraticTwistAtPointEquiv`. -/
noncomputable def quadraticTwistAtPointHom (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    (E.quadraticTwistAt t).toAffine.Point →+ (E.baseChange F).toAffine.Point :=
  -- `mapAlongHom` lands on `(E.quadraticTwistAt t).map (algebraMap K F)`, while
  -- `quadraticTwistAtPointEquiv` starts on `(E.quadraticTwistAt t)⁄F`. These are the same curve by
  -- definition: Mathlib defines `WeierstrassCurve.baseChange W F` as `W.map (algebraMap K F)`, so
  -- the composite typechecks by unfolding `baseChange`, with no cast. The statements of
  -- `quadraticTwistAtPointHom_apply`, `quadraticTwistAtPointHom_injective` and
  -- `quadraticTwistAtPointEquiv_mapAlong_quadraticTwistAtPoint` use the same identification.
  (E.quadraticTwistAtPointEquiv t ht hs).toAddMonoidHom.comp
    (Affine.Point.mapAlongHom (algebraMap K F) (algebraMap K F).injective)

/-- {name}`quadraticTwistAtPointHom` is base change to {lean}`F` followed by
{name}`quadraticTwistAtPointEquiv`. -/
theorem quadraticTwistAtPointHom_apply (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) (P : (E.quadraticTwistAt t).toAffine.Point) :
    E.quadraticTwistAtPointHom t ht hs P = E.quadraticTwistAtPointEquiv t ht hs
      (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective P) :=
  congrArg (E.quadraticTwistAtPointEquiv t ht hs) (Affine.Point.mapAlongHom_apply _ _ P)

/-- {name}`quadraticTwistAtPointHom` is injective. -/
theorem quadraticTwistAtPointHom_injective (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    Function.Injective (E.quadraticTwistAtPointHom t ht hs) :=
  (E.quadraticTwistAtPointEquiv t ht hs).injective.comp (Affine.Point.mapAlongHom_injective _ _)

/-- *The marked point becomes the point of {lean}`E` of abscissa {lean}`t` with
$`2y + a_1t + a_3 = s`*: over a square root {lean}`s` of $`\Psi_2^{\mathrm{Sq}}(t)`, the
homomorphism {name}`quadraticTwistAtPointHom` sends the marked point to
$`(t, (s - a_1t - a_3) / 2)`. -/
theorem quadraticTwistAtPointHom_quadraticTwistAtPoint (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) :
    E.quadraticTwistAtPointHom t ht hs (E.quadraticTwistAtPoint ht) =
      .some _ _ (nonsingular_baseChange_of_sq_eq ht hs) := by
  rw [quadraticTwistAtPointHom_apply, quadraticTwistAtPointEquiv_mapAlong_quadraticTwistAtPoint]

end DecidableEq

end SquareRoot

section BaseChange

variable {F : Type*} [Field F] [Algebra K F] [DecidableEq K] [DecidableEq F]

variable (E F t) in
/-- *Base change of the points of the twist*: the homomorphism from the {lean}`K`-points of the
twist at {lean}`t` to the {lean}`F`-points of the twist of {lean}`E⁄F` at the image of {lean}`t`,
the point map along {lean}`algebraMap K F` followed by the identification
{name}`map_quadraticTwistAt`. -/
noncomputable def quadraticTwistAtBaseChangeHom :
    (E.quadraticTwistAt t).toAffine.Point →+
      ((E.baseChange F).quadraticTwistAt (algebraMap K F t)).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
      (E.map_quadraticTwistAt t F)).toAddMonoidHom.comp
    (Affine.Point.mapAlongHom (algebraMap K F) (algebraMap K F).injective)

/-- {name}`quadraticTwistAtBaseChangeHom` is the point map along {lean}`algebraMap K F` followed by
the identification {name}`map_quadraticTwistAt`. -/
theorem quadraticTwistAtBaseChangeHom_apply (P : (E.quadraticTwistAt t).toAffine.Point) :
    E.quadraticTwistAtBaseChangeHom t F P =
      AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
        (E.map_quadraticTwistAt t F)
        (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective P) :=
  congrArg (AddEquiv.cast _) (Affine.Point.mapAlongHom_apply _ _ P)

/-- {name}`quadraticTwistAtBaseChangeHom` is injective. -/
theorem quadraticTwistAtBaseChangeHom_injective :
    Function.Injective (E.quadraticTwistAtBaseChangeHom t F) :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
    (E.map_quadraticTwistAt t F)).injective.comp (Affine.Point.mapAlongHom_injective _ _)

/-- *Base change sends the marked point to the marked point.* -/
theorem quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint [NeZero (2 : K)] [NeZero (2 : F)]
    (ht : E.Ψ₂Sq.eval t ≠ 0) (ht' : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0) :
    E.quadraticTwistAtBaseChangeHom t F (E.quadraticTwistAtPoint ht) =
      (E.baseChange F).quadraticTwistAtPoint ht' := by
  rw [quadraticTwistAtBaseChangeHom_apply, quadraticTwistAtPoint_def, Affine.Point.mapAlong_some,
    AddEquiv.cast_apply, Affine.Point.cast_some (E.map_quadraticTwistAt t F),
    quadraticTwistAtPoint_def, Affine.Point.some.injEq, eval_baseChange_Ψ₂Sq]
  simp only [map_mul, map_pow, map_ofNat, and_self]

end BaseChange

end WeierstrassCurve
