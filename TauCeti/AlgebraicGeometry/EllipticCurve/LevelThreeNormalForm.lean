/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GammaOneThreeForm
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic curves with a basis of their $`3`-torsion

For $`\mu : R`, the *level-three normal form* is the Weierstrass curve

$`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3`,

that is, $`a_1 = 3\mu`, $`a_3 = \mu^3 - 1` and $`a_2 = a_4 = a_6 = 0`
({forward}`WeierstrassCurve.levelThreeNormalForm`). Its invariants are

  $`c_4 = 9\mu (\mu^3 + 8)`, $`\Delta = 27 (\mu^3 - 1)^3`,
  $`j = 27\mu^3 (\mu^3 + 8)^3 / (\mu^3 - 1)^3`,

so it is elliptic exactly when $`3` and $`\mu^3 - 1` are units. When it is, the point $`P = (0, 0)`
is a flex with tangent $`Y = 0`, so it has order $`3`. If $`\zeta^2 + \zeta + 1 = 0`, the point

$`Q = (-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`

also lies on the curve and, when the curve is elliptic, has order $`3`; since $`\mu^2 + \mu + 1`
divides $`\mu^3 - 1`, its $`x`-coordinate differs from that of $`P` in every fibre, so $`P` and $`Q`
then form a basis of the $`3`-torsion.

Conversely, let $`W` be a Weierstrass curve over a commutative ring $`R` in which $`3` is a unit,
and let $`P = (x_1, y_1)` and $`Q = (x_2, y_2)` be points of $`W` at which the $`3`-division
polynomial $`\Psi_3` vanishes, the $`2`-division polynomial $`\psi_2 = 2Y + a_1X + a_3` is a unit,
and with $`x_2 - x_1` a unit. Over a field these say that $`P` and $`Q` have order $`3` and that
$`Q` is not $`\pm P`, so that $`(P, Q)` is a basis of the $`3`-torsion; over a ring they say that
$`P` and $`Q` are points killed by $`3` (the vanishing of $`\Psi_3` holds in $`R` itself, not only
in each fibre) that form a basis of the $`3`-torsion at every point of $`\operatorname{Spec} R`
({forward}`WeierstrassCurve.IsThreeTorsionBasis`). Then exactly one change of variables,
{forward}`WeierstrassCurve.toLevelThreeNormalForm`, carries $`W` to a level-three normal form, $`P`
to $`(0, 0)` and $`Q` to the point above
({forward}`WeierstrassCurve.existsUnique_variableChange_levelThreeNormalForm`). The Legendre form
attached to a basis of the $`2`-torsion is unique only after the choice of an invariant
differential, because $`[-1]` fixes every point of order $`2`. No such choice is needed here:
$`[-1]` moves a basis of the $`3`-torsion, and the scaling $`u` is determined by $`P` and $`Q`.

The construction moves $`P` to the origin with horizontal tangent, after which $`W` is
$`Y^2 + A_1XY + A_3Y = X^3` ($`a_2` vanishes because $`\Psi_3(x_1) = 0`), and then rescales. In
those coordinates write $`Q = (X, Y)` and $`v = 3A_3 + A_1X`. The scaling is $`u = v / (3X)`, and

$`\mu = A_1X / v`,  $`\zeta = (A_1X + 3Y) / v`.

The relation $`v^2 = -3 \psi_2(Q)^2` on the curve shows that $`v` is a unit, and
$`(A_1X + 3Y)^2 + (A_1X + 3Y) v + v^2 = 0` gives $`\zeta^2 + \zeta + 1 = 0`.

Finally, {forward}`WeierstrassCurve.UniversalLevelThree.curve` is the level-three normal form over
$`\mathbb{Z}[\mu, \zeta] / (\zeta^2 + \zeta + 1)` localised away from the discriminant, that is over
$`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`. It is elliptic, carries the basis $`(P, Q)` of its
$`3`-torsion, and every Weierstrass curve with such a basis over a ring in which $`3` is a unit is
isomorphic to its base change along exactly one ring homomorphism
({forward}`WeierstrassCurve.UniversalLevelThree.classifyingHom`), by exactly one change of variables
matching the bases ({forward}`WeierstrassCurve.UniversalLevelThree.existsUnique_lift`).

## Main definitions

* {forward}`WeierstrassCurve.levelThreeNormalForm` of $`\mu`: the curve
  $`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3`.
* {forward}`WeierstrassCurve.IsThreeTorsionBasis` of $`W`, $`x_1`, $`y_1`, $`x_2`, $`y_2`:
  $`(x_1, y_1)` and $`(x_2, y_2)` are points killed by $`3` that form a basis of the $`3`-torsion
  of $`W` in every fibre, over a ring in which $`3` is a unit.
* {forward}`WeierstrassCurve.toLevelThreeNormalForm` of a basis $`h`,
  {forward}`WeierstrassCurve.levelThreeParameter` of a basis $`h`,
  {forward}`WeierstrassCurve.levelThreeRootOfUnity` of a basis $`h`: the change of variables
  carrying such a basis to level-three normal form, and the $`\mu` and $`\zeta` it reaches.
* {forward}`WeierstrassCurve.UniversalLevelThree.Ring`,
  {forward}`WeierstrassCurve.UniversalLevelThree.curve`: the ring
  $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` and the level-three normal form over it.
* {forward}`WeierstrassCurve.UniversalLevelThree.lift`: the classifying homomorphism of a
  level-three normal form with a chosen root of $`\zeta^2 + \zeta + 1`.
* {forward}`WeierstrassCurve.UniversalLevelThree.classifyingHom` of a basis $`h`: the classifying
  homomorphism of a Weierstrass curve with a basis of its $`3`-torsion.

## Main results

* {forward}`WeierstrassCurve.levelThreeNormalForm_Δ`,
  {forward}`WeierstrassCurve.levelThreeNormalForm_j`: its discriminant and $`j`-invariant.
* {forward}`WeierstrassCurve.equation_levelThreeNormalForm_basisPoint`,
  {forward}`WeierstrassCurve.eval_Ψ₃_levelThreeNormalForm_basisPoint`: the point $`Q` lies on the
  curve and $`\Psi_3` vanishes at its $`x`-coordinate (it has order $`3` when the curve is
  elliptic).
* {forward}`WeierstrassCurve.toLevelThreeNormalForm_smul`,
  {forward}`WeierstrassCurve.eq_toLevelThreeNormalForm`:
  {forward}`WeierstrassCurve.toLevelThreeNormalForm` of a basis $`h` reaches a level-three normal
  form, and is the only change of variables doing so that matches the bases.
* {forward}`WeierstrassCurve.existsUnique_variableChange_levelThreeNormalForm`: a curve with a basis
  of its $`3`-torsion is a unique change of variables away from a level-three normal form.
* {forward}`WeierstrassCurve.toLevelThreeNormalForm_map`: the change of variables commutes with base
  change.
* {forward}`WeierstrassCurve.exists_variableChange_levelThreeNormalForm_iff`: for elliptic $`W` the
  hypotheses are also necessary.
* {forward}`WeierstrassCurve.isUnit_three_of_eval_Ψ₃_eq_zero`: on an elliptic curve, two roots of
  $`\Psi_3` differing by a unit force $`3` to be a unit.
* {forward}`WeierstrassCurve.UniversalLevelThree.existsUnique_lift`: the universal property of the
  level-three normal form over $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`.
* {forward}`WeierstrassCurve.UniversalLevelThree.map_lift`,
  {forward}`WeierstrassCurve.UniversalLevelThree.eq_lift`,
  {forward}`WeierstrassCurve.UniversalLevelThree.comp_lift`: the classifying homomorphism of an
  elliptic level-three normal form with a root of $`\zeta^2 + \zeta + 1`, its uniqueness and its
  naturality.
* {forward}`WeierstrassCurve.UniversalLevelThree.comp_classifyingHom`: the classifying homomorphism
  of a basis of the $`3`-torsion is natural in the base ring.

## Implementation notes

{forward}`WeierstrassCurve.toLevelThreeNormalForm` and its lemmas follow
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm")}`WeierstrassCurve.toTateNormalForm`,
and the UniversalLevelThree namespace follows the layout of the UniversalTate namespace, in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm`: the ring is
{name}`Localization.Away` of the discriminant of a polynomial curve, and
{forward (full := WeierstrassCurve.UniversalLevelThree.Ring.ringHom_ext)}`Ring.ringHom_ext`,
{forward (full := WeierstrassCurve.UniversalLevelThree.lift)}`lift`,
{forward (full := WeierstrassCurve.UniversalLevelThree.map_lift)}`map_lift`,
{forward (full := WeierstrassCurve.UniversalLevelThree.comp_lift)}`comp_lift` and
{forward (full := WeierstrassCurve.UniversalLevelThree.eq_lift)}`eq_lift` correspond to the lemmas
of the same names there. The polynomial ring is replaced by its quotient
$`\mathbb{Z}[\mu, \zeta] / (\zeta^2 + \zeta + 1)`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.10 and 2.2.11 (naive level-three structures as
  rigidifiers).
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], Appendix A, Proposition
  1.3, for the normal form $`Y^2 + a_1XY + a_3Y = X^3` at a point of order $`3`.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-! ### The level-three normal form -/

/-- The Weierstrass curve $`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3` in *level-three normal form*:
$`a_1 = 3\mu`, $`a_3 = \mu^3 - 1` and $`a_2 = a_4 = a_6 = 0`. With a root $`\zeta` of
$`\zeta^2 + \zeta + 1`, the points $`(0, 0)` and
$`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))` form a basis of its $`3`-torsion when it is
elliptic, that is, when $`3` and $`\mu^3 - 1` are units. It is the case $`a_1 = 3\mu`,
$`a_3 = \mu^3 - 1` of {name}`WeierstrassCurve.gammaOneThreeForm`. -/
def levelThreeNormalForm (μ : R) : WeierstrassCurve R :=
  gammaOneThreeForm (3 * μ) (μ ^ 3 - 1)

variable (μ : R)

/-- The level-three normal form is the curve $`Y^2 + a_1XY + a_3Y = X^3` with $`a_1 = 3\mu` and
$`a_3 = \mu^3 - 1`. -/
theorem levelThreeNormalForm_eq_gammaOneThreeForm :
    levelThreeNormalForm μ = gammaOneThreeForm (3 * μ) (μ ^ 3 - 1) :=
  (rfl)

@[simp] theorem levelThreeNormalForm_a₁ : (levelThreeNormalForm μ).a₁ = 3 * μ :=
  gammaOneThreeForm_a₁ _ _
@[simp] theorem levelThreeNormalForm_a₂ : (levelThreeNormalForm μ).a₂ = 0 :=
  gammaOneThreeForm_a₂ _ _
@[simp] theorem levelThreeNormalForm_a₃ : (levelThreeNormalForm μ).a₃ = μ ^ 3 - 1 :=
  gammaOneThreeForm_a₃ _ _
@[simp] theorem levelThreeNormalForm_a₄ : (levelThreeNormalForm μ).a₄ = 0 :=
  gammaOneThreeForm_a₄ _ _
@[simp] theorem levelThreeNormalForm_a₆ : (levelThreeNormalForm μ).a₆ = 0 :=
  gammaOneThreeForm_a₆ _ _

@[simp]
theorem levelThreeNormalForm_b₂ : (levelThreeNormalForm μ).b₂ = 9 * μ ^ 2 := by
  simp only [b₂, levelThreeNormalForm_a₁, levelThreeNormalForm_a₂]
  ring

@[simp]
theorem levelThreeNormalForm_b₄ : (levelThreeNormalForm μ).b₄ = 3 * μ * (μ ^ 3 - 1) := by
  simp [b₄]

@[simp]
theorem levelThreeNormalForm_b₆ : (levelThreeNormalForm μ).b₆ = (μ ^ 3 - 1) ^ 2 := by
  simp [b₆, sq]

@[simp]
theorem levelThreeNormalForm_b₈ : (levelThreeNormalForm μ).b₈ = 0 := by
  simp [b₈]

@[simp]
theorem levelThreeNormalForm_c₄ : (levelThreeNormalForm μ).c₄ = 9 * μ * (μ ^ 3 + 8) := by
  rw [levelThreeNormalForm_eq_gammaOneThreeForm, gammaOneThreeForm_c₄]
  ring

/-- The discriminant of the level-three normal form $`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3` is
$`27 (\mu^3 - 1)^3`. -/
@[simp]
theorem levelThreeNormalForm_Δ : (levelThreeNormalForm μ).Δ = 27 * (μ ^ 3 - 1) ^ 3 := by
  rw [levelThreeNormalForm_eq_gammaOneThreeForm, gammaOneThreeForm_Δ]
  ring

/-- The level-three normal form is elliptic exactly when $`3` and $`\mu^3 - 1` are units. -/
theorem isElliptic_levelThreeNormalForm_iff :
    (levelThreeNormalForm μ).IsElliptic ↔ IsUnit (3 : R) ∧ IsUnit (μ ^ 3 - 1) := by
  rw [isElliptic_iff, levelThreeNormalForm_Δ, show (27 : R) = 3 ^ 3 by norm_num, IsUnit.mul_iff,
    isUnit_pow_iff three_ne_zero, isUnit_pow_iff three_ne_zero]

/-- The {name}`j`-invariant of the level-three normal form $`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3` is
$`27\mu^3 (\mu^3 + 8)^3 / (\mu^3 - 1)^3`. -/
theorem levelThreeNormalForm_j {F : Type*} [Field F] (μ : F) [(levelThreeNormalForm μ).IsElliptic] :
    (levelThreeNormalForm μ).j = 27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3 / (μ ^ 3 - 1) ^ 3 := by
  obtain ⟨h3, _⟩ := (isElliptic_levelThreeNormalForm_iff μ).mp inferInstance
  have h3 : (3 : F) ≠ 0 := h3.ne_zero
  rw [j_eq, levelThreeNormalForm_c₄, levelThreeNormalForm_Δ, show (27 : F) = 3 ^ 3 by norm_num]
  field_simp
  ring

/-- The point $`(0, 0)` lies on the level-three normal form. -/
theorem equation_levelThreeNormalForm_zero : (levelThreeNormalForm μ).toAffine.Equation 0 0 :=
  Affine.equation_zero.mpr (levelThreeNormalForm_a₆ μ)

/-- On the level-three normal form the $`3`-division polynomial {name}`Ψ₃` vanishes at $`0`: when
the curve is elliptic, the origin is a point of order $`3`. -/
@[simp]
theorem eval_Ψ₃_levelThreeNormalForm_zero : (levelThreeNormalForm μ).Ψ₃.eval 0 = 0 := by
  simp [eval_Ψ₃]

/-- On the level-three normal form the $`2`-division polynomial {name}`ψ₂` takes the value
$`\mu^3 - 1` at $`(0, 0)`. -/
@[simp]
theorem evalEval_ψ₂_levelThreeNormalForm_zero :
    (levelThreeNormalForm μ).ψ₂.evalEval 0 0 = μ ^ 3 - 1 := by
  simp [ψ₂]

/-- If $`\zeta^2 + \zeta + 1 = 0`, the point $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`
lies on the level-three normal form. -/
theorem equation_levelThreeNormalForm_basisPoint {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (levelThreeNormalForm μ).toAffine.Equation (-(μ ^ 2 + μ + 1))
      ((μ ^ 2 + μ + 1) * (μ - ζ)) := by
  rw [Affine.equation_iff]
  simp only [levelThreeNormalForm_a₁, levelThreeNormalForm_a₂, levelThreeNormalForm_a₃,
    levelThreeNormalForm_a₄, levelThreeNormalForm_a₆]
  linear_combination (μ ^ 2 + μ + 1) ^ 2 * hζ

/-- On the level-three normal form the $`3`-division polynomial {name}`Ψ₃` vanishes at
$`-(\mu^2 + \mu + 1)`: when the curve is elliptic, the points above it have order $`3`. -/
theorem eval_Ψ₃_levelThreeNormalForm_basisPoint :
    (levelThreeNormalForm μ).Ψ₃.eval (-(μ ^ 2 + μ + 1)) = 0 := by
  rw [eval_Ψ₃, levelThreeNormalForm_b₂, levelThreeNormalForm_b₄, levelThreeNormalForm_b₆,
    levelThreeNormalForm_b₈]
  ring

/-- On the level-three normal form the $`2`-division polynomial {name}`ψ₂` takes the value
$`-(2\zeta + 1)(\mu^2 + \mu + 1)` at $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`. -/
theorem evalEval_ψ₂_levelThreeNormalForm_basisPoint (ζ : R) :
    (levelThreeNormalForm μ).ψ₂.evalEval (-(μ ^ 2 + μ + 1)) ((μ ^ 2 + μ + 1) * (μ - ζ)) =
      -(2 * ζ + 1) * (μ ^ 2 + μ + 1) := by
  rw [ψ₂, Affine.evalEval_polynomialY, levelThreeNormalForm_a₁, levelThreeNormalForm_a₃]
  ring

/-- The level-three normal form commutes with base change. -/
@[simp]
theorem map_levelThreeNormalForm {A : Type*} [CommRing A] (φ : R →+* A) :
    (levelThreeNormalForm μ).map φ = levelThreeNormalForm (φ μ) := by
  simp [levelThreeNormalForm_eq_gammaOneThreeForm, map_ofNat]

/-! ### Bases of the $`3`-torsion -/

/-- The points $`P = (x_1, y_1)` and $`Q = (x_2, y_2)` are points killed by $`3` that form a *basis
of the $`3`-torsion* of {lean}`W` in every fibre, over a ring in which $`3` is a unit: they lie on
{lean}`W`, the $`3`-division polynomial {name}`Ψ₃` vanishes at both (in {lean}`R` itself, which over
a non-reduced ring is stronger than vanishing in each fibre), the $`2`-division polynomial
$`\psi_2 = 2Y + a_1X + a_3` is a unit at both, and $`x_2 - x_1` is a unit. Over a field these say
that $`P` and $`Q` have order $`3` and that $`Q` is not $`\pm P`. -/
structure IsThreeTorsionBasis (W : WeierstrassCurve R) (x₁ y₁ x₂ y₂ : R) : Prop where
  /-- $`3` is a unit. -/
  isUnit_three : IsUnit (3 : R)
  /-- $`P` lies on {lean}`W`. -/
  equation_fst : W.toAffine.Equation x₁ y₁
  /-- $`Q` lies on {lean}`W`. -/
  equation_snd : W.toAffine.Equation x₂ y₂
  /-- {name}`Ψ₃` vanishes at $`P`. -/
  eval_Ψ₃_fst : W.Ψ₃.eval x₁ = 0
  /-- {name}`Ψ₃` vanishes at $`Q`. -/
  eval_Ψ₃_snd : W.Ψ₃.eval x₂ = 0
  /-- {name}`ψ₂` is a unit at $`P`. -/
  isUnit_ψ₂_fst : IsUnit (W.ψ₂.evalEval x₁ y₁)
  /-- {name}`ψ₂` is a unit at $`Q`. -/
  isUnit_ψ₂_snd : IsUnit (W.ψ₂.evalEval x₂ y₂)
  /-- The $`x`-coordinates of $`P` and $`Q` differ by a unit. -/
  isUnit_sub : IsUnit (x₂ - x₁)

variable {W : WeierstrassCurve R} {x₁ y₁ x₂ y₂ : R}

/-- A basis of the $`3`-torsion remains one after base change. -/
theorem IsThreeTorsionBasis.map (h : W.IsThreeTorsionBasis x₁ y₁ x₂ y₂) {A : Type*} [CommRing A]
    (φ : R →+* A) : (W.map φ).IsThreeTorsionBasis (φ x₁) (φ y₁) (φ x₂) (φ y₂) where
  isUnit_three := by simpa only [map_ofNat] using h.isUnit_three.map φ
  equation_fst := h.equation_fst.map φ
  equation_snd := h.equation_snd.map φ
  eval_Ψ₃_fst := by rw [map_Ψ₃, Polynomial.eval_map_apply, h.eval_Ψ₃_fst, map_zero]
  eval_Ψ₃_snd := by rw [map_Ψ₃, Polynomial.eval_map_apply, h.eval_Ψ₃_snd, map_zero]
  isUnit_ψ₂_fst := by
    rw [map_ψ₂, Polynomial.map_mapRingHom_evalEval]
    exact h.isUnit_ψ₂_fst.map φ
  isUnit_ψ₂_snd := by
    rw [map_ψ₂, Polynomial.map_mapRingHom_evalEval]
    exact h.isUnit_ψ₂_snd.map φ
  isUnit_sub := by simpa using h.isUnit_sub.map φ

/-- *Roots of {name}`Ψ₃` in characteristic $`3`.* On an elliptic curve, if the $`3`-division
polynomial {name}`Ψ₃` vanishes at {lean}`x₁` and at {lean}`x₂` and $`x_2 - x_1` is a unit, then $`3`
is a unit. Over a field of characteristic $`3`, the polynomial $`\Psi_3 = b_2X^3 + b_8` of a
nonsingular curve has at most one root. -/
theorem isUnit_three_of_eval_Ψ₃_eq_zero [W.IsElliptic] (h₁ : W.Ψ₃.eval x₁ = 0)
    (h₂ : W.Ψ₃.eval x₂ = 0) (hx : IsUnit (x₂ - x₁)) : IsUnit (3 : R) := by
  rw [eval_Ψ₃] at h₁ h₂
  -- `b₂ (x₂ - x₁)³ = Ψ₃(x₂) - Ψ₃(x₁)` modulo `3`, so `3` divides `b₂`
  obtain ⟨β, hβ⟩ : (3 : R) ∣ W.b₂ := (hx.pow 3).dvd_mul_right.mp
    ⟨-(x₂ ^ 4 - x₁ ^ 4 + W.b₂ * x₁ * x₂ * (x₂ - x₁) + W.b₄ * (x₂ ^ 2 - x₁ ^ 2) +
      W.b₆ * (x₂ - x₁)), by linear_combination h₂ - h₁⟩
  -- then `b₈ = Ψ₃(x₁)` modulo `3`, then `b₄² = b₂b₆ - 4b₈`, and finally `Δ`
  obtain ⟨γ, hγ⟩ : (3 : R) ∣ W.b₈ :=
    ⟨-(x₁ ^ 4 + β * x₁ ^ 3 + W.b₄ * x₁ ^ 2 + W.b₆ * x₁), by linear_combination h₁ - x₁ ^ 3 * hβ⟩
  obtain ⟨δ, hδ⟩ : (3 : R) ∣ W.b₄ ^ 2 :=
    ⟨β * W.b₆ - 4 * γ, by linear_combination W.b_relation + W.b₆ * hβ - 4 * hγ⟩
  refine isUnit_of_dvd_unit ⟨-9 * β ^ 2 * γ - 8 * W.b₄ * δ - 9 * W.b₆ ^ 2 + 9 * β * W.b₄ * W.b₆,
    ?_⟩ W.isUnit_Δ
  rw [Δ]
  linear_combination -W.b₂ ^ 2 * hγ + (9 * W.b₄ * W.b₆ - 3 * γ * (W.b₂ + 3 * β)) * hβ -
    8 * W.b₄ * hδ

/-! ### Changes of variables to level-three normal form -/

/-- On $`Y^2 + a_1XY + a_3Y = X^3`, let $`(x, y)` be a point at which $`3`,
$`\psi_2 = 2y + a_1x + a_3` are units and $`3x^3 + a_1^2x^2 + 3a_1a_3x + 3a_3^2 = \Psi_3(x) / x`
vanishes. Then $`v = 3a_3 + a_1x` is a unit, because $`v^2 = -3\psi_2^2`. -/
private theorem isUnit_scaling {a₁ a₃ x y : R} (h3 : IsUnit (3 : R))
    (hψ : IsUnit (2 * y + a₁ * x + a₃)) (hE : y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3)
    (hF : 3 * x ^ 3 + a₁ ^ 2 * x ^ 2 + 3 * a₁ * a₃ * x + 3 * a₃ ^ 2 = 0) :
    IsUnit (3 * a₃ + a₁ * x) := by
  have hv₂ : (3 * a₃ + a₁ * x) ^ 2 = -3 * (2 * y + a₁ * x + a₃) ^ 2 := by
    linear_combination 12 * hE + 4 * hF
  exact (isUnit_pow_iff two_ne_zero).mp (hv₂ ▸ h3.neg.mul (hψ.pow 2))

/-- The scaling step. On $`Y^2 + a_1XY + a_3Y = X^3`, let $`(x, y)` be a point with {lean}`x` a unit
at which $`3x^3 + a_1^2x^2 + 3a_1a_3x + 3a_3^2 = \Psi_3(x) / x` vanishes. If
$`u (3x) = v = 3a_3 + a_1x`, $`\mu v = a_1x` and $`\zeta v = a_1x + 3y`, then the scaling by
{lean}`u` carries the curve to the level-three normal form with parameter {lean}`μ`, and $`(x, y)`
to $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`. -/
private theorem scaling_spec {a₁ a₃ x y : R} (h3 : IsUnit (3 : R)) (hx : IsUnit x)
    (hE : y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3)
    (hF : 3 * x ^ 3 + a₁ ^ 2 * x ^ 2 + 3 * a₁ * a₃ * x + 3 * a₃ ^ 2 = 0) {u : Rˣ} {μ ζ : R}
    (hu : (u : R) * (3 * x) = 3 * a₃ + a₁ * x) (hμ : μ * (3 * a₃ + a₁ * x) = a₁ * x)
    (hζ : ζ * (3 * a₃ + a₁ * x) = a₁ * x + 3 * y) :
    ζ ^ 2 + ζ + 1 = 0 ∧ a₁ = u * (3 * μ) ∧ a₃ = u ^ 3 * (μ ^ 3 - 1) ∧
      x = u ^ 2 * -(μ ^ 2 + μ + 1) ∧ y = u ^ 3 * ((μ ^ 2 + μ + 1) * (μ - ζ)) := by
  have hv : IsUnit (3 * a₃ + a₁ * x) := hu ▸ u.isUnit.mul (h3.mul hx)
  -- `x = u² x₀`, after multiplying by the unit `(3x)² v²`
  have hx₀ : x = u ^ 2 * -(μ ^ 2 + μ + 1) := by
    refine ((hv.pow 2).mul (h3.mul hx |>.pow 2)).mul_left_cancel ?_
    linear_combination (3 * x) ^ 2 * u ^ 2 * (μ * (3 * a₃ + a₁ * x) + a₁ * x +
        (3 * a₃ + a₁ * x)) * hμ + 3 * (3 * a₃ + a₁ * x) ^ 2 * hF +
      ((a₁ * x) ^ 2 + a₁ * x * (3 * a₃ + a₁ * x) + (3 * a₃ + a₁ * x) ^ 2) *
        (u * (3 * x) + (3 * a₃ + a₁ * x)) * hu
  refine ⟨?_, ?_, ?_, hx₀, ?_⟩
  · -- `v² (ζ² + ζ + 1) = (a₁x + 3y)² + (a₁x + 3y) v + v² = 9E + 3F`
    refine (hv.pow 2).mul_right_eq_zero.mp ?_
    linear_combination (ζ * (3 * a₃ + a₁ * x) + (a₁ * x + 3 * y) + (3 * a₃ + a₁ * x)) * hζ +
      9 * hE + 3 * hF
  · refine hv.mul_left_cancel ?_
    linear_combination (-3 * (u : R)) * hμ - a₁ * hu
  · refine ((hv.pow 3).mul (h3.mul hx |>.pow 3)).mul_left_cancel ?_
    linear_combination 9 * a₃ * (3 * a₃ + a₁ * x) ^ 3 * hF -
      (3 * x) ^ 3 * u ^ 3 * (μ ^ 2 * (3 * a₃ + a₁ * x) ^ 2 +
        μ * (3 * a₃ + a₁ * x) * (a₁ * x) + (a₁ * x) ^ 2) * hμ -
      ((a₁ * x) ^ 3 - (3 * a₃ + a₁ * x) ^ 3) * ((u * (3 * x)) ^ 2 +
        u * (3 * x) * (3 * a₃ + a₁ * x) + (3 * a₃ + a₁ * x) ^ 2) * hu
  · refine hv.mul_left_cancel ?_
    linear_combination (-(3 * a₃ + a₁ * x) * u * (μ - ζ)) * hx₀ - y * hu + u * x * hμ -
      u * x * hζ

namespace IsThreeTorsionBasis

variable (h : W.IsThreeTorsionBasis x₁ y₁ x₂ y₂)

include h in
/-- $`\psi_2(P) = 2y_1 + a_1x_1 + a_3` is a unit. -/
private theorem isUnit_ψ₂_fst' : IsUnit (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
  have h₁ := h.isUnit_ψ₂_fst
  rwa [ψ₂, Affine.evalEval_polynomialY] at h₁

include h in
/-- The shear step. If $`\sigma \psi_2(P) = a_4 + 2a_2x_1 - a_1y_1 + 3x_1^2`, the change of
variables $`(1, x_1, \sigma, y_1)` carries {lean}`W` to $`Y^2 + A_1XY + A_3Y = X^3` with
$`A_1 = a_1 + 2\sigma` and $`A_3 = \psi_2(P)` ({name}`a₂` vanishes because $`\Psi_3(x_1) = 0`), and
$`Q` to the point $`(X, Y) = (x_2 - x_1, y_2 - y_1 - \sigma (x_2 - x_1))` of it, at which
$`3X^3 + A_1^2X^2 + 3A_1A_3X + 3A_3^2 = \Psi_3(X) / X` vanishes. -/
private theorem shear_spec {σ : R}
    (hσ : σ * (2 * y₁ + W.a₁ * x₁ + W.a₃) = W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2) :
    W.a₂ - σ * W.a₁ + 3 * x₁ - σ ^ 2 = 0 ∧
      (y₂ - y₁ - σ * (x₂ - x₁)) ^ 2 + (W.a₁ + 2 * σ) * (x₂ - x₁) * (y₂ - y₁ - σ * (x₂ - x₁)) +
        (2 * y₁ + W.a₁ * x₁ + W.a₃) * (y₂ - y₁ - σ * (x₂ - x₁)) = (x₂ - x₁) ^ 3 ∧
      3 * (x₂ - x₁) ^ 3 + (W.a₁ + 2 * σ) ^ 2 * (x₂ - x₁) ^ 2 +
        3 * (W.a₁ + 2 * σ) * (2 * y₁ + W.a₁ * x₁ + W.a₃) * (x₂ - x₁) +
        3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 = 0 := by
  have ha₂ : W.a₂ - σ * W.a₁ + 3 * x₁ - σ ^ 2 = 0 := by
    have h₁ := a₂_mul_ψ₂_sq_eq_eval_Ψ₃ h.equation_fst hσ
    rw [h.eval_Ψ₃_fst] at h₁
    exact (h.isUnit_ψ₂_fst'.pow 2).mul_left_eq_zero.mp h₁
  have hP := h.equation_fst
  rw [Affine.equation_iff] at hP
  set C₁ : VariableChange R := ⟨1, x₁, σ, y₁⟩
  have hC₁ : C₁ • W = ⟨W.a₁ + 2 * σ, 0, 2 * y₁ + W.a₁ * x₁ + W.a₃, 0, 0⟩ := by
    ext <;> simp only [C₁, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
    · exact ha₂
    · ring
    · linear_combination -hσ
    · linear_combination -hP
  have hE : (C₁ • W).toAffine.Equation (x₂ - x₁) (y₂ - y₁ - σ * (x₂ - x₁)) := by
    rw [← Affine.variableChange_equation]
    convert h.equation_snd using 1 <;> simp only [C₁, Units.val_one, one_pow, one_mul] <;> ring
  have hΨ : (C₁ • W).Ψ₃.eval (x₂ - x₁) = 0 := by
    rw [eval_variableChange_Ψ₃]
    simp only [C₁, inv_one, Units.val_one, one_pow, one_mul, sub_add_cancel, h.eval_Ψ₃_snd]
  rw [hC₁, Affine.equation_iff] at hE
  rw [hC₁, eval_Ψ₃] at hΨ
  simp only [b₂, b₄, b₆, b₈] at hE hΨ
  exact ⟨ha₂, by linear_combination hE,
    h.isUnit_sub.mul_right_eq_zero.mp (by linear_combination hΨ)⟩

/-- The shear $`s = (a_4 + 2a_2x_1 - a_1y_1 + 3x_1^2) / \psi_2(P)` makes the tangent at $`P`
horizontal. -/
private theorem slope_spec :
    (W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2) * ↑h.isUnit_ψ₂_fst.unit⁻¹ *
      (2 * y₁ + W.a₁ * x₁ + W.a₃) = W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2 := by
  have hψ : (2 * y₁ + W.a₁ * x₁ + W.a₃) * ↑h.isUnit_ψ₂_fst.unit⁻¹ = 1 := by
    rw [← Affine.evalEval_polynomialY, ← ψ₂]
    exact h.isUnit_ψ₂_fst.mul_val_inv
  linear_combination (W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2) * hψ

/-- The numerator $`v = 3\psi_2(P) + (a_1 + 2s)(x_2 - x_1)` of the scaling is a unit. -/
private theorem isUnit_scalingNumerator :
    IsUnit (3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) + (W.a₁ + 2 *
      ((W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2) * ↑h.isUnit_ψ₂_fst.unit⁻¹)) *
        (x₂ - x₁)) := by
  obtain ⟨-, hE, hF⟩ := h.shear_spec h.slope_spec
  refine isUnit_scaling h.isUnit_three ?_ hE hF
  have hψ := h.isUnit_ψ₂_snd
  rw [ψ₂, Affine.evalEval_polynomialY] at hψ
  convert hψ using 1
  ring

end IsThreeTorsionBasis

variable (h : W.IsThreeTorsionBasis x₁ y₁ x₂ y₂)

/-- The *change of variables to level-three normal form* of a basis $`(P, Q)` of the $`3`-torsion:
$`r = x_1`, $`s = (a_4 + 2a_2x_1 - a_1y_1 + 3x_1^2) / \psi_2(P)`, $`t = y_1` and
$`u = v / (3 (x_2 - x_1))`, where $`v = 3\psi_2(P) + (a_1 + 2s)(x_2 - x_1)`. It carries {lean}`W` to
the level-three normal form with parameter $`\mu = \operatorname{levelThreeParameter}(h)`
({forward}`toLevelThreeNormalForm_smul`), $`P` to $`(0, 0)` and $`Q` to
$`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))` with
$`\zeta = \operatorname{levelThreeRootOfUnity}(h)`, and it is the only change of variables doing so
({forward}`eq_toLevelThreeNormalForm`). -/
noncomputable def toLevelThreeNormalForm : VariableChange R where
  u := h.isUnit_scalingNumerator.unit * (h.isUnit_three.mul h.isUnit_sub).unit⁻¹
  r := x₁
  s := (W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2) * ↑h.isUnit_ψ₂_fst.unit⁻¹
  t := y₁

@[simp]
theorem toLevelThreeNormalForm_u : ((toLevelThreeNormalForm h).u : R) =
    (3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) + (W.a₁ + 2 * (toLevelThreeNormalForm h).s) * (x₂ - x₁)) *
      ↑(h.isUnit_three.mul h.isUnit_sub).unit⁻¹ := by
  simp only [toLevelThreeNormalForm, Units.val_mul, IsUnit.unit_spec]

@[simp] theorem toLevelThreeNormalForm_r : (toLevelThreeNormalForm h).r = x₁ := (rfl)

@[simp]
theorem toLevelThreeNormalForm_s : (toLevelThreeNormalForm h).s =
    (W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2) * ↑h.isUnit_ψ₂_fst.unit⁻¹ :=
  (rfl)

@[simp] theorem toLevelThreeNormalForm_t : (toLevelThreeNormalForm h).t = y₁ := (rfl)

/-- The parameter $`\mu = (a_1 + 2s) / (3u)` of the level-three normal form reached by
{lean}`toLevelThreeNormalForm h`. -/
noncomputable def levelThreeParameter : R :=
  ↑(toLevelThreeNormalForm h).u⁻¹ * (W.a₁ + 2 * (toLevelThreeNormalForm h).s) *
    ↑h.isUnit_three.unit⁻¹

/-- The root $`\zeta = \mu + (y_2 - y_1 - s (x_2 - x_1)) / (u (x_2 - x_1))` of
$`\zeta^2 + \zeta + 1` such that {lean}`toLevelThreeNormalForm h` carries $`Q` to
$`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`. -/
noncomputable def levelThreeRootOfUnity : R :=
  levelThreeParameter h + ↑(toLevelThreeNormalForm h).u⁻¹ *
    (y₂ - y₁ - (toLevelThreeNormalForm h).s * (x₂ - x₁)) * ↑h.isUnit_sub.unit⁻¹

/-- A change of variables {lean}`C` with {lean}`C.r = x₁`, {lean}`C.t = y₁` that satisfies the shear
and scaling equations carries a curve through $`(x_1, y_1)` to the level-three normal form with
parameter {lean}`μ`. -/
private theorem smul_eq_levelThreeNormalForm {C : VariableChange R} {μ : R} (hr : C.r = x₁)
    (ht : C.t = y₁) (hσ : C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃) =
      W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2)
    (hP : y₁ ^ 2 + W.toAffine.a₁ * x₁ * y₁ + W.toAffine.a₃ * y₁ =
      x₁ ^ 3 + W.toAffine.a₂ * x₁ ^ 2 + W.toAffine.a₄ * x₁ + W.toAffine.a₆)
    (ha₁ : W.a₁ + 2 * C.s = C.u * (3 * μ)) (ha₂ : W.a₂ - C.s * W.a₁ + 3 * x₁ - C.s ^ 2 = 0)
    (ha₃ : 2 * y₁ + W.a₁ * x₁ + W.a₃ = C.u ^ 3 * (μ ^ 3 - 1)) :
    C • W = levelThreeNormalForm μ := by
  have hu' := C.u.inv_mul
  ext
  · simp only [variableChange_a₁, levelThreeNormalForm_a₁, ha₁, Units.inv_mul_cancel_left]
  · simp only [variableChange_a₂, hr, levelThreeNormalForm_a₂, ha₂, mul_zero]
  · rw [variableChange_a₃, hr, ht, levelThreeNormalForm_a₃]
    linear_combination (↑C.u⁻¹ : R) ^ 3 * ha₃ +
      (μ ^ 3 - 1) * (((↑C.u⁻¹ : R) * C.u) ^ 2 + (↑C.u⁻¹ : R) * C.u + 1) * hu'
  · rw [variableChange_a₄, hr, ht, levelThreeNormalForm_a₄]
    linear_combination -(↑C.u⁻¹ : R) ^ 4 * hσ
  · rw [variableChange_a₆, hr, ht, levelThreeNormalForm_a₆]
    linear_combination -(↑C.u⁻¹ : R) ^ 6 * hP

/-- The properties of {lean}`toLevelThreeNormalForm h`, {lean}`levelThreeParameter h` and
{lean}`levelThreeRootOfUnity h`. -/
private theorem toLevelThreeNormalForm_spec :
    levelThreeRootOfUnity h ^ 2 + levelThreeRootOfUnity h + 1 = 0 ∧
      toLevelThreeNormalForm h • W = levelThreeNormalForm (levelThreeParameter h) ∧
      x₂ = (toLevelThreeNormalForm h).u ^ 2 *
        -(levelThreeParameter h ^ 2 + levelThreeParameter h + 1) + (toLevelThreeNormalForm h).r ∧
      y₂ = (toLevelThreeNormalForm h).u ^ 3 * ((levelThreeParameter h ^ 2 + levelThreeParameter h +
        1) * (levelThreeParameter h - levelThreeRootOfUnity h)) + (toLevelThreeNormalForm h).u ^ 2 *
          (toLevelThreeNormalForm h).s * -(levelThreeParameter h ^ 2 + levelThreeParameter h + 1) +
        (toLevelThreeNormalForm h).t := by
  have hσ : (toLevelThreeNormalForm h).s * (2 * y₁ + W.a₁ * x₁ + W.a₃) =
      W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2 := h.slope_spec
  have hv : IsUnit (3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) +
      (W.a₁ + 2 * (toLevelThreeNormalForm h).s) * (x₂ - x₁)) := h.isUnit_scalingNumerator
  have hu : ((toLevelThreeNormalForm h).u : R) * (3 * (x₂ - x₁)) = 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) +
      (W.a₁ + 2 * (toLevelThreeNormalForm h).s) * (x₂ - x₁) := by
    rw [toLevelThreeNormalForm_u]
    linear_combination (3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) +
      (W.a₁ + 2 * (toLevelThreeNormalForm h).s) * (x₂ - x₁)) *
        (h.isUnit_three.mul h.isUnit_sub).val_inv_mul
  have hμ : levelThreeParameter h = ↑(toLevelThreeNormalForm h).u⁻¹ *
      (W.a₁ + 2 * (toLevelThreeNormalForm h).s) * ↑h.isUnit_three.unit⁻¹ := rfl
  have hζ : levelThreeRootOfUnity h = levelThreeParameter h + ↑(toLevelThreeNormalForm h).u⁻¹ *
      (y₂ - y₁ - (toLevelThreeNormalForm h).s * (x₂ - x₁)) * ↑h.isUnit_sub.unit⁻¹ := rfl
  have hr : (toLevelThreeNormalForm h).r = x₁ := rfl
  have ht : (toLevelThreeNormalForm h).t = y₁ := rfl
  have hw₃ := h.isUnit_three.val_inv_mul
  have hwₓ := h.isUnit_sub.val_inv_mul
  obtain ⟨ha₂, hE, hF⟩ := h.shear_spec hσ
  have hP := h.equation_fst
  rw [Affine.equation_iff] at hP
  rw [hr, ht]
  generalize toLevelThreeNormalForm h = C at *
  generalize levelThreeRootOfUnity h = ζ at *
  generalize levelThreeParameter h = μ at *
  have hu' := C.u.inv_mul
  -- `μ v = a₁x` and `ζ v = a₁x + 3y` in the coordinates of the scaling step, using `u (3x) = v`
  have hμv : μ * (3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) + (W.a₁ + 2 * C.s) * (x₂ - x₁)) =
      (W.a₁ + 2 * C.s) * (x₂ - x₁) := by
    rw [hμ]
    linear_combination (-(↑C.u⁻¹ * (W.a₁ + 2 * C.s) * ↑h.isUnit_three.unit⁻¹)) * hu +
      (W.a₁ + 2 * C.s) * (x₂ - x₁) * ↑h.isUnit_three.unit⁻¹ * 3 * hu' +
      (W.a₁ + 2 * C.s) * (x₂ - x₁) * hw₃
  have hζv : ζ * (3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) + (W.a₁ + 2 * C.s) * (x₂ - x₁)) =
      (W.a₁ + 2 * C.s) * (x₂ - x₁) + 3 * (y₂ - y₁ - C.s * (x₂ - x₁)) := by
    rw [hζ]
    linear_combination hμv - ↑C.u⁻¹ * (y₂ - y₁ - C.s * (x₂ - x₁)) * ↑h.isUnit_sub.unit⁻¹ * hu +
      3 * (y₂ - y₁ - C.s * (x₂ - x₁)) * ↑h.isUnit_sub.unit⁻¹ * (x₂ - x₁) * hu' +
      3 * (y₂ - y₁ - C.s * (x₂ - x₁)) * hwₓ
  obtain ⟨hζ₀, ha₁, ha₃, hX, hY⟩ :=
    scaling_spec h.isUnit_three h.isUnit_sub hE hF hu hμv hζv
  exact ⟨hζ₀, smul_eq_levelThreeNormalForm hr ht hσ hP ha₁ ha₂ ha₃, by linear_combination hX,
    by linear_combination hY + C.s * hX⟩

/-- The root of unity of a basis of the $`3`-torsion is a root of $`\zeta^2 + \zeta + 1`. -/
theorem levelThreeRootOfUnity_sq_add_levelThreeRootOfUnity_add_one :
    levelThreeRootOfUnity h ^ 2 + levelThreeRootOfUnity h + 1 = 0 :=
  (toLevelThreeNormalForm_spec h).1

/-- *Existence of level-three normal form.* The change of variables {lean}`toLevelThreeNormalForm h`
carries {lean}`W` to the level-three normal form with parameter {lean}`levelThreeParameter h`. -/
theorem toLevelThreeNormalForm_smul :
    toLevelThreeNormalForm h • W = levelThreeNormalForm (levelThreeParameter h) :=
  (toLevelThreeNormalForm_spec h).2.1

/-- The change of variables {lean}`toLevelThreeNormalForm h` carries $`Q = (x_2, y_2)` to a point
with $`x`-coordinate $`-(\mu^2 + \mu + 1)`, where $`\mu = \operatorname{levelThreeParameter}(h)`. -/
theorem toLevelThreeNormalForm_basisPoint_x :
    x₂ = (toLevelThreeNormalForm h).u ^ 2 *
      -(levelThreeParameter h ^ 2 + levelThreeParameter h + 1) + x₁ :=
  (toLevelThreeNormalForm_spec h).2.2.1

/-- The change of variables {lean}`toLevelThreeNormalForm h` carries $`Q = (x_2, y_2)` to a point
with $`y`-coordinate $`(\mu^2 + \mu + 1)(\mu - \zeta)`, where
$`\mu = \operatorname{levelThreeParameter}(h)` and
$`\zeta = \operatorname{levelThreeRootOfUnity}(h)`. -/
theorem toLevelThreeNormalForm_basisPoint_y :
    y₂ = (toLevelThreeNormalForm h).u ^ 3 * ((levelThreeParameter h ^ 2 + levelThreeParameter h +
      1) * (levelThreeParameter h - levelThreeRootOfUnity h)) + (toLevelThreeNormalForm h).u ^ 2 *
        (toLevelThreeNormalForm h).s * -(levelThreeParameter h ^ 2 + levelThreeParameter h + 1) +
      y₁ :=
  (toLevelThreeNormalForm_spec h).2.2.2

/-- The level-three normal form reached by {lean}`toLevelThreeNormalForm h` is elliptic: its
parameter $`\mu` has $`\mu^3 - 1 = u^{-3} \psi_2(P)` a unit. -/
theorem isElliptic_levelThreeNormalForm_levelThreeParameter :
    (levelThreeNormalForm (levelThreeParameter h)).IsElliptic := by
  refine (isElliptic_levelThreeNormalForm_iff _).mpr ⟨h.isUnit_three, ?_⟩
  have h₃ := congr_arg a₃ (toLevelThreeNormalForm_smul h)
  rw [variableChange_a₃, toLevelThreeNormalForm_r, toLevelThreeNormalForm_t,
    levelThreeNormalForm_a₃] at h₃
  rw [← h₃]
  refine ((Units.isUnit _).pow 3).mul ?_
  convert h.isUnit_ψ₂_fst using 1
  rw [ψ₂, Affine.evalEval_polynomialY]
  ring

/-- The identities satisfied by a change of variables to level-three normal form: they determine
$`s`, $`u` and {lean}`μ` in turn. -/
private theorem variableChange_levelThreeNormalForm_spec {C : VariableChange R} {μ : R}
    (hr : C.r = x₁) (ht : C.t = y₁) (hC : C • W = levelThreeNormalForm μ)
    (hx₂ : x₂ = C.u ^ 2 * -(μ ^ 2 + μ + 1) + C.r) :
    C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃) = W.a₄ + 2 * x₁ * W.a₂ - y₁ * W.a₁ + 3 * x₁ ^ 2 ∧
      C.u * (3 * (x₂ - x₁)) = 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) + (W.a₁ + 2 * C.s) * (x₂ - x₁) ∧
      C.u * (3 * μ) = W.a₁ + 2 * C.s := by
  have h₁ : (C • W).a₁ = 3 * μ := by rw [hC, levelThreeNormalForm_a₁]
  have h₃ : (C • W).a₃ = μ ^ 3 - 1 := by rw [hC, levelThreeNormalForm_a₃]
  have h₄ : (C • W).a₄ = 0 := by rw [hC, levelThreeNormalForm_a₄]
  have hw : IsUnit (↑C.u⁻¹ : R) := Units.isUnit _
  have hu := C.u.mul_inv
  rw [variableChange_a₁] at h₁
  rw [variableChange_a₃, hr, ht] at h₃
  rw [variableChange_a₄, hr, ht, (hw.pow 4).mul_right_eq_zero] at h₄
  rw [hr] at hx₂
  have hu₁ : C.u * (3 * μ) = W.a₁ + 2 * C.s := by
    linear_combination -(C.u : R) * h₁ + (W.a₁ + 2 * C.s) * hu
  have hu₃ : C.u ^ 3 * (μ ^ 3 - 1) = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
    linear_combination -(C.u : R) ^ 3 * h₃ +
      (W.a₃ + x₁ * W.a₁ + 2 * y₁) * (((C.u : R) * ↑C.u⁻¹) ^ 2 + (C.u : R) * ↑C.u⁻¹ + 1) * hu
  refine ⟨by linear_combination -h₄, ?_, hu₁⟩
  linear_combination 3 * hu₃ + (x₂ - x₁) * hu₁ + 3 * C.u * (1 - μ) * hx₂

/-- *Uniqueness of level-three normal form.* A change of variables carrying {lean}`W` to a
level-three normal form, $`P` to $`(0, 0)` (that is, with $`r = x_1` and $`t = y_1`) and $`Q` to a
point whose $`x`-coordinate is $`-(\mu^2 + \mu + 1)` (that is, with
$`x_2 = u^2 \cdot -(\mu^2 + \mu + 1) + r`) is {lean}`toLevelThreeNormalForm h`; the $`y`-coordinate
of $`Q` is not needed. -/
theorem eq_toLevelThreeNormalForm {C : VariableChange R} (hr : C.r = x₁) (ht : C.t = y₁) {μ : R}
    (hC : C • W = levelThreeNormalForm μ) (hx₂ : x₂ = C.u ^ 2 * -(μ ^ 2 + μ + 1) + C.r) :
    C = toLevelThreeNormalForm h := by
  obtain ⟨-, hC₀, hx₀, -⟩ := toLevelThreeNormalForm_spec h
  obtain ⟨hs, hu, -⟩ := variableChange_levelThreeNormalForm_spec hr ht hC hx₂
  obtain ⟨hs₀, hu₀, -⟩ := variableChange_levelThreeNormalForm_spec
    (toLevelThreeNormalForm_r h) (toLevelThreeNormalForm_t h) hC₀ hx₀
  have hss : C.s = (toLevelThreeNormalForm h).s :=
    h.isUnit_ψ₂_fst'.mul_right_cancel (hs.trans hs₀.symm)
  ext : 1
  · exact Units.ext <| (h.isUnit_three.mul h.isUnit_sub).mul_right_cancel <| by rw [hu, hu₀, hss]
  · rw [hr, toLevelThreeNormalForm_r]
  · exact hss
  · rw [ht, toLevelThreeNormalForm_t]

/-- The parameter of the level-three normal form reached in {name}`eq_toLevelThreeNormalForm` is
{lean}`levelThreeParameter h`. -/
theorem eq_levelThreeParameter {C : VariableChange R} (hr : C.r = x₁) (ht : C.t = y₁) {μ : R}
    (hC : C • W = levelThreeNormalForm μ) (hx₂ : x₂ = C.u ^ 2 * -(μ ^ 2 + μ + 1) + C.r) :
    μ = levelThreeParameter h := by
  obtain rfl := eq_toLevelThreeNormalForm h hr ht hC hx₂
  obtain ⟨-, hC₀, hx₀, -⟩ := toLevelThreeNormalForm_spec h
  obtain ⟨-, -, hμ⟩ := variableChange_levelThreeNormalForm_spec hr ht hC hx₂
  obtain ⟨-, -, hμ₀⟩ := variableChange_levelThreeNormalForm_spec hr ht hC₀ hx₀
  exact ((toLevelThreeNormalForm h).u.isUnit.mul h.isUnit_three).mul_left_cancel
    (by linear_combination hμ - hμ₀)

/-- For a change of variables as in {name}`eq_toLevelThreeNormalForm` carrying $`Q` to
$`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`, the root of unity {lean}`ζ` is
{lean}`levelThreeRootOfUnity h`. -/
theorem eq_levelThreeRootOfUnity {C : VariableChange R} (hr : C.r = x₁) (ht : C.t = y₁) {μ ζ : R}
    (hC : C • W = levelThreeNormalForm μ) (hx₂ : x₂ = C.u ^ 2 * -(μ ^ 2 + μ + 1) + C.r)
    (hy₂ : y₂ = C.u ^ 3 * ((μ ^ 2 + μ + 1) * (μ - ζ)) + C.u ^ 2 * C.s * -(μ ^ 2 + μ + 1) + C.t) :
    ζ = levelThreeRootOfUnity h := by
  obtain rfl := eq_levelThreeParameter h hr ht hC hx₂
  obtain rfl := eq_toLevelThreeNormalForm h hr ht hC hx₂
  obtain ⟨-, hC₀, hx₀, hy₀⟩ := toLevelThreeNormalForm_spec h
  have hζ : (toLevelThreeNormalForm h).u * (x₂ - x₁) * ζ = y₂ - y₁ -
      (toLevelThreeNormalForm h).s * (x₂ - x₁) +
        (toLevelThreeNormalForm h).u * (x₂ - x₁) * levelThreeParameter h := by
    rw [hr] at hx₂
    rw [ht] at hy₂
    linear_combination -hy₂ + ((toLevelThreeNormalForm h).s -
      (toLevelThreeNormalForm h).u * (levelThreeParameter h - ζ)) * hx₂
  have hζ₀ : (toLevelThreeNormalForm h).u * (x₂ - x₁) * levelThreeRootOfUnity h =
      y₂ - y₁ - (toLevelThreeNormalForm h).s * (x₂ - x₁) +
        (toLevelThreeNormalForm h).u * (x₂ - x₁) * levelThreeParameter h := by
    rw [toLevelThreeNormalForm_r] at hx₀
    rw [toLevelThreeNormalForm_t] at hy₀
    linear_combination -hy₀ + ((toLevelThreeNormalForm h).s -
      (toLevelThreeNormalForm h).u * (levelThreeParameter h - levelThreeRootOfUnity h)) * hx₀
  exact ((toLevelThreeNormalForm h).u.isUnit.mul h.isUnit_sub).mul_left_cancel
    (by linear_combination hζ - hζ₀)

include h in
/-- *Level-three normal form.* Let $`(P, Q)` be a basis of the $`3`-torsion of {lean}`W`, with
$`P = (x_1, y_1)` and $`Q = (x_2, y_2)`. Then exactly one change of variables carries {lean}`W` to a
level-three normal form $`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3`, $`P` to $`(0, 0)` and $`Q` to
$`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))` for a root $`\zeta` of
$`\zeta^2 + \zeta + 1`. Here a point $`(x, y)` of $`C \cdot W` corresponds to the point
$`(u^2x + r, u^3y + u^2sx + t)` of {lean}`W`. -/
theorem existsUnique_variableChange_levelThreeNormalForm :
    ∃! C : VariableChange R, C.r = x₁ ∧ C.t = y₁ ∧ ∃ μ ζ : R, ζ ^ 2 + ζ + 1 = 0 ∧
      C • W = levelThreeNormalForm μ ∧ x₂ = C.u ^ 2 * -(μ ^ 2 + μ + 1) + C.r ∧
      y₂ = C.u ^ 3 * ((μ ^ 2 + μ + 1) * (μ - ζ)) + C.u ^ 2 * C.s * -(μ ^ 2 + μ + 1) + C.t := by
  obtain ⟨hζ, hC, hx₂, hy₂⟩ := toLevelThreeNormalForm_spec h
  exact ⟨toLevelThreeNormalForm h, ⟨rfl, rfl, _, _, hζ, hC, hx₂, hy₂⟩,
    fun _ ⟨hr, ht, _, _, _, hC, hx₂, _⟩ ↦ eq_toLevelThreeNormalForm h hr ht hC hx₂⟩

/-- For elliptic {lean}`W`, a change of variables carrying {lean}`W` to a level-three normal form,
$`(x_1, y_1)` to $`(0, 0)` and $`(x_2, y_2)` to
$`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))` exists exactly when $`(x_1, y_1)`,
$`(x_2, y_2)` is a basis of the $`3`-torsion of {lean}`W`: $`3` is a unit, and they are points of
{lean}`W` at which {name}`Ψ₃` vanishes and {name}`ψ₂` is a unit, with $`x_2 - x_1` a unit. -/
theorem exists_variableChange_levelThreeNormalForm_iff [W.IsElliptic] :
    (∃ C : VariableChange R, C.r = x₁ ∧ C.t = y₁ ∧ ∃ μ ζ : R, ζ ^ 2 + ζ + 1 = 0 ∧
      C • W = levelThreeNormalForm μ ∧ x₂ = C.u ^ 2 * -(μ ^ 2 + μ + 1) + C.r ∧
      y₂ = C.u ^ 3 * ((μ ^ 2 + μ + 1) * (μ - ζ)) + C.u ^ 2 * C.s * -(μ ^ 2 + μ + 1) + C.t) ↔
      W.IsThreeTorsionBasis x₁ y₁ x₂ y₂ := by
  refine ⟨fun ⟨C, hr, ht, μ, ζ, hζ, hC, hx₂, hy₂⟩ ↦ ?_, fun h ↦
    (existsUnique_variableChange_levelThreeNormalForm h).exists⟩
  have : (levelThreeNormalForm μ).IsElliptic := hC ▸ inferInstance
  obtain ⟨h3, hμ⟩ := (isElliptic_levelThreeNormalForm_iff μ).mp this
  -- `μ² + μ + 1` divides the unit `μ³ - 1`, and `(2ζ + 1)² = -3`
  have hμ' : IsUnit (μ ^ 2 + μ + 1) :=
    isUnit_of_mul_isUnit_right (x := μ - 1) (by convert hμ using 1; ring)
  have hζ' : IsUnit (2 * ζ + 1) :=
    (isUnit_pow_iff two_ne_zero).mp (by convert h3.neg using 1; linear_combination 4 * hζ)
  -- the points `(0, 0)` and `Q` of `C • W` correspond to `(x₁, y₁)` and `(x₂, y₂)` on `W`
  have hP₀ : x₁ = C.u ^ 2 * 0 + C.r := by rw [hr]; ring
  have hP₁ : y₁ = C.u ^ 3 * 0 + C.u ^ 2 * C.s * 0 + C.t := by rw [ht]; ring
  have hu := (C.u.isUnit)
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP₀, hP₁, Affine.variableChange_equation, hC]
    exact equation_levelThreeNormalForm_zero μ
  · rw [hx₂, hy₂, Affine.variableChange_equation, hC]
    exact equation_levelThreeNormalForm_basisPoint μ hζ
  · have h := eval_variableChange_Ψ₃ W C 0
    rw [hC, eval_Ψ₃_levelThreeNormalForm_zero, ← hP₀] at h
    exact ((Units.isUnit _).pow 8).mul_right_eq_zero.mp h.symm
  · have h := eval_variableChange_Ψ₃ W C (-(μ ^ 2 + μ + 1))
    rw [hC, eval_Ψ₃_levelThreeNormalForm_basisPoint, ← hx₂] at h
    exact ((Units.isUnit _).pow 8).mul_right_eq_zero.mp h.symm
  · rw [ψ₂, hP₀, hP₁, Affine.variableChange_evalEval_polynomialY, ← ψ₂, hC,
      evalEval_ψ₂_levelThreeNormalForm_zero]
    exact (hu.pow 3).mul hμ
  · rw [ψ₂, hx₂, hy₂, Affine.variableChange_evalEval_polynomialY, ← ψ₂, hC,
      evalEval_ψ₂_levelThreeNormalForm_basisPoint]
    exact (hu.pow 3).mul (hζ'.neg.mul hμ')
  · rw [hx₂, hr, add_sub_cancel_right]
    exact (hu.pow 2).mul hμ'.neg

/-- The change of variables to level-three normal form, its parameter and its root of unity commute
with base change. -/
private theorem toLevelThreeNormalForm_map_spec {A : Type*} [CommRing A] (φ : R →+* A) :
    (toLevelThreeNormalForm h).map φ = toLevelThreeNormalForm (h.map φ) ∧
      φ (levelThreeParameter h) = levelThreeParameter (h.map φ) ∧
      φ (levelThreeRootOfUnity h) = levelThreeRootOfUnity (h.map φ) := by
  obtain ⟨-, hC, hx₂, hy₂⟩ := toLevelThreeNormalForm_spec h
  have hC' : (toLevelThreeNormalForm h).map φ • W.map φ =
      levelThreeNormalForm (φ (levelThreeParameter h)) := by
    rw [map_variableChange, hC, map_levelThreeNormalForm]
  replace hx₂ := congr_arg φ hx₂
  replace hy₂ := congr_arg φ hy₂
  simp only [map_add, map_mul, map_pow, map_neg, map_one, map_sub] at hx₂ hy₂
  exact ⟨eq_toLevelThreeNormalForm (h.map φ) rfl rfl hC' hx₂,
    eq_levelThreeParameter (h.map φ) rfl rfl hC' hx₂,
    eq_levelThreeRootOfUnity (h.map φ) rfl rfl hC' hx₂ hy₂⟩

/-- *Level-three normal form commutes with base change.* The image of
{lean}`toLevelThreeNormalForm h` under a ring homomorphism {lean}`φ` is the change of variables to
level-three normal form of the image basis of the $`3`-torsion of {lean}`W.map φ`. -/
theorem toLevelThreeNormalForm_map {A : Type*} [CommRing A] (φ : R →+* A) :
    (toLevelThreeNormalForm h).map φ = toLevelThreeNormalForm (h.map φ) :=
  (toLevelThreeNormalForm_map_spec h φ).1

/-- The parameter of the level-three normal form commutes with base change. -/
theorem levelThreeParameter_map {A : Type*} [CommRing A] (φ : R →+* A) :
    φ (levelThreeParameter h) = levelThreeParameter (h.map φ) :=
  (toLevelThreeNormalForm_map_spec h φ).2.1

/-- The root of unity of a basis of the $`3`-torsion commutes with base change. -/
theorem levelThreeRootOfUnity_map {A : Type*} [CommRing A] (φ : R →+* A) :
    φ (levelThreeRootOfUnity h) = levelThreeRootOfUnity (h.map φ) :=
  (toLevelThreeNormalForm_map_spec h φ).2.2

/-! ### The universal curve with a basis of its $`3`-torsion -/

namespace UniversalLevelThree

open MvPolynomial (X)

/-- The ring $`\mathbb{Z}[\mu, \zeta] / (\zeta^2 + \zeta + 1)`, with $`\mu = X 0` and
$`\zeta = X 1`. -/
abbrev PolyRing : Type :=
  MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {(X 1 ^ 2 + X 1 + 1 : MvPolynomial (Fin 2) ℤ)}

/-- The level-three normal form over $`\mathbb{Z}[\mu, \zeta] / (\zeta^2 + \zeta + 1)`, with
parameter the class of $`\mu`. -/
noncomputable abbrev polyCurve : WeierstrassCurve PolyRing :=
  levelThreeNormalForm (Ideal.Quotient.mk _ (X 0))

/-- The ring $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`: the ring
$`\mathbb{Z}[\mu, \zeta] / (\zeta^2 + \zeta + 1)` localised away from the discriminant
$`27 (\mu^3 - 1)^3` of the level-three normal form with parameter $`\mu`. -/
abbrev Ring : Type := Localization.Away polyCurve.Δ

/-- The parameter $`\mu` in $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`. -/
noncomputable def parameter : Ring :=
  algebraMap PolyRing Ring (Ideal.Quotient.mk _ (X 0))

/-- The primitive cube root of unity $`\zeta` in $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`. -/
noncomputable def rootOfUnity : Ring :=
  algebraMap PolyRing Ring (Ideal.Quotient.mk _ (X 1))

/-- The root of unity $`\zeta` of $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` is a root of
$`\zeta^2 + \zeta + 1`. -/
theorem rootOfUnity_sq_add_rootOfUnity_add_one : rootOfUnity ^ 2 + rootOfUnity + 1 = 0 := by
  simpa only [rootOfUnity, map_add, map_pow, map_one, map_zero] using
    congr_arg (algebraMap PolyRing Ring)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

/-- The *universal curve with a basis of its $`3`-torsion*: the level-three normal form over
$`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`, with the basis $`(0, 0)`,
$`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`. -/
noncomputable abbrev curve : WeierstrassCurve Ring :=
  polyCurve.baseChange Ring

/-- The universal curve is the level-three normal form with parameter $`\mu`. -/
theorem curve_eq : curve = levelThreeNormalForm parameter := by
  simp [baseChange, parameter]

/-- The universal curve with a basis of its $`3`-torsion is an elliptic curve. -/
instance : curve.IsElliptic where
  isUnit := by
    simpa only [baseChange, map_Δ] using IsLocalization.Away.algebraMap_isUnit polyCurve.Δ

/-- Two ring homomorphisms out of $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` are equal as soon
as they agree on $`\mu` and $`\zeta`. -/
-- `high`, as for Mathlib's `Localization.algHom_ext`, so that `ext` tries this lemma before
-- `RingHom.ext`.
@[ext high]
theorem Ring.ringHom_ext {S : Type*} [Semiring S] {f g : Ring →+* S}
    (h₀ : f parameter = g parameter) (h₁ : f rootOfUnity = g rootOfUnity) : f = g :=
  IsLocalization.ringHom_ext (.powers polyCurve.Δ) <| Ideal.Quotient.ringHom_ext <|
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) <| Fin.forall_fin_two.mpr
      ⟨by simpa only [RingHom.comp_apply, parameter] using h₀,
        by simpa only [RingHom.comp_apply, rootOfUnity] using h₁⟩

variable {μ ζ : R}

/-- The ring homomorphism from $`\mathbb{Z}[\mu, \zeta] / (\zeta^2 + \zeta + 1)` to {lean}`R`
substituting {lean}`μ` and a root {lean}`ζ` of $`\zeta^2 + \zeta + 1`. -/
private noncomputable def polyLift (hζ : ζ ^ 2 + ζ + 1 = 0) : PolyRing →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (Int.castRingHom R) ![μ, ζ]) fun _ ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [hζ]

private theorem polyLift_mk_X_zero (hζ : ζ ^ 2 + ζ + 1 = 0) :
    polyLift (μ := μ) hζ (Ideal.Quotient.mk _ (X 0)) = μ := by
  simp [polyLift]

private theorem polyLift_mk_X_one (hζ : ζ ^ 2 + ζ + 1 = 0) :
    polyLift (μ := μ) hζ (Ideal.Quotient.mk _ (X 1)) = ζ := by
  simp [polyLift]

/-- The *classifying homomorphism* from $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` to {lean}`R`
of an elliptic level-three normal form $`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3` over {lean}`R` with a
root {lean}`ζ` of $`\zeta^2 + \zeta + 1`, sending the parameter to {lean}`μ` and the root of unity
to {lean}`ζ`. -/
noncomputable def lift (hΔ : IsUnit (levelThreeNormalForm μ).Δ) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Ring →+* R :=
  IsLocalization.Away.lift polyCurve.Δ (g := polyLift hζ) <| by
    rw [levelThreeNormalForm_Δ] at hΔ ⊢
    simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat, polyLift_mk_X_zero] using hΔ

/-- The classifying homomorphism sends the parameter to {lean}`μ`. -/
@[simp]
theorem lift_parameter (hΔ : IsUnit (levelThreeNormalForm μ).Δ) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    lift hΔ hζ parameter = μ := by
  rw [lift, parameter, IsLocalization.Away.lift_eq, polyLift_mk_X_zero]

/-- The classifying homomorphism sends the root of unity to {lean}`ζ`. -/
@[simp]
theorem lift_rootOfUnity (hΔ : IsUnit (levelThreeNormalForm μ).Δ) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    lift hΔ hζ rootOfUnity = ζ := by
  rw [lift, rootOfUnity, IsLocalization.Away.lift_eq, polyLift_mk_X_one]

/-- Every elliptic level-three normal form is the base change of the universal one along its
classifying homomorphism. -/
@[simp]
theorem map_lift (hΔ : IsUnit (levelThreeNormalForm μ).Δ) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    curve.map (lift hΔ hζ) = levelThreeNormalForm μ := by
  rw [curve_eq, map_levelThreeNormalForm, lift_parameter]

/-- The classifying homomorphism is unique: a ring homomorphism out of
$`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` along which the universal curve becomes the
level-three normal form with parameter {lean}`μ`, and which sends the root of unity to {lean}`ζ`, is
{name}`lift`. -/
theorem eq_lift (hΔ : IsUnit (levelThreeNormalForm μ).Δ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {f : Ring →+* R} (hf : curve.map f = levelThreeNormalForm μ) (hfζ : f rootOfUnity = ζ) :
    f = lift hΔ hζ := by
  have h3 : IsUnit (3 : R) :=
    ((isElliptic_levelThreeNormalForm_iff μ).mp ⟨hΔ⟩).1
  have h₁ := congr_arg a₁ hf
  rw [curve_eq, map_levelThreeNormalForm, levelThreeNormalForm_a₁, levelThreeNormalForm_a₁] at h₁
  ext
  · rw [lift_parameter]
    exact h3.mul_left_cancel h₁
  · rw [lift_rootOfUnity, hfζ]

/-- The classifying homomorphism is natural in the base ring: followed by a ring homomorphism
{lean}`φ : R →+* S`, the classifying homomorphism of $`(\mu, \zeta)` is that of {lean}`(φ μ, φ ζ)`.
-/
theorem comp_lift {S : Type*} [CommRing S] (φ : R →+* S) (hΔ : IsUnit (levelThreeNormalForm μ).Δ)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    φ.comp (lift hΔ hζ) = lift (μ := φ μ) (ζ := φ ζ)
      (by rw [← map_levelThreeNormalForm, map_Δ]; exact hΔ.map φ)
      (by simpa using congr_arg φ hζ) := by
  ext <;> simp

/-- The *classifying homomorphism* from $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` to {lean}`R`
of a basis $`(P, Q)` of the $`3`-torsion of {lean}`W`: the classifying homomorphism of the
level-three normal form reached by {lean}`toLevelThreeNormalForm h`, with the root of unity
{lean}`levelThreeRootOfUnity h`. -/
noncomputable def classifyingHom : Ring →+* R :=
  lift (isElliptic_levelThreeNormalForm_levelThreeParameter h).isUnit
    (levelThreeRootOfUnity_sq_add_levelThreeRootOfUnity_add_one h)

/-- The classifying homomorphism of a basis of the $`3`-torsion sends the parameter to
{lean}`levelThreeParameter h`. -/
@[simp]
theorem classifyingHom_parameter : classifyingHom h parameter = levelThreeParameter h :=
  lift_parameter ..

/-- The classifying homomorphism of a basis of the $`3`-torsion sends the root of unity to
{lean}`levelThreeRootOfUnity h`. -/
@[simp]
theorem classifyingHom_rootOfUnity : classifyingHom h rootOfUnity = levelThreeRootOfUnity h :=
  lift_rootOfUnity ..

/-- The base change of the universal curve along the classifying homomorphism of a basis of the
$`3`-torsion of {lean}`W` is the level-three normal form reached by
{lean}`toLevelThreeNormalForm h`. -/
@[simp]
theorem map_classifyingHom :
    curve.map (classifyingHom h) = levelThreeNormalForm (levelThreeParameter h) :=
  map_lift ..

/-- The classifying homomorphism of a basis of the $`3`-torsion is natural in the base ring:
followed by a ring homomorphism {lean}`φ : R →+* S`, it is the classifying homomorphism of the image
basis of the $`3`-torsion of {lean}`W.map φ`. -/
theorem comp_classifyingHom {S : Type*} [CommRing S] (φ : R →+* S) :
    φ.comp (classifyingHom h) = classifyingHom (h.map φ) := by
  ext <;> simp [levelThreeParameter_map, levelThreeRootOfUnity_map]

include h in
/-- *The universal property of the curve with a basis of its $`3`-torsion.* Let $`(P, Q)` be a basis
of the $`3`-torsion of {lean}`W`, with $`P = (x_1, y_1)` and $`Q = (x_2, y_2)`. Then there is
exactly one pair of a ring homomorphism $`f` from $`\mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` to
{lean}`R` and a change of variables $`C` such that $`C` carries {lean}`W` to the base change of
{name}`UniversalLevelThree.curve` along $`f`, $`P` to $`(0, 0)` and $`Q` to the image of the
universal second basis point $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`, namely
{lean}`(classifyingHom h, toLevelThreeNormalForm h)`. -/
theorem existsUnique_lift :
    ∃! p : (Ring →+* R) × VariableChange R, p.2.r = x₁ ∧ p.2.t = y₁ ∧ p.2 • W = curve.map p.1 ∧
      x₂ = p.2.u ^ 2 * p.1 (-(parameter ^ 2 + parameter + 1)) + p.2.r ∧
      y₂ = p.2.u ^ 3 * p.1 ((parameter ^ 2 + parameter + 1) * (parameter - rootOfUnity)) +
        p.2.u ^ 2 * p.2.s * p.1 (-(parameter ^ 2 + parameter + 1)) + p.2.t := by
  refine ⟨(classifyingHom h, toLevelThreeNormalForm h), ⟨rfl, rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [map_classifyingHom, toLevelThreeNormalForm_smul]
  · simpa only [map_neg, map_add, map_mul, map_pow, map_one, classifyingHom_parameter,
      toLevelThreeNormalForm_r] using
      toLevelThreeNormalForm_basisPoint_x h
  · simpa only [map_neg, map_add, map_mul, map_pow, map_one, map_sub, classifyingHom_parameter,
      classifyingHom_rootOfUnity, toLevelThreeNormalForm_t] using
      toLevelThreeNormalForm_basisPoint_y h
  rintro ⟨f, C⟩ ⟨hr, ht, hC, hx₂, hy₂⟩
  simp only [map_neg, map_add, map_mul, map_pow, map_one, map_sub] at hx₂ hy₂
  rw [curve_eq, map_levelThreeNormalForm] at hC
  have hfμ := eq_levelThreeParameter h hr ht hC hx₂
  have hfζ := eq_levelThreeRootOfUnity h hr ht hC hx₂ hy₂
  obtain rfl := eq_toLevelThreeNormalForm h hr ht hC hx₂
  simp only [Prod.mk.injEq, and_true]
  ext
  · rw [hfμ, classifyingHom_parameter]
  · rw [hfζ, classifyingHom_rootOfUnity]

end UniversalLevelThree

end WeierstrassCurve

end
