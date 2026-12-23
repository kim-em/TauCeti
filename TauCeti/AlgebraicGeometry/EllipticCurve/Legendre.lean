/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.DivisionPolynomialSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SplittingField.Construction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Legendre form of an elliptic curve

The *Legendre form* of an elliptic curve is $`y^2 = x(x - 1)(x - \lambda)`: the cubic on the right
has its three roots at $`0`, $`1` and $`\lambda`. In Tau Ceti it is the curve
$`\operatorname{freyCurve}(1, B)` with $`B = -\lambda`, whose invariants
{name}`TauCeti.freyCurve_c₄`, {name}`TauCeti.freyCurve_Δ` and {name}`TauCeti.freyCurve_j` specialise
to

  $`c_4 = 16 (B^2 + B + 1)`, $`\Delta = 16 B^2 (B + 1)^2`,
  $`j = 256 (B^2 + B + 1)^3 / (B^2 (B + 1)^2)`.

Away from characteristic $`2` every elliptic curve takes this form after a finite separable
extension of the base field (Silverman, _AEC_, III.1.7). Over a field $`F` with $`2 \ne 0`, suppose
that the $`2`-division polynomial $`4x^3 + b_2x^2 + 2b_4x + b_6` of $`W` factors as
$`4 (x - e_1) (x - e_2) (x - e_3)` with $`e_1 \ne e_2`, and that $`e_2 - e_1 = u^2`. Completing the
square in $`y`, moving $`e_1` to the origin and scaling by $`u` is a change of variables taking $`W`
to the Legendre form with $`\lambda = (e_3 - e_1) / (e_2 - e_1)`. A splitting field of the
$`2`-division polynomial, followed by a splitting field of $`X^2 - (e_2 - e_1)`, supplies the roots
and the square root, and it is separable because the $`2`-division polynomial has nonzero
discriminant $`16 \Delta`.

Since $`j` is an explicit rational function of $`\lambda`, the Legendre form ties the reduction of
an elliptic curve to its $`j`-invariant: this is how the criterion
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction")}`WeierstrassCurve.hasPotentialGoodReduction_of_isInteger_j`
for potential good reduction is proved away from residue characteristic $`2`. In residue
characteristic $`2` the Deuring normal form of
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm` takes its place.

Over an arbitrary commutative ring $`R` the Legendre form is reached from two points of order two
rather than from roots of the $`2`-division polynomial. Let $`(x_1, y_1)` and $`(x_2, y_2)` be
points of $`W` at which $`\psi_2 = 2y + a_1x + a_3` vanishes, and $`u` a unit with
$`x_2 - x_1 = u^2`. If $`W` is elliptic, this already forces $`2` to be a unit
({name}`WeierstrassCurve.isUnit_two_of_evalEval_ψ₂_eq_zero`). Exactly one change of variables with
scaling $`u` then carries $`W` to a Legendre form, $`(x_1, y_1)` to $`(0, 0)` and $`(x_2, y_2)` to
$`(1, 0)` ({forward}`WeierstrassCurve.existsUnique_variableChange_legendre`). It is
{forward}`WeierstrassCurve.toLegendre`, with $`r = x_1`, $`s = -a_1/2` and $`t = y_1`. A change of
variables with scaling $`u` multiplies the invariant differential by $`u`, so fixing $`u` amounts to
fixing the differential $`\omega = u\cdot\omega_W`. The ring
$`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]` with the curve $`y^2 = x(x - 1)(x - \lambda)`
({forward}`WeierstrassCurve.UniversalLegendre.curve`) classifies such data at the level of
equations: an elliptic Weierstrass curve with two such points and such a unit $`u` determines
exactly one ring homomorphism out of it and one change of variables with scaling $`u` to the base
change of the universal curve carrying $`(x_1, y_1)` to $`(0, 0)` and $`(x_2, y_2)` to $`(1, 0)`
({forward}`WeierstrassCurve.UniversalLegendre.existsUnique_legendre`). The parameter $`\lambda`
depends on $`u` only through $`u^2`. This is not yet the representability of the Legendre structures
of Katz and Mazur, an ordered basis of $`E[2]` together with a nowhere-vanishing differential: it
models them only once the two points are identified with a basis of the $`2`-torsion and $`\omega`
with the corresponding differential, which needs the $`2`-torsion subgroup and invariant
differential of an elliptic curve over a general base.

## Main definitions

* {forward}`WeierstrassCurve.toLegendre`: the change of variables to Legendre form with scaling
  $`u`, centred at a point of order two; it commutes with base change
  ({forward}`WeierstrassCurve.toLegendre_map`).
* {forward}`WeierstrassCurve.UniversalLegendre.Ring`,
  {forward}`WeierstrassCurve.UniversalLegendre.curve`: the ring
  $`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]` and the universal Legendre curve over it.
* {forward}`WeierstrassCurve.UniversalLegendre.lift`: the classifying homomorphism from
  $`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]` to $`R` of an element $`l` with $`2l(l - 1)` a
  unit, along which the universal curve becomes $`y^2 = x (x - 1) (x - l)`
  ({forward}`WeierstrassCurve.UniversalLegendre.map_lift`), naturally in $`R`
  ({forward}`WeierstrassCurve.UniversalLegendre.comp_lift`).

## Main results

* {forward}`WeierstrassCurve.exists_variableChange_smul_eq_freyCurve_one`: a curve whose
  $`2`-division polynomial splits, with $`e_2 - e_1` a square, is a change of variables away from
  Legendre form.
* {forward}`WeierstrassCurve.exists_variableChange_smul_baseChange_eq_freyCurve_one`: away from
  characteristic $`2`, an elliptic curve takes Legendre form over a finite separable extension.
* {forward}`WeierstrassCurve.exists_variableChange_smul_eq_freyCurve_one_of_isSepClosed`: over a
  separably closed field of characteristic not $`2`, every elliptic curve is a change of variables
  away from Legendre form.
* {forward}`WeierstrassCurve.toLegendre_smul`: over a ring,
  {forward (full := WeierstrassCurve.toLegendre)}`toLegendre` carries $`W` to Legendre form, with an
  explicit parameter.
* {forward}`WeierstrassCurve.eq_toLegendre`: it is the only change of variables with scaling $`u`
  doing so that sends $`(x_1, y_1)` to $`(0, 0)`.
* {forward}`WeierstrassCurve.existsUnique_variableChange_legendre` and
  {forward}`WeierstrassCurve.exists_variableChange_legendre_iff`: existence and uniqueness together,
  and, for elliptic $`W`, the converse.
* {forward}`WeierstrassCurve.UniversalLegendre.existsUnique_legendre`: the equation-level universal
  property of the universal Legendre curve.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.1.7 and VII.5.5.
* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.9 and 4.6.2, for the Legendre structures.

## Provenance

The {forward}`WeierstrassCurve.UniversalLegendre` namespace is adapted from Tau Ceti's own
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm")}`WeierstrassCurve.UniversalTate`
in {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm`: the ring as a
localisation of a polynomial ring over $`\mathbb{Z}`, and
{forward (full := WeierstrassCurve.UniversalLegendre.Ring.ringHom_ext)}`Ring.ringHom_ext`,
{forward (full := WeierstrassCurve.UniversalLegendre.lift)}`lift`,
{forward (full := WeierstrassCurve.UniversalLegendre.lift_comp_algebraMap)}`lift_comp_algebraMap`,
{forward (full := WeierstrassCurve.UniversalLegendre.lift_algebraMap)}`lift_algebraMap`,
{forward (full := WeierstrassCurve.UniversalLegendre.map_lift)}`map_lift`,
{forward (full := WeierstrassCurve.UniversalLegendre.comp_lift)}`comp_lift` and
{forward (full := WeierstrassCurve.UniversalLegendre.eq_lift)}`eq_lift`, follow the declarations of
the same names there.
-/

public section

universe u

open Polynomial TauCeti

namespace WeierstrassCurve

/-! ### Legendre form over a ring -/

section CommRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x₁ y₁ x₂ y₂ : R}

/-- The *change of variables to Legendre form* with scaling {lean}`u` and centre $`(x_1, y_1)`,
defined when $`2` is a unit: {lean}`u`, $`r = x_1`, $`s = -a_1/2` and $`t = y_1`. When $`(x_1, y_1)`
and $`(x_2, y_2)` are points of order two on {lean}`W` with $`x_2 - x_1 = u^2`, it carries {lean}`W`
to Legendre form, $`(x_1, y_1)` to $`(0, 0)` and $`(x_2, y_2)` to $`(1, 0)`
({forward}`toLegendre_smul`), and it is the only change of variables with scaling {lean}`u` doing so
({forward}`eq_toLegendre`). -/
noncomputable def toLegendre (h2 : IsUnit (2 : R)) (u : Rˣ) (x₁ y₁ : R) : VariableChange R where
  u := u
  r := x₁
  s := -W.a₁ * ↑h2.unit⁻¹
  t := y₁

variable (h2 : IsUnit (2 : R)) (u : Rˣ)

@[simp] theorem toLegendre_u : (W.toLegendre h2 u x₁ y₁).u = u := (rfl)

@[simp] theorem toLegendre_r : (W.toLegendre h2 u x₁ y₁).r = x₁ := (rfl)

@[simp] theorem toLegendre_s : (W.toLegendre h2 u x₁ y₁).s = -W.a₁ * ↑h2.unit⁻¹ := (rfl)

@[simp] theorem toLegendre_t : (W.toLegendre h2 u x₁ y₁).t = y₁ := (rfl)

/-- *Legendre form commutes with base change.* The image of {name}`toLegendre` under a ring
homomorphism {lean}`φ` is the change of variables to Legendre form of {lean}`W.map φ` with scaling
{lean}`φ u` and centre {lean}`(φ x₁, φ y₁)`, where $`2` is again a unit since it is the image of
$`2` under {lean}`φ`. -/
theorem toLegendre_map {A : Type*} [CommRing A] (φ : R →+* A) :
    (W.toLegendre h2 u x₁ y₁).map φ =
      (W.map φ).toLegendre (map_ofNat φ 2 ▸ h2.map φ) (Units.map φ u) (φ x₁) (φ y₁) := by
  have e (h : IsUnit (2 : A)) : Units.map (φ : R →* A) h2.unit = h.unit :=
    Units.ext <| by simp [map_ofNat]
  ext : 1
  · rfl
  · rfl
  · simp only [VariableChange.map, toLegendre_s, ← e, Units.coe_map_inv, MonoidHom.coe_ofClass,
      map_mul, map_neg, map_a₁]
  · rfl

variable {W}

/-- *Existence of Legendre form.* Let $`(x_1, y_1)` and $`(x_2, y_2)` be points of {lean}`W` at
which {name}`ψ₂` vanishes, with $`x_2 - x_1 = u^2`. Then {name}`toLegendre` carries {lean}`W` to the
Legendre form $`y^2 = x(x - 1)(x - \lambda)`, that is $`\operatorname{freyCurve}(1, -\lambda)`, with
$`\lambda = -(b_2/4 + 2x_1 + x_2)/u^2`. Thus $`u^2 \lambda = x_3 - x_1` where
$`x_3 = -b_2/4 - x_1 - x_2` is the $`x`-coordinate of the third point of order two. -/
theorem toLegendre_smul (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0) (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0) (hu : x₂ - x₁ = u ^ 2) :
    W.toLegendre h2 u x₁ y₁ • W =
      freyCurve 1 ((W.b₂ * ↑h2.unit⁻¹ ^ 2 + 2 * x₁ + x₂) * ↑u⁻¹ ^ 2) := by
  -- `x₁` and `x₂` are roots of `Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆`, since `ψ₂² = Ψ₂Sq` on the curve
  have f₁ : 4 * x₁ ^ 3 + W.b₂ * x₁ ^ 2 + 2 * W.b₄ * x₁ + W.b₆ = 0 := by
    simpa [Ψ₂Sq, hψ₁] using (W.evalEval_ψ₂_sq h₁).symm
  have f₂ : 4 * x₂ ^ 3 + W.b₂ * x₂ ^ 2 + 2 * W.b₄ * x₂ + W.b₆ = 0 := by
    simpa [Ψ₂Sq, hψ₂] using (W.evalEval_ψ₂_sq h₂).symm
  rw [ψ₂, Affine.evalEval_polynomialY] at hψ₁ hψ₂
  rw [Affine.equation_iff] at h₁ h₂
  have hi : 2 * (↑h2.unit⁻¹ : R) = 1 := h2.mul_val_inv
  have hv : (u : R) * ↑u⁻¹ = 1 := u.mul_inv
  have hv2 : (↑u⁻¹ : R) ^ 2 * (x₂ - x₁) = 1 := by
    linear_combination (↑u⁻¹ : R) ^ 2 * hu + ((u : R) * ↑u⁻¹ + 1) * hv
  have hb₂ : W.b₂ = W.a₁ ^ 2 + 4 * W.a₂ := (rfl)
  have hb₄ : W.b₄ = 2 * W.a₄ + W.a₁ * W.a₃ := (rfl)
  have hx : IsUnit (x₁ - x₂) := IsUnit.of_mul_eq_one (-(↑u⁻¹ : R) ^ 2) (by linear_combination hv2)
  -- so the sum of the other two roots is determined by each of them
  have hG : 4 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + W.b₂ * (x₁ + x₂) + 2 * W.b₄ = 0 :=
    hx.mul_right_eq_zero.mp (by linear_combination f₁ - f₂)
  ext
  · rw [variableChange_a₁, freyCurve_a₁, toLegendre_u, toLegendre_s]
    linear_combination -((↑u⁻¹ : R) * W.a₁) * hi
  · rw [variableChange_a₂, freyCurve_a₂, toLegendre_u, toLegendre_s, toLegendre_r]
    linear_combination (-((↑u⁻¹ : R) ^ 2 * (W.a₂ * (2 * ↑h2.unit⁻¹ + 1) +
      W.a₁ ^ 2 * ↑h2.unit⁻¹))) * hi - hv2 - (↑h2.unit⁻¹ : R) ^ 2 * (↑u⁻¹ : R) ^ 2 * hb₂
  · rw [variableChange_a₃, freyCurve_a₃, toLegendre_u, toLegendre_r, toLegendre_t]
    linear_combination (↑u⁻¹ : R) ^ 3 * hψ₁
  · rw [variableChange_a₄, freyCurve_a₄, toLegendre_u, toLegendre_s, toLegendre_r, toLegendre_t]
    linear_combination (↑u⁻¹ : R) ^ 4 * ((↑h2.unit⁻¹ : R) ^ 2 * hG +
      (-(2 * ↑h2.unit⁻¹ + 1) * (W.a₄ + 2 * W.a₂ * x₁ + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) -
        ↑h2.unit⁻¹ * (W.a₁ * W.a₃ + W.a₁ ^ 2 * x₁) + W.a₁ * y₁) * hi -
      2 * (↑h2.unit⁻¹ : R) ^ 2 * x₁ * hb₂ - 2 * (↑h2.unit⁻¹ : R) ^ 2 * hb₄) -
      (W.b₂ * ↑h2.unit⁻¹ ^ 2 + 2 * x₁ + x₂) * (↑u⁻¹ : R) ^ 2 * hv2
  · rw [variableChange_a₆, freyCurve_a₆, toLegendre_u, toLegendre_r, toLegendre_t]
    linear_combination -(↑u⁻¹ : R) ^ 6 * h₁

/-- If {name}`ψ₂` vanishes at the coordinate pairs $`(x_1, y_1)` and $`(x_2, y_2)` and
$`x_2 - x_1 = u^2`, the change of variables {name}`toLegendre` with centre $`(x_1, y_1)` carries
$`(x_2, y_2)` to $`(1, 0)`: $`u^2 \cdot 1 + r = x_2` and $`u^3 \cdot 0 + u^2 s \cdot 1 + t = y_2`.
Neither pair need lie on {lean}`W`. -/
theorem toLegendre_one_zero (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0) (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0)
    (hu : x₂ - x₁ = u ^ 2) :
    ((W.toLegendre h2 u x₁ y₁).u : R) ^ 2 + (W.toLegendre h2 u x₁ y₁).r = x₂ ∧
      ((W.toLegendre h2 u x₁ y₁).u : R) ^ 2 * (W.toLegendre h2 u x₁ y₁).s +
        (W.toLegendre h2 u x₁ y₁).t = y₂ := by
  rw [ψ₂, Affine.evalEval_polynomialY] at hψ₁ hψ₂
  have hi : 2 * (↑h2.unit⁻¹ : R) = 1 := h2.mul_val_inv
  simp only [toLegendre_u, toLegendre_r, toLegendre_s, toLegendre_t]
  refine ⟨by linear_combination -hu, ?_⟩
  linear_combination -(↑h2.unit⁻¹ : R) * hψ₂ + ↑h2.unit⁻¹ * hψ₁ + W.a₁ * ↑h2.unit⁻¹ * hu +
    (y₂ - y₁) * hi

/-- *Uniqueness of Legendre form.* A change of variables with scaling {lean}`u` carrying {lean}`W`
to a curve {lean}`freyCurve 1 B` and $`(x_1, y_1)` to $`(0, 0)` (that is, with $`r = x_1` and
$`t = y_1`) is {name}`toLegendre`. -/
theorem eq_toLegendre {C : VariableChange R} (hu : C.u = u) (hr : C.r = x₁) (ht : C.t = y₁)
    {B : R} (hC : C • W = freyCurve 1 B) : C = W.toLegendre h2 u x₁ y₁ := by
  have h₁ : (C • W).a₁ = 0 := by simp [hC]
  rw [variableChange_a₁, (Units.isUnit _).mul_right_eq_zero] at h₁
  have hi : 2 * (↑h2.unit⁻¹ : R) = 1 := h2.mul_val_inv
  ext : 1
  · rw [toLegendre_u, hu]
  · rw [toLegendre_r, hr]
  · rw [toLegendre_s]
    linear_combination ↑h2.unit⁻¹ * h₁ - C.s * hi
  · rw [toLegendre_t, ht]

include h2 in
/-- *Legendre form.* Let $`(x_1, y_1)` and $`(x_2, y_2)` be points of {lean}`W` at which the
$`2`-division polynomial {name}`ψ₂` vanishes, with $`x_2 - x_1 = u^2` for a unit {lean}`u`, over a
ring in which $`2` is a unit. Then exactly one change of variables with scaling {lean}`u` carries
{lean}`W` to a Legendre form $`y^2 = x(x - 1)(x - \lambda)` (a curve
$`\operatorname{freyCurve}(1, B)`, with $`B = -\lambda`), $`(x_1, y_1)` to $`(0, 0)` and
$`(x_2, y_2)` to $`(1, 0)`. A change of variables with scaling {lean}`u` multiplies the invariant
differential by {lean}`u`, so this is the Legendre normalisation of the triple
$`((x_1, y_1), (x_2, y_2), \omega)`, for the differential $`\omega` that is {lean}`u` times the
invariant differential of {lean}`W`. -/
theorem existsUnique_variableChange_legendre (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0)
    (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0) (hu : x₂ - x₁ = u ^ 2) :
    ∃! C : VariableChange R, C.u = u ∧ C.r = x₁ ∧ C.t = y₁ ∧ (C.u : R) ^ 2 + C.r = x₂ ∧
      (C.u : R) ^ 2 * C.s + C.t = y₂ ∧ ∃ B : R, C • W = freyCurve 1 B :=
  ⟨W.toLegendre h2 u x₁ y₁, ⟨toLegendre_u .., toLegendre_r .., toLegendre_t ..,
    (toLegendre_one_zero h2 u hψ₁ hψ₂ hu).1, (toLegendre_one_zero h2 u hψ₁ hψ₂ hu).2, _,
      toLegendre_smul h2 u h₁ h₂ hψ₁ hψ₂ hu⟩,
    fun _ ⟨hu, hr, ht, _, _, _, hC⟩ ↦ eq_toLegendre h2 u hu hr ht hC⟩

/-- For an elliptic {lean}`W`, a change of variables with scaling {lean}`u` carrying {lean}`W` to a
Legendre form, $`(x_1, y_1)` to $`(0, 0)` and $`(x_2, y_2)` to $`(1, 0)` exists exactly when these
are points of {lean}`W` at which {name}`ψ₂` vanishes and $`x_2 - x_1 = u^2`. The ring is then
automatically one in which $`2` is a unit ({name}`isUnit_two_of_evalEval_ψ₂_eq_zero`). -/
theorem exists_variableChange_legendre_iff [W.IsElliptic] :
    (∃ C : VariableChange R, C.u = u ∧ C.r = x₁ ∧ C.t = y₁ ∧ (C.u : R) ^ 2 + C.r = x₂ ∧
      (C.u : R) ^ 2 * C.s + C.t = y₂ ∧ ∃ B : R, C • W = freyCurve 1 B) ↔
      W.toAffine.Equation x₁ y₁ ∧ W.toAffine.Equation x₂ y₂ ∧ W.ψ₂.evalEval x₁ y₁ = 0 ∧
        W.ψ₂.evalEval x₂ y₂ = 0 ∧ x₂ - x₁ = u ^ 2 := by
  refine ⟨fun ⟨C, hu, hr, ht, hx₂, hy₂, B, hC⟩ ↦ ?_, fun ⟨h₁, h₂, hψ₁, hψ₂, hu⟩ ↦ ?_⟩
  · -- `(0, 0)` and `(1, 0)` are points of order two on `freyCurve 1 B`, and `C` carries
    -- `(x₁, y₁)` and `(x₂, y₂)` to them
    have e₀ := (Affine.variableChange_equation W C 0 0).mpr
      (by rw [hC]; exact Affine.equation_zero.mpr (freyCurve_a₆ 1 B))
    have e₁ := (Affine.variableChange_equation W C 1 0).mpr
      (by rw [hC, Affine.equation_iff]; simp)
    have p₀ := Affine.variableChange_evalEval_polynomialY W C 0 0
    have p₁ := Affine.variableChange_evalEval_polynomialY W C 1 0
    simp only [mul_zero, mul_one, zero_add, add_zero, hC] at e₀ e₁ p₀ p₁
    rw [hr, ht] at e₀ p₀
    rw [hx₂, hy₂] at e₁ p₁
    refine ⟨e₀, e₁, ?_, ?_, by rw [← hx₂, hr, hu, add_sub_cancel_right]⟩
    · rw [ψ₂, p₀, Affine.evalEval_polynomialY]
      simp
    · rw [ψ₂, p₁, Affine.evalEval_polynomialY]
      simp
  · have h2 := W.isUnit_two_of_evalEval_ψ₂_eq_zero hψ₁ hψ₂ (hu ▸ (u.isUnit.pow 2))
    exact (existsUnique_variableChange_legendre h2 u h₁ h₂ hψ₁ hψ₂ hu).exists

end CommRing

/-! ### Legendre form over a field -/

section Field

variable {F : Type*} [Field F] {W : WeierstrassCurve F}

/-- *Legendre form.* If $`2 \ne 0`, the $`2`-division polynomial of {lean}`W` factors as
$`4 (X - e_1) (X - e_2) (X - e_3)` with $`e_1 \ne e_2`, and $`e_2 - e_1 = u^2`, then a change of
variables takes {lean}`W` to the Legendre form $`y^2 = x(x - 1)(x - \lambda)` with
$`\lambda = (e_3 - e_1) / (e_2 - e_1)`, that is to $`\operatorname{freyCurve}(1, -\lambda)`. It
completes the square in $`y`, moves {lean}`e₁` to the origin and scales $`x` by $`u^2`: it is
{name}`toLegendre` centred at the point $`(e_1, -(a_1e_1 + a_3)/2)` of order two. -/
theorem exists_variableChange_smul_eq_freyCurve_one (h2 : (2 : F) ≠ 0) {e₁ e₂ e₃ u : F}
    (h : W.twoTorsionPolynomial.toPoly = C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (he : e₂ ≠ e₁) (hu : u ^ 2 = e₂ - e₁) :
    ∃ C : VariableChange F, C • W = freyCurve 1 ((e₁ - e₃) / (e₂ - e₁)) := by
  -- the coefficients of the `2`-division polynomial are the elementary symmetric functions
  rw [Cubic.C_mul_prod_X_sub_C_eq, Cubic.toPoly_injective, twoTorsionPolynomial] at h
  simp only [Cubic.mk.injEq, true_and] at h
  obtain ⟨hb₂, hb₄, hb₆⟩ := h
  have hα : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr he
  have hu0 : u ≠ 0 := by rintro rfl; exact hα (by rw [← hu]; ring)
  -- `(eᵢ, -(a₁eᵢ + a₃)/2)` is a point of `W` at which `ψ₂` vanishes
  have hψ (e : F) : W.ψ₂.evalEval e (-(W.a₁ * e + W.a₃) / 2) = 0 := by
    rw [ψ₂, Affine.evalEval_polynomialY]
    field_simp
    ring
  have heq (e : F) (he : (e - e₁) * (e - e₂) * (e - e₃) = 0) :
      W.toAffine.Equation e (-(W.a₁ * e + W.a₃) / 2) := by
    rw [Affine.equation_iff]
    field_simp
    have hb₂' : W.b₂ = W.a₁ ^ 2 + 4 * W.a₂ := (rfl)
    have hb₄' : W.b₄ = 2 * W.a₄ + W.a₁ * W.a₃ := (rfl)
    have hb₆' : W.b₆ = W.a₃ ^ 2 + 4 * W.a₆ := (rfl)
    linear_combination -(e ^ 2 * (hb₂ - hb₂') + e * (hb₄ - 2 * hb₄') + hb₆ - hb₆') - 4 * he
  refine ⟨W.toLegendre h2.isUnit (Units.mk0 u hu0) e₁ (-(W.a₁ * e₁ + W.a₃) / 2), ?_⟩
  rw [toLegendre_smul h2.isUnit _ (heq e₁ (by ring)) (heq e₂ (by ring)) (hψ e₁) (hψ e₂)
    (by rw [Units.val_mk0, hu])]
  congr 1
  simp only [hb₂, Units.val_inv_eq_inv_val, Units.val_mk0, IsUnit.unit_spec, inv_pow, hu]
  field_simp
  ring

/-- *Legendre form over a finite separable extension.* Away from characteristic $`2`, an
elliptic curve over {lean}`K` becomes isomorphic to a curve $`y^2 = x (x - 1) (x + B)` over a finite
separable extension $`L` of {lean}`K`: one obtained by adjoining the roots $`e_1, e_2, e_3` of its
$`2`-division polynomial and a square root of $`e_2 - e_1`. -/
theorem exists_variableChange_smul_baseChange_eq_freyCurve_one {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h2 : (2 : K) ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : Algebra.IsSeparable K L) (C : VariableChange L) (B : L),
      C • W.baseChange L = freyCurve 1 B := by
  have : NeZero (2 : K) := ⟨h2⟩
  set P := W.twoTorsionPolynomial
  have hPa : P.a = 4 := W.twoTorsionPolynomial_a
  have ha : P.a ≠ 0 := W.twoTorsionPolynomial_a_ne_zero
  -- the roots of the `2`-division polynomial, in its splitting field `L₁`
  let L₁ := SplittingField P.toPoly
  have hsplit : (P.toPoly.map (algebraMap K L₁)).Splits := SplittingField.splits P.toPoly
  obtain ⟨e₁, e₂, e₃, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hsplit
  obtain ⟨h12, -, -⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic h2.isUnit)
  have hsep₁ : P.toPoly.Separable := W.Ψ₂Sq_eq ▸ W.separable_Ψ₂Sq (by exact_mod_cast h2)
  have : IsGalois K L₁ := IsGalois.of_separable_splitting_field hsep₁
  -- a square root of `e₂ - e₁`, in the splitting field `L` of `X² - (e₂ - e₁)` over `L₁`
  have h2₁ : ((2 : ℕ) : L₁) ≠ 0 := by
    rw [Nat.cast_ofNat, ← map_ofNat (algebraMap K L₁)]
    exact (_root_.map_ne_zero _).mpr h2
  let L := SplittingField (X ^ 2 - C (e₂ - e₁) : L₁[X])
  have : IsGalois L₁ L := IsGalois.of_separable_splitting_field
    (separable_X_pow_sub_C _ h2₁ (sub_ne_zero.mpr (Ne.symm h12)))
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.trans K L₁ L
  have : FiniteDimensional K L := Module.Finite.trans L₁ L
  obtain ⟨u, hu⟩ := (SplittingField.splits (X ^ 2 - C (e₂ - e₁) : L₁[X])).exists_eval_eq_zero
    (by rw [degree_map, degree_X_pow_sub_C two_pos]; norm_num)
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C, sub_eq_zero] at hu
  -- the factorisation of the `2`-division polynomial of the base change to `L`
  set ψ := algebraMap L₁ L
  have hfac : (W.baseChange L).twoTorsionPolynomial.toPoly =
      C 4 * (X - C (ψ e₁)) * (X - C (ψ e₂)) * (X - C (ψ e₃)) := by
    have h := congrArg (Polynomial.map ψ) (Cubic.eq_prod_three_roots ha h3)
    rw [Cubic.map_toPoly, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at h
    rw [hPa, map_ofNat, map_ofNat] at h
    have hmap : (W.baseChange L).twoTorsionPolynomial = Cubic.map (algebraMap K L) P := by
      simp only [twoTorsionPolynomial, Cubic.map, baseChange, map_b₂, map_b₄, map_b₆, map_mul,
        map_ofNat, P]
    rw [hmap, Cubic.map_toPoly, h]
  have he : ψ e₂ ≠ ψ e₁ := fun h ↦ h12 (ψ.injective h).symm
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap K L) 2]
    exact (_root_.map_ne_zero _).mpr h2
  obtain ⟨C, hC⟩ := exists_variableChange_smul_eq_freyCurve_one h2L hfac he (by rw [hu, map_sub])
  exact ⟨L, _, _, ‹_›, ‹_›, C, _, hC⟩

/-- *Legendre form over a separably closed field* (Silverman III.1.7(a)). Over a separably
closed field in which $`2 \ne 0`, every elliptic curve is a change of variables away from a curve
$`y^2 = x (x - 1) (x + B)`. The $`2`-division polynomial is separable, since its discriminant is
$`16 \Delta \ne 0`, so its roots lie in the field, and so does a square root of their difference. -/
theorem exists_variableChange_smul_eq_freyCurve_one_of_isSepClosed [IsSepClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] (h2 : (2 : F) ≠ 0) :
    ∃ (C : VariableChange F) (B : F), C • W = freyCurve 1 B := by
  have : NeZero (2 : F) := ⟨h2⟩
  set P := W.twoTorsionPolynomial
  have ha : P.a ≠ 0 := W.twoTorsionPolynomial_a_ne_zero
  -- the `2`-division polynomial is separable, so it has three distinct roots in `F`
  have hsep : P.toPoly.Separable := W.Ψ₂Sq_eq ▸ W.separable_Ψ₂Sq (by exact_mod_cast h2)
  obtain ⟨e₁, e₂, e₃, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id F) ha).mp
    (by rw [Polynomial.map_id]; exact IsSepClosed.splits_of_separable _ hsep)
  obtain ⟨h12, -, -⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic h2.isUnit)
  have hfac := Cubic.eq_prod_three_roots ha h3
  rw [Cubic.map_toPoly, Polynomial.map_id, RingHom.id_apply, twoTorsionPolynomial_a] at hfac
  have : NeZero ((2 : ℕ) : F) := ⟨by rwa [Nat.cast_ofNat]⟩
  obtain ⟨u, hu⟩ := IsSepClosed.exists_pow_nat_eq (e₂ - e₁) 2
  obtain ⟨C, hC⟩ := exists_variableChange_smul_eq_freyCurve_one h2 hfac (Ne.symm h12) hu
  exact ⟨C, _, hC⟩

end Field

/-! ### The universal Legendre curve over $`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]` -/

namespace UniversalLegendre

/-- The ring $`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]`: the polynomial ring
$`\mathbb{Z}[\lambda]` localised away from $`2\lambda(\lambda - 1)`. -/
abbrev Ring : Type := Localization.Away (2 * X * (X - 1) : ℤ[X])

/-- The parameter $`\lambda` of $`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]`. -/
noncomputable abbrev param : Ring := algebraMap ℤ[X] Ring X

/-- The *universal Legendre curve* $`y^2 = x(x - 1)(x - \lambda)`, over
$`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]`, with its points $`(0, 0)` and $`(1, 0)` of
order two. Let $`W` be an elliptic Weierstrass curve with points $`(x_1, y_1)` and $`(x_2, y_2)` of
order two, and $`u` a unit with $`x_2 - x_1 = u^2`. Then there is exactly one pair of a ring
homomorphism and a change of variables with scaling $`u` carrying $`W` to the base change of this
curve along it, $`(x_1, y_1)` to $`(0, 0)` and $`(x_2, y_2)` to $`(1, 0)`
({forward}`existsUnique_legendre`). -/
-- A `def` rather than an `abbrev`, so that `map_lift` rather than `TauCeti.map_freyCurve` is the
-- simp normal form of its base changes.
noncomputable def curve : WeierstrassCurve Ring := freyCurve 1 (-param)

/-- The universal Legendre curve is the Legendre form $`y^2 = x(x - 1)(x - \lambda)` with parameter
$`\lambda`. Not {attr}`@[simp]`, so that {forward}`map_lift` stays the simp normal form of its base
changes. -/
theorem curve_def : curve = freyCurve 1 (-param) := (rfl)

variable {R : Type*} [CommRing R]

/-- The universal Legendre curve is an elliptic curve. -/
instance : curve.IsElliptic := by
  rw [curve_def, ← legendre_eq_freyCurve, isElliptic_legendre_iff]
  have h := IsLocalization.Away.algebraMap_isUnit (S := Ring) (2 * X * (X - 1) : ℤ[X])
  rwa [map_mul, map_mul, map_sub, map_ofNat, map_one] at h

/-- Two ring homomorphisms out of $`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]` are equal as
soon as they agree on the parameter $`\lambda`. -/
-- `high`, as for Mathlib's `Localization.algHom_ext`, so that `ext` tries this lemma before
-- `RingHom.ext`.
@[ext high]
theorem Ring.ringHom_ext {S : Type*} [Semiring S] {f g : Ring →+* S} (h : f param = g param) :
    f = g :=
  IsLocalization.ringHom_ext (.powers (2 * X * (X - 1) : ℤ[X])) <|
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simpa using h)

/-- The *classifying homomorphism* from $`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]` to $`R`
of an element {lean}`l` of {lean}`R` with $`2l(l - 1)` a unit, sending $`\lambda` to {lean}`l`. -/
noncomputable def lift {l : R} (h : IsUnit (2 * l * (l - 1))) : Ring →+* R :=
  IsLocalization.Away.lift (2 * X * (X - 1) : ℤ[X])
    (g := Polynomial.eval₂RingHom (Int.castRingHom R) l) (by simpa using h)

/-- Restricted to the polynomial ring $`\mathbb{Z}[\lambda]`, the classifying homomorphism
substitutes {lean}`l` for $`\lambda`. Use this shape when composing ring maps and
{forward}`lift_algebraMap` when rewriting underneath an application. -/
theorem lift_comp_algebraMap {l : R} (h : IsUnit (2 * l * (l - 1))) :
    (lift h).comp (algebraMap ℤ[X] Ring) = Polynomial.eval₂RingHom (Int.castRingHom R) l :=
  IsLocalization.Away.lift_comp ..

/-- The pointwise form of {name}`lift_comp_algebraMap`. -/
theorem lift_algebraMap {l : R} (h : IsUnit (2 * l * (l - 1))) (p : ℤ[X]) :
    lift h (algebraMap ℤ[X] Ring p) = Polynomial.eval₂RingHom (Int.castRingHom R) l p :=
  IsLocalization.Away.lift_eq ..

@[simp]
theorem lift_param {l : R} (h : IsUnit (2 * l * (l - 1))) : lift h param = l := by
  simp [lift]

/-- The classifying homomorphism is natural in the base ring: followed by a ring homomorphism
{lean}`φ : R →+* S`, the classifying homomorphism of {lean}`l` is that of {lean}`φ l`. -/
theorem comp_lift {S : Type*} [CommRing S] (φ : R →+* S) {l : R} (h : IsUnit (2 * l * (l - 1))) :
    φ.comp (lift h) = lift (l := φ l)
      (by rw [← map_ofNat φ 2, ← map_one φ, ← map_sub, ← map_mul, ← map_mul]; exact h.map φ) := by
  ext
  simp

/-- The classifying homomorphism is unique: a ring homomorphism out of
$`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]` sending $`\lambda` to {lean}`l` is {name}`lift`.
-/
theorem eq_lift {l : R} (h : IsUnit (2 * l * (l - 1))) {f : Ring →+* R} (hf : f param = l) :
    f = lift h := by
  ext
  rw [hf, lift_param]

/-- Every Legendre form $`y^2 = x (x - 1) (x - l)` with $`2l(l - 1)` a unit is the base change of
the universal Legendre curve along its classifying homomorphism. -/
@[simp]
theorem map_lift {l : R} (h : IsUnit (2 * l * (l - 1))) :
    curve.map (lift h) = freyCurve 1 (-l) := by
  simp [curve]

variable {W : WeierstrassCurve R} {x₁ y₁ x₂ y₂ : R} (u : Rˣ)

/-- *The universal Legendre curve classifies Legendre normalisations.* Let {lean}`W` be an elliptic
Weierstrass curve, $`(x_1, y_1)` and $`(x_2, y_2)` points of {lean}`W` at which {name}`ψ₂` vanishes,
and {lean}`u` a unit with $`x_2 - x_1 = u^2`. Then there is exactly one pair of a ring homomorphism
$`f` from $`\mathbb{Z}[1/2][\lambda, 1/\lambda(\lambda - 1)]` to $`R` and a change of variables
{name}`C` with scaling {lean}`u` such that {name}`C` carries {lean}`W` to the base change of the
universal Legendre curve along $`f`, $`(x_1, y_1)` to $`(0, 0)` and $`(x_2, y_2)` to $`(1, 0)`. This
is an equation-level statement: it models the Legendre structures of Katz and Mazur only after
identifying the two points with a basis of $`E[2]` and {lean}`u` with the differential {lean}`u`
times the invariant differential of {lean}`W`. -/
theorem existsUnique_legendre [W.IsElliptic] (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0)
    (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0) (hu : x₂ - x₁ = u ^ 2) :
    ∃! p : (Ring →+* R) × VariableChange R, p.2.u = u ∧ p.2.r = x₁ ∧ p.2.t = y₁ ∧
      (p.2.u : R) ^ 2 + p.2.r = x₂ ∧ (p.2.u : R) ^ 2 * p.2.s + p.2.t = y₂ ∧
        p.2 • W = curve.map p.1 := by
  have h2 := W.isUnit_two_of_evalEval_ψ₂_eq_zero hψ₁ hψ₂ (hu ▸ (u.isUnit.pow 2))
  obtain ⟨C, ⟨hCu, hCr, hCt, hCx, hCy, B, hC⟩, hCuniq⟩ :=
    existsUnique_variableChange_legendre h2 u h₁ h₂ hψ₁ hψ₂ hu
  have hB : IsUnit (2 * -B * (-B - 1)) := by
    rw [← isElliptic_legendre_iff, legendre_eq_freyCurve, neg_neg, ← hC]
    infer_instance
  refine ⟨(lift hB, C), ⟨hCu, hCr, hCt, hCx, hCy, ?_⟩,
    fun ⟨f, D⟩ ⟨hDu, hDr, hDt, hDx, hDy, hD⟩ ↦ ?_⟩
  · rw [hC, map_lift, neg_neg]
  rw [curve_def, map_freyCurve, map_one, map_neg] at hD
  obtain rfl : D = C := hCuniq D ⟨hDu, hDr, hDt, hDx, hDy, _, hD⟩
  -- comparing `a₄` of the two Legendre forms gives `f λ = -B`
  have hf : f param = -B := by simpa using congrArg a₄ (hD.symm.trans hC)
  rw [eq_lift hB hf]

end UniversalLegendre

end WeierstrassCurve

end
