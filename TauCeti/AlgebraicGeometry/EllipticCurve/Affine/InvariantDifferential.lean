/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Separating
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant differential of an elliptic curve

For an elliptic curve $`E` over a field $`F` this file constructs the invariant differential
$`\omega = dx / (2y + a_1x + a_3)` inside the module of Kähler differentials $`\Omega[K(E)/F]` of
the function field, and proves that $`\omega` is a basis: $`\Omega[K(E)/F]` is a one-dimensional
$`K(E)`-vector space, so every differential of $`K(E)` is $`c \cdot \omega` for a unique
$`c \in K(E)`.

The imported function-field API proves that $`x` is a separating element of $`K(E)/F`. The general
separating-element API then says that $`dx` is a basis of the Kähler differentials; rescaling it
by $`W_Y^{-1}` gives the invariant-differential basis.

## Main definitions

* {forward}`WeierstrassCurve.Affine.invariantDifferentialDenom`: the denominator $`2y + a_1x + a_3`.
* {forward}`WeierstrassCurve.Affine.invariantDifferential`: the invariant differential $`\omega`, as
  an element of $`\Omega[K(E)/F]`.
* {forward}`WeierstrassCurve.Affine.invariantDifferentialBasis`: $`\omega` as a basis of
  $`\Omega[K(E)/F]`.
* {forward}`WeierstrassCurve.Affine.zsmul_invariantDifferential_eq_zero_iff`: an integer multiple of
  $`\omega` vanishes exactly when the integer does in the base field.

## Main results

* {forward}`WeierstrassCurve.Affine.invariantDifferentialDenom_ne_zero`: the denominator is nonzero.
* {forward}`WeierstrassCurve.Affine.invariantDifferentialDenom_sq`: its square is
  $`\Psi_2\mathrm{Sq}(x) = 4x^3 + b_2x^2 + 2b_4x + b_6`.
* {forward}`WeierstrassCurve.Affine.existsUnique_smul_invariantDifferential`: every differential is
  $`c \cdot \omega` for a unique $`c`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.1 and III.5.

Silverman's III.1.5 says more than anything proved here: that $`\operatorname{div}(\omega) = 0`, so
that $`\omega` is regular and nonvanishing at every point. This file proves that $`\omega` is a
_basis_ of $`\Omega[K(E)/F]`, which does not imply that — a nonzero rational differential may have
both zeros and poles. The divisor statement is proved, through the Kähler–Weil comparison, as
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.InvariantDifferential")}`WeierstrassCurve.Affine.weilDifferentialDivisor_invariantDifferential`
in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.InvariantDifferential`.

## Provenance

Ported from the AINTLIB HasseWeil project (Chris Birkbeck), Apache-2.0, at commit 513e83879e2f:
HasseWeil/InvariantDifferential.lean (the source's lemma that $`D_x \ne 0`,
{name (full := RatFunc.denom_ne_zero)}`denom_ne_zero`,
{forward (full := WeierstrassCurve.Affine.invariantDifferential)}`invariantDifferential` and
{forward (full := WeierstrassCurve.Affine.invariantDifferential_ne_zero)}`invariantDifferential_ne_zero`)
and HasseWeil/FormalGroupCorrespondence.lean ([kaehler_rank_one][kaehler_rank_one-61], the
one-dimensionality, proved there by the same span-of-$`dx` argument).

[kaehler_rank_one-61]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/FormalGroupCorrespondence.lean#L61
-/

public section

open Polynomial Polynomial.Bivariate

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (E : WeierstrassCurve.Affine F)

/-! ### The denominator $`2y + a_1x + a_3` -/

/-- The denominator $`2y + a_1x + a_3` of the invariant differential, as an element of $`K(E)`. It
is the value at the generic point of the partial derivative $`W_Y` = {name}`polynomialY`, which is
{forward}`invariantDifferentialDenom_eq_evalEval_polynomialY`;
{forward}`invariantDifferentialDenom_ne_zero` shows it is nonzero when {lean}`E` is elliptic. The
converse fails: $`y^2 = x^3` over $`\mathbb{Q}` is singular, yet its $`W_Y = 2y` is nonzero. -/
noncomputable def invariantDifferentialDenom : E.FunctionField :=
  2 * genericY E + algebraMap F E.FunctionField E.a₁ * genericX E +
    algebraMap F E.FunctionField E.a₃

/-- The defining formula for {name}`invariantDifferentialDenom`. -/
theorem invariantDifferentialDenom_def :
    invariantDifferentialDenom E =
      2 * genericY E + algebraMap F E.FunctionField E.a₁ * genericX E +
        algebraMap F E.FunctionField E.a₃ :=
  (rfl)

/-- *The denominator is $`W_Y` at the generic point.* This is the reading that makes it the
denominator of $`\omega = dx / W_Y`. -/
theorem invariantDifferentialDenom_eq_evalEval_polynomialY :
    invariantDifferentialDenom E =
      (E⁄E.FunctionField).toAffine.polynomialY.evalEval (genericX E) (genericY E) := by
  rw [evalEval_polynomialY]
  simp only [invariantDifferentialDenom_def, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]

/-- *The denominator is the image of the class of $`W_Y`* in the coordinate ring, which is what
lets its values at the places of points be read off from $`W_Y` at those points. -/
theorem invariantDifferentialDenom_eq_algebraMap_mk_polynomialY :
    invariantDifferentialDenom E =
      algebraMap E.CoordinateRing E.FunctionField (CoordinateRing.mk E E.polynomialY) := by
  have h := evalEval_genericX_genericY E E.polynomialY
  rw [← WeierstrassCurve.Affine.map_polynomialY] at h
  rw [invariantDifferentialDenom_eq_evalEval_polynomialY, ← h]
  simp only [WeierstrassCurve.baseChange]

/-- *The denominator of the invariant differential is nonzero.* It is the image of $`W_Y` in
$`K(E)`, and $`W_Y` is a nonzero polynomial of degree below $`\deg W`, so it survives both
$`F[X][Y] \to F[E]` and $`F[E] \to K(E)`. -/
@[simp]
theorem invariantDifferentialDenom_ne_zero [E.IsElliptic] :
    invariantDifferentialDenom E ≠ 0 := by
  rw [invariantDifferentialDenom_eq_evalEval_polynomialY]
  exact evalEval_polynomialY_genericX_genericY_ne_zero E

/-- *The square of the denominator is {name}`Ψ₂Sq`$`(x)`*:
$`(2y + a_1x + a_3)^2 = 4x^3 + b_2x^2 + 2b_4x + b_6` at the generic point, by the Weierstrass
equation. -/
theorem invariantDifferentialDenom_sq :
    invariantDifferentialDenom E ^ 2 = aeval (genericX E) E.Ψ₂Sq := by
  have h := (den_duplication_eq (equation_genericX_genericY E)).symm
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆] at h
  simp only [invariantDifferentialDenom_def, WeierstrassCurve.Ψ₂Sq, map_add, map_mul, map_pow,
    aeval_X, aeval_C, map_ofNat]
  linear_combination h

/-- *The denominator rescaled by $`x^{-2}`*: for $`t \in L` with image $`x^{-1}` in $`F(W)`,
$`2 (y / x^2) + a_1 t + a_3 t^2` is $`(2y + a_1x + a_3) / x^2`. -/
theorem two_mul_genericY_mul_add_algebraMap_eq (L : Type*) [CommRing L] [Algebra F L]
    [Algebra L E.FunctionField] [IsScalarTower F L E.FunctionField] {t : L}
    (ht : algebraMap L E.FunctionField t = (genericX E)⁻¹) :
    2 * (genericY E * (genericX E)⁻¹ ^ 2) + algebraMap L E.FunctionField
        (algebraMap F L E.a₁ * t + algebraMap F L E.a₃ * t ^ 2) =
      invariantDifferentialDenom E * (genericX E ^ 2)⁻¹ := by
  have hx : genericX E ≠ 0 := (transcendental_genericX E).ne_zero
  have hC (c : F) : algebraMap L E.FunctionField (algebraMap F L c) =
      algebraMap F E.FunctionField c :=
    (IsScalarTower.algebraMap_apply F L E.FunctionField c).symm
  simp only [map_add, map_mul, map_pow, ht, hC, invariantDifferentialDenom_def]
  field_simp
  ring

/-! ### The invariant differential -/

/-- The invariant differential $`\omega = dx / (2y + a_1x + a_3)`, as an element of
$`\Omega[K(E)/F]`. -/
noncomputable def invariantDifferential :
    KaehlerDifferential F E.FunctionField :=
  (invariantDifferentialDenom E)⁻¹ • KaehlerDifferential.D F E.FunctionField (genericX E)

/-- The defining formula for {name}`invariantDifferential`. The definition body is not exposed, so
this equation lemma is how a consumer in another module computes with it. Not {attr}`@[simp]`: the
point of naming {name}`invariantDifferentialDenom` is that the nonvanishing results can be stated
over it, which unfolding everywhere would defeat. -/
theorem invariantDifferential_def :
    invariantDifferential E =
      (invariantDifferentialDenom E)⁻¹ •
        KaehlerDifferential.D F E.FunctionField (genericX E) :=
  (rfl)

/-- *The invariant differential is nonzero* as an element of $`\Omega[K(E)/F]`. It is the product of
an inverse of the nonzero denominator with $`dx`, both nonzero. -/
@[simp]
theorem invariantDifferential_ne_zero [E.IsElliptic] : invariantDifferential E ≠ 0 := by
  rw [invariantDifferential_def]
  exact smul_ne_zero (inv_ne_zero (invariantDifferentialDenom_ne_zero E))
    (TauCeti.D_ne_zero_of_separating (transcendental_genericX E))

/-- *The invariant differential spans $`\Omega[K(E)/F]`*: it differs from $`dx` by an invertible
scalar. -/
theorem span_invariantDifferential_eq_top [E.IsElliptic] :
    Submodule.span E.FunctionField {invariantDifferential E} = ⊤ := by
  rw [invariantDifferential_def,
    Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (inv_ne_zero (invariantDifferentialDenom_ne_zero E))),
    TauCeti.span_D_eq_top_of_separating (transcendental_genericX E)]

/-- *$`\omega` is a basis of $`\Omega[K(E)/F]`*, the module being one-dimensional and $`\omega`
nonzero. -/
noncomputable def invariantDifferentialBasis [E.IsElliptic] :
    Module.Basis Unit E.FunctionField (KaehlerDifferential F E.FunctionField) :=
  (TauCeti.kaehlerBasisOfSeparating (transcendental_genericX E)).unitsSMul
    (fun _ => Units.mk0 (invariantDifferentialDenom E)⁻¹
      (inv_ne_zero (invariantDifferentialDenom_ne_zero E)))

/-- The unique {name}`Unit`-indexed vector of {name}`invariantDifferentialBasis` is the invariant
differential $`\omega`. -/
@[simp]
theorem invariantDifferentialBasis_apply [E.IsElliptic] (i : Unit) :
    invariantDifferentialBasis E i = invariantDifferential E :=
  by
    rw [invariantDifferentialBasis, Module.Basis.unitsSMul_apply,
      TauCeti.kaehlerBasisOfSeparating_apply, Units.smul_def]
    exact (invariantDifferential_def E).symm

/-- The invariant differential has coordinate one in its own frame. -/
@[simp]
theorem invariantDifferentialBasis_repr [E.IsElliptic] :
    (invariantDifferentialBasis E).repr (invariantDifferential E) = Finsupp.single () 1 := by
  simpa only [invariantDifferentialBasis_apply] using (invariantDifferentialBasis E).repr_self ()

/-- *Every differential of $`K(E)` is $`c \cdot \omega` for a unique $`c \in K(E)`.* This is the
form the differential calculus of isogenies consumes: the pullback coefficient of an isogeny
$`\varphi` is the scalar attached to $`\varphi^*\omega` by this statement. -/
theorem existsUnique_smul_invariantDifferential [E.IsElliptic]
    (η : KaehlerDifferential F E.FunctionField) :
    ∃! c : E.FunctionField, c • invariantDifferential E = η := by
  have hmem : η ∈ Submodule.span E.FunctionField {invariantDifferential E} := by
    rw [span_invariantDifferential_eq_top E]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h := hc'.trans hc.symm
  rw [← sub_eq_zero, ← sub_smul] at h
  rcases smul_eq_zero.mp h with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' (invariantDifferential_ne_zero E)

/-- *An integer multiple of $`\omega` vanishes exactly when the integer does in the base field.* -/
@[simp]
theorem zsmul_invariantDifferential_eq_zero_iff [E.IsElliptic] (n : ℤ) :
    n • invariantDifferential E = 0 ↔ (n : F) = 0 := by
  rw [← Int.cast_smul_eq_zsmul E.FunctionField n (invariantDifferential E),
    smul_eq_zero, or_iff_left (invariantDifferential_ne_zero E)]
  rw [← map_intCast (algebraMap F E.FunctionField) n]
  exact map_eq_zero_iff _ (algebraMap F E.FunctionField).injective

end WeierstrassCurve.Affine
