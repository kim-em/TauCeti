/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Translation
public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm
public import TauCeti.RingTheory.PowerSeries.Cubic.Parametrization
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.PowerSeries.Cubic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized parametrization of $`y^2 + axy = x^3 + x` is the formal exponential

Let $`W` be the curve $`y^2 + axy = x^3 + x` ({name}`WeierstrassCurve.orderTwoForm` applied to $`a`)
over a commutative ring $`R`, {forward_lean}`Ê` its formal group law in the parameter
$`\xi = -x / y` at the point at infinity ({name}`WeierstrassCurve.formalGroup`), $`\lambda(\xi)` the
expansion of $`-1 / y` ({name}`WeierstrassCurve.formalW`), and
$`\mathfrak{y}(\xi) = (1 - a\xi) \lambda(\xi) / \xi^2` the expansion of the coordinate $`y` of the
translate by the point $`(0, 0)` ({name}`WeierstrassCurve.formalTranslateY`), with
$`x(Q + T) = \lambda(\xi) / \xi` ({name}`WeierstrassCurve.formalTranslateX`). Write
$`\hat{E}^y = \mathfrak{y} \bullet \hat{E}` for the formal group law of $`W` in the parameter $`y`
at $`(0, 0)`.

The pair of series $`(x, y)` of {name}`TauCeti.IsNormalizedCubicParametrization` for $`a`, $`x` and
$`y` (no constant terms, $`y^2 + axy = x^3 + x` and $`y' = 1 + 3x^2 - ay`) is the expansion at
$`(0, 0)` of the coordinates in a parameter $`z` in which the invariant differential is $`dz`. Over
a $`\mathbb{Q}`-algebra it is unique, and this file identifies it with the formal group: if
$`\hat{\xi} = \exp_{\hat{E}}` is the formal exponential of {forward_lean}`Ê`, then
$`x = \lambda(\hat{\xi}) / \hat{\xi}`, $`y = \mathfrak{y}(\hat{\xi})` and
$`\hat{\xi} \cdot (y + ax) = x`, and $`y` is the formal exponential of $`\hat{E}^y`, so
$`y(z_0 + z_1) = \hat{E}^y(y(z_0), y(z_1))`. Over any commutative ring, substitution of $`y` carries
the invariant derivation $`D = (1 + 3\mathfrak{x}(Z)^2 - aZ) \, d/dZ` of $`\hat{E}^y` to $`d/dz`,
where $`\mathfrak{x}` is the series with $`x = \mathfrak{x}(y)` on the curve.

The proof does not divide power series. Along the translation by $`(0, 0)` the invariant
differential $`dy / (1 + 3x^2 - ay)` pulls back to the invariant differential of {forward_lean}`Ê`,
written in $`\xi`; as $`\exp_{\hat{E}}' = D_{\hat{E}}(\xi) \circ \exp_{\hat{E}}` for the invariant
derivation $`D_{\hat{E}}` of {forward_lean}`Ê`, the pair $`(x(Q + T), y(Q + T))` evaluated at
$`\exp_{\hat{E}}` is a normalized parametrization, and uniqueness identifies it with $`(x, y)`.

## Main results

* {forward}`WeierstrassCurve.derivative_formalTranslateY_orderTwoForm_mul_formalInvariantDifferentialDenom`:
  $`\mathfrak{y}'(\xi) \cdot (1 - a\xi - 2\xi\lambda(\xi)) = 1 + 3 x(Q + T)^2 - a\mathfrak{y}(\xi)`,
  over any commutative ring.
* {forward}`WeierstrassCurve.isNormalizedCubicParametrization_subst_exp_formalGroup`: over a
  $`\mathbb{Q}`-algebra, $`(x(Q + T), \mathfrak{y})` evaluated at $`\exp_{\hat{E}}` is the
  normalized parametrization.
* {forward}`TauCeti.IsNormalizedCubicParametrization.eq_subst_exp_formalGroup`: hence every
  normalized parametrization is
  $`(x, y) = (\lambda(\hat{\xi}) / \hat{\xi}, \mathfrak{y}(\hat{\xi}))` with
  $`\hat{\xi} = \exp_{\hat{E}}`, and
  {forward}`TauCeti.IsNormalizedCubicParametrization.exp_formalGroup_mul_add`:
  $`\hat{\xi} \cdot (y + ax) = x`.
* {forward}`TauCeti.IsNormalizedCubicParametrization.eq_exp`: $`y` is the formal exponential of
  $`\hat{E}^y`; {forward}`TauCeti.IsNormalizedCubicParametrization.subst_X_add_X`:
  $`y(z_0 + z_1) = \hat{E}^y(y(z_0), y(z_1))`;
  {forward}`TauCeti.IsNormalizedCubicParametrization.derivative_subst`: $`(G(y))' = (D G)(y)`, over
  any commutative ring.
* {forward}`WeierstrassCurve.invariantDerivation_formalTranslate_smul_formalGroup`: the invariant
  derivation of $`\hat{E}^y` is $`(1 + 3\mathfrak{x}(Z)^2 - aZ) \, d/dZ`, over any commutative ring.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.1, IV.4 and IV.5.
-/

public section

namespace WeierstrassCurve

open PowerSeries

variable {R : Type*} [CommRing R]

/-- *The invariant differential at $`(0, 0)` pulls back to that of the formal group*: on
$`y^2 + axy = x^3 + x`, the translates $`x(Q + T) = \lambda(\xi) / \xi` and
$`y(Q + T) = (1 - a\xi) \lambda(\xi) / \xi^2` of the coordinates by the point $`T = (0, 0)` satisfy
$`y(Q + T)' \cdot (1 - a\xi - 2\xi\lambda(\xi)) = 1 + 3 x(Q + T)^2 - a y(Q + T)`, where
$`d\xi / (1 - a\xi - 2\xi\lambda(\xi))` is the invariant differential in the parameter $`\xi` at the
point at infinity. This holds over every commutative ring. -/
theorem derivative_formalTranslateY_orderTwoForm_mul_formalInvariantDifferentialDenom (a : R) :
    derivative (orderTwoForm a).formalTranslateY *
        (orderTwoForm a).formalInvariantDifferentialDenom =
      1 + 3 * (orderTwoForm a).formalTranslateX ^ 2 - C a * (orderTwoForm a).formalTranslateY := by
  have hY := (orderTwoForm a).X_sq_mul_formalTranslateY
  have hX := (orderTwoForm a).X_mul_formalTranslateX
  have hdY := congrArg derivative hY
  have hw' := (orderTwoForm a).derivative_formalW_mul_formalInvariantDifferentialDenom
  have hwe := (orderTwoForm a).formalW_wEquation
  have hD := (orderTwoForm a).formalInvariantDifferentialDenom_def
  rw [wEquationRHS_powerSeries] at hwe
  simp only [orderTwoForm_a₁, orderTwoForm_a₂, orderTwoForm_a₃, orderTwoForm_a₄,
    orderTwoForm_a₆, map_one, map_zero, one_mul, zero_mul, mul_zero, mul_one, zero_smul,
    one_smul, smul_eq_C_mul, sub_zero, add_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, derivative_C, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    map_ofNat, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, zero_sub] at hY hX hdY hw' hwe hD
  rw [hD] at hw' ⊢
  -- after multiplication by `ξ⁴` both sides are polynomials in `ξ`, `λ`, `λ'`, `x(Q + T)` and
  -- `y(Q + T)`; they agree modulo the `w`-equation `λ = ξ³ + aξλ + ξλ²`, its derivative, and
  -- `ξ x(Q + T) = λ`, `ξ² y(Q + T) = (1 - aξ) λ`
  refine X_pow_mul_cancel (k := 4) ?_
  linear_combination X ^ 2 * (1 - C a * X - 2 * (X * (orderTwoForm a).formalW)) * hdY +
    (1 - C a * X) * X ^ 2 * hw' +
    (C a * X ^ 2 - 2 * X * (1 - C a * X - 2 * (X * (orderTwoForm a).formalW))) * hY -
    3 * X ^ 2 * (X * (orderTwoForm a).formalTranslateX + (orderTwoForm a).formalW) * hX +
    X * (3 * C a * X - 2) * hwe

/-- *The translate by $`(0, 0)` at the formal exponential is the normalized parametrization*: over a
$`\mathbb{Q}`-algebra, with $`\hat{\xi} = \exp_{\hat{E}}` the formal exponential of the formal group
law {forward_lean}`Ê` of $`y^2 + axy = x^3 + x`, the series $`x(Q + T)` and $`y(Q + T)` evaluated at
$`\hat{\xi}` have no constant term, lie on the curve and satisfy $`y' = 1 + 3x^2 - ay`. -/
theorem isNormalizedCubicParametrization_subst_exp_formalGroup [Algebra ℚ R] (a : R) :
    TauCeti.IsNormalizedCubicParametrization a
      ((orderTwoForm a).formalTranslateX.subst (orderTwoForm a).formalGroup.exp)
      ((orderTwoForm a).formalTranslateY.subst (orderTwoForm a).formalGroup.exp) := by
  have he₀ := (orderTwoForm a).formalGroup.constantCoeff_exp
  have he := HasSubst.of_constantCoeff_zero' he₀
  have heq := (orderTwoForm a).equation_formalTranslate (orderTwoForm_a₃ a) (orderTwoForm_a₆ a)
  rw [baseChange, map_orderTwoForm, orderTwoForm_equation_iff, PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at heq
  refine ⟨constantCoeff_subst_eq_zero he₀ _ (constantCoeff_formalTranslateX _),
    constantCoeff_subst_eq_zero he₀ _ (constantCoeff_formalTranslateY _), ?_, ?_⟩
  · simpa only [subst_add he, subst_mul he, subst_pow he, subst_C, ← C_apply] using
      congrArg (subst (orderTwoForm a).formalGroup.exp) heq
  -- the chain rule with `ξ̂' = (D_Ê ξ) ∘ ξ̂`, where `D_Ê ξ = 1 - aξ - 2ξλ(ξ)` is the denominator of
  -- the invariant differential of `Ê`
  · rw [derivative_subst he, FormalGroup.derivative_exp, subst_pderiv_formalGroup,
      ← subst_mul he, derivative_formalTranslateY_orderTwoForm_mul_formalInvariantDifferentialDenom]
    simp [← coe_substAlgHom he, map_ofNat, C_eq_algebraMap]

end WeierstrassCurve

namespace TauCeti.IsNormalizedCubicParametrization

open PowerSeries WeierstrassCurve

variable {R : Type*} [CommRing R] [Algebra ℚ R] {a : R} {x y : R⟦X⟧}

/-- *The normalized parametrization of $`y^2 + axy = x^3 + x` in terms of the formal group*: over a
$`\mathbb{Q}`-algebra, if $`(x, y)` is the normalized parametrization and
$`\hat{\xi} = \exp_{\hat{E}}` is the formal exponential of the formal group law {forward_lean}`Ê` of
the curve, then $`x = \lambda(\hat{\xi}) / \hat{\xi}` and $`y = \mathfrak{y}(\hat{\xi})`, the
translates of the coordinates by $`(0, 0)` evaluated at $`\hat{\xi}`. -/
theorem eq_subst_exp_formalGroup (h : IsNormalizedCubicParametrization a x y) :
    (x, y) = ((orderTwoForm a).formalTranslateX.subst (orderTwoForm a).formalGroup.exp,
      (orderTwoForm a).formalTranslateY.subst (orderTwoForm a).formalGroup.exp) :=
  have : HasUniqueDiv R := .of_module_rat R
  h.eq (isNormalizedCubicParametrization_subst_exp_formalGroup a)

/-- *The exponential of {forward_lean}`Ê` is $`x / (y + ax)`*: over a $`\mathbb{Q}`-algebra, if
$`(x, y)` is the normalized parametrization of $`y^2 + axy = x^3 + x`, the formal exponential
$`\hat{\xi}` of its formal group law {forward_lean}`Ê` satisfies $`\hat{\xi} \cdot (y + ax) = x`. As
$`y + ax = z + O(z^2)`, this determines $`\hat{\xi}`. -/
theorem exp_formalGroup_mul_add (h : IsNormalizedCubicParametrization a x y) :
    (orderTwoForm a).formalGroup.exp * (y + C a * x) = x := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.eq_subst_exp_formalGroup
  have he := HasSubst.of_constantCoeff_zero' (orderTwoForm a).formalGroup.constantCoeff_exp
  -- `ξ · (y(Q + T) + a x(Q + T)) = x(Q + T)`, evaluated at `ξ̂`
  have hX : X * ((orderTwoForm a).formalTranslateY + C a * (orderTwoForm a).formalTranslateX) =
      (orderTwoForm a).formalTranslateX := by
    rw [formalTranslateX_def, formalTranslateY_def, orderTwoForm_a₁]
    ring
  simpa only [subst_mul he, subst_add he, subst_C, ← C_apply, subst_X he] using
    congrArg (subst (orderTwoForm a).formalGroup.exp) hX

/-- *The normalized parametrization is the formal exponential*: over a $`\mathbb{Q}`-algebra, if
$`(x, y)` is the normalized parametrization of $`y^2 + axy = x^3 + x`, then {lean}`y` is the formal
exponential of the formal group law $`\hat{E}^y = \mathfrak{y} \bullet \hat{E}` of the curve in the
parameter {lean}`y` at $`(0, 0)`. -/
theorem eq_exp (h : IsNormalizedCubicParametrization a x y) :
    y = ((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
      (orderTwoForm a).formalGroup).exp := by
  rw [(Prod.mk.inj h.eq_subst_exp_formalGroup).2, FormalGroup.exp_smul]
  simp [rescale_one]

/-- *The addition law in the parameter {lean}`y`*: over a $`\mathbb{Q}`-algebra, if $`(x, y)` is the
normalized parametrization of $`y^2 + axy = x^3 + x`, then
$`y(z_0 + z_1) = \hat{E}^y(y(z_0), y(z_1))` for the formal group law $`\hat{E}^y` of the curve in
the parameter {lean}`y` at $`(0, 0)`. -/
theorem subst_X_add_X (h : IsNormalizedCubicParametrization a x y) :
    y.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.subst (fun i ↦ y.toMvPowerSeries i)
        ((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
          (orderTwoForm a).formalGroup).toPowerSeries := by
  rw [h.eq_exp]
  simpa only [FormalGroup.expHom_toPowerSeries, FormalGroup.𝔾ₐ_toPowerSeries] using
    (FormalGroup.expHom _).hom

end TauCeti.IsNormalizedCubicParametrization

namespace WeierstrassCurve

open PowerSeries

variable {R : Type*} [CommRing R]

/-- *The invariant derivation of the formal group law in the parameter $`y`*: let $`\mathfrak{x}` be
a series without constant term with $`Z^2 + a\mathfrak{x}Z = \mathfrak{x}^3 + \mathfrak{x}`, the
expansion of $`x` in the parameter $`y` at $`(0, 0)` of $`y^2 + axy = x^3 + x` (it exists and is
unique, {name}`TauCeti.existsUnique_cubic_series`). Then the invariant derivation of the formal
group law $`\hat{E}^y = \mathfrak{y} \bullet \hat{E}` of the curve in the parameter $`y` is
$`(1 + 3\mathfrak{x}(Z)^2 - aZ) \, d/dZ`: its invariant differential is
$`dZ / (1 + 3\mathfrak{x}(Z)^2 - aZ)`, the expansion of $`dx / (2y + ax)`. This holds over every
commutative ring. -/
theorem invariantDerivation_formalTranslate_smul_formalGroup {a : R} {f : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : X ^ 2 + C a * f * X = f ^ 3 + f) (g : R⟦X⟧) :
    ((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
        (orderTwoForm a).formalGroup).invariantDerivation g =
      (1 + 3 * f ^ 2 - C a * X) * derivative g := by
  set φ := (orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a)
  set G := φ • (orderTwoForm a).formalGroup
  -- the invariant differential of `Ê^y` pulls back along `𝔶` to that of `Ê`: `P_G(𝔶) 𝔶' = P_Ê`
  have hω := (FormalGroup.smulIso φ (orderTwoForm a).formalGroup).toHom
    |>.subst_invariantDifferential_mul_derivative
  rw [FormalGroup.smulIso_toHom_toPowerSeries, toPowerSeries_formalTranslate,
    coeff_one_formalTranslateY, orderTwoForm_a₄, one_smul] at hω
  -- `(1 + 3𝔵² - aZ)(𝔶) = 1 + 3 x(Q + T)² - a𝔶 = 𝔶' · D_Ê`
  have hQ : subst (orderTwoForm a).formalTranslateY (1 + 3 * f ^ 2 - C a * X) =
      derivative (orderTwoForm a).formalTranslateY *
        (orderTwoForm a).formalInvariantDifferentialDenom := by
    rw [derivative_formalTranslateY_orderTwoForm_mul_formalInvariantDifferentialDenom,
      ← subst_formalTranslateY_of_cubic_series _ (orderTwoForm_a₂ a) (orderTwoForm_a₃ a)
        (orderTwoForm_a₄ a) (orderTwoForm_a₆ a) hf₀ (by simpa using hf)]
    simp [← coe_substAlgHom (.of_constantCoeff_zero' (constantCoeff_formalTranslateY _)),
      substAlgHom_X, map_ofNat, C_eq_algebraMap]
  -- so `P_G · (1 + 3𝔵² - aZ) = 1`, as substitution of `𝔶` is injective
  have hP : G.invariantDifferential * (1 + 3 * f ^ 2 - C a * X) = 1 := by
    apply φ.substAlgEquiv.injective
    rw [map_mul, map_one, TauCeti.FormalCoordinate.substAlgEquiv_apply,
      TauCeti.FormalCoordinate.substAlgEquiv_apply, toPowerSeries_formalTranslate, hQ,
      ← mul_assoc, hω, invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom]
  rw [FormalGroup.invariantDerivation_apply, left_inv_eq_right_inv
    ((mul_comm _ _).trans G.invariantDifferential_mul_subst_pderiv) hP]

end WeierstrassCurve

namespace TauCeti.IsNormalizedCubicParametrization

open PowerSeries WeierstrassCurve

variable {R : Type*} [CommRing R] {a : R} {x y : R⟦X⟧}

/-- *Substitution of {lean}`y` carries the invariant derivation to $`d/dz`*: if $`(x, y)` is a
normalized parametrization of $`y^2 + axy = x^3 + x`, then $`(G(y))' = (D G)(y)` for every series
$`G`, where $`D` is the invariant derivation of the formal group law $`\hat{E}^y` of the curve in
the parameter {lean}`y` at $`(0, 0)`
({name}`WeierstrassCurve.invariantDerivation_formalTranslate_smul_formalGroup` computes it). This
holds over every commutative ring. -/
theorem derivative_subst (h : IsNormalizedCubicParametrization a x y) (g : R⟦X⟧) :
    derivative (g.subst y) =
      (((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
          (orderTwoForm a).formalGroup).invariantDerivation g).subst y := by
  obtain ⟨f, ⟨hf₀, hf⟩, -⟩ := existsUnique_cubic_series a
  have hy := HasSubst.of_constantCoeff_zero' h.constantCoeff_y
  -- `x = f(y)`: both have no constant term and solve the cubic with `y`
  have hx : x = f.subst y :=
    eq_of_cubic_series h.constantCoeff_x
      (by simp [constantCoeff_subst_of_constantCoeff_zero' h.constantCoeff_y, hf₀])
      h.constantCoeff_y h.equation (cubic_equation_subst hy hf)
  have hQ : (1 + 3 * f ^ 2 - C a * X).subst y = 1 + 3 * (f.subst y) ^ 2 - C a * y := by
    simp [← coe_substAlgHom hy, substAlgHom_X, map_ofNat, C_eq_algebraMap]
  -- the chain rule, with `y' = 1 + 3x² - ay`
  rw [invariantDerivation_formalTranslate_smul_formalGroup hf₀ hf, subst_mul hy, hQ,
    PowerSeries.derivative_subst hy, h.derivative_y, hx, mul_comm]

end TauCeti.IsNormalizedCubicParametrization
