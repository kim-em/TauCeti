/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.FormalExponential
public import TauCeti.RingTheory.PowerSeries.Subst.Subring
import scripts.DocRoles

set_option doc.verso true

/-!
# The parametrization of $`y^2 + bxy = x^3 + x` over a ring of coefficients

Let $`f \colon S \to R` be a ring map, $`b \in S`, and $`(x, y)` the normalized parametrization of
$`y^2 + f(b)xy = x^3 + x` over $`R` ({name}`TauCeti.IsNormalizedCubicParametrization`). Write
$`\mathfrak{y}_b`, the {name}`WeierstrassCurve.formalTranslate` of
{name}`WeierstrassCurve.orderTwoForm` $`b`, for the formal coordinate over $`S` given by the
translate of $`y` by $`(0, 0)`, and $`\hat{E}^y_b = \mathfrak{y}_b \bullet \hat{E}_b` for the formal
group law over $`S` of the curve $`y^2 + bxy = x^3 + x` in the parameter $`y`. Then everything that
the parametrization describes over $`R` comes from $`S`:

* the formal group law $`\hat{E}^y` of $`y^2 + f(b)xy = x^3 + x` is the base change of
  $`\hat{E}^y_b`, and $`y` is its exponential;
* the exponential $`\eta` of the formal group law {forward_lean}`Ê` in the standard parameter is
  $`\mathfrak{y}_b^{-1}(y)`, and $`x = \mathfrak{x}_b(y)` for
  $`\mathfrak{x}_b = (\lambda_b / \xi) \circ \mathfrak{y}_b^{-1}` (the translate of $`x` composed
  with $`\mathfrak{y}_b^{-1}`), both series with coefficients in $`S`;
* $`(G(y))' = (D_b G)(y)` for every $`G` over $`S`, where $`D_b` is the invariant derivation of
  $`\hat{E}^y_b`.

For a subring $`\mathcal{O}` of $`R` containing the coefficient $`b`, so that $`f` is the inclusion,
the ring $`\mathcal{O}[[\eta]]` of series in $`\eta` with coefficients in $`\mathcal{O}` is
$`\mathcal{O}[[y]]`.

## Main results

* {forward}`WeierstrassCurve.map_formalTranslate_smul_formalGroup_orderTwoForm`: $`\hat{E}^y_b` base
  changes to $`\hat{E}^y_{f(b)}`.
* {forward}`TauCeti.IsNormalizedCubicParametrization.eq_exp_map`:
  $`y = \exp(\hat{E}^y_b \otimes R)`.
* {forward}`TauCeti.IsNormalizedCubicParametrization.exp_formalGroup_eq_subst`:
  $`\eta = \mathfrak{y}_b^{-1}(y)`.
* {forward}`TauCeti.IsNormalizedCubicParametrization.eq_subst_map`: $`x = \mathfrak{x}_b(y)`.
* {forward}`TauCeti.IsNormalizedCubicParametrization.derivative_subst_map`: $`(G(y))' = (D_b G)(y)`.
* {forward}`TauCeti.IsNormalizedCubicParametrization.substSubring_exp_formalGroup`:
  $`\mathcal{O}[[\eta]] = \mathcal{O}[[y]]`.
-/

public section

open PowerSeries

namespace WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S]

/-- *Base change of the formal group law of $`y^2 + bxy = x^3 + x` in the parameter $`y`*: along
{lean}`f : S →+* R`, the law $`\mathfrak{y}_b \bullet \hat{E}_b` over {lean}`S` becomes the law
$`\mathfrak{y}_{f(b)} \bullet \hat{E}_{f(b)}` over {lean}`R`. -/
theorem map_formalTranslate_smul_formalGroup_orderTwoForm (f : S →+* R) (b : S) :
    ((orderTwoForm b).formalTranslate (isUnit_orderTwoForm_a₄ b) •
        (orderTwoForm b).formalGroup).map f =
      (orderTwoForm (f b)).formalTranslate (isUnit_orderTwoForm_a₄ (f b)) •
        (orderTwoForm (f b)).formalGroup := by
  rw [map_formalTranslate_smul_formalGroup]
  congr 2 <;> exact map_orderTwoForm b f

end WeierstrassCurve

namespace TauCeti.IsNormalizedCubicParametrization

open WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S] {f : S →+* R} {b : S} {x y : R⟦X⟧}

/-- The formal coordinate `𝔶_b` over `S`: the translate of `y` by `(0, 0)` on
`y² + bxy = x³ + x`. -/
local notation "𝔶" b:max => WeierstrassCurve.formalTranslate (WeierstrassCurve.orderTwoForm b)
  (WeierstrassCurve.isUnit_orderTwoForm_a₄ b)

/-- *$`d/dz` comes from the invariant derivation over {lean}`S`*: if $`(x, y)` is the normalized
parametrization of $`y^2 + f(b)xy = x^3 + x`, then $`(G(y))' = (D_b G)(y)` for every series $`G`
with coefficients in {lean}`S`, where $`D_b` is the invariant derivation of $`\hat{E}^y_b` over
{lean}`S`.
-/
theorem derivative_subst_map (h : IsNormalizedCubicParametrization (f b) x y) (g : S⟦X⟧) :
    derivative ((g.map f).subst y) =
      ((((𝔶 b) • (orderTwoForm b).formalGroup).invariantDerivation g).map f).subst y := by
  rw [h.derivative_subst, FormalGroup.map_invariantDerivation,
    map_formalTranslate_smul_formalGroup_orderTwoForm]

variable [Algebra ℚ R]

/-- *{lean}`y` is the exponential of the base change of $`\hat{E}^y_b`*: over a
$`\mathbb{Q}`-algebra {lean}`R`, the normalized parametrization {lean}`y` of
$`y^2 + f(b)xy = x^3 + x` is the exponential of the formal group law
$`(\mathfrak{y}_b \bullet \hat{E}_b) \otimes R`. -/
theorem eq_exp_map (h : IsNormalizedCubicParametrization (f b) x y) :
    y = (((𝔶 b) • (orderTwoForm b).formalGroup).map f).exp := by
  rw [map_formalTranslate_smul_formalGroup_orderTwoForm]
  exact h.eq_exp

/-- *$`\eta = \mathfrak{y}_b^{-1}(y)`*: over a $`\mathbb{Q}`-algebra {lean}`R`, the exponential
$`\eta` of the formal group law of $`y^2 + f(b)xy = x^3 + x` in the standard parameter is the series
$`\mathfrak{y}_b^{-1}` over {lean}`S`, mapped to {lean}`R`, evaluated at the normalized
parametrization {lean}`y`. -/
theorem exp_formalGroup_eq_subst (h : IsNormalizedCubicParametrization (f b) x y) :
    (orderTwoForm (f b)).formalGroup.exp = (((𝔶 b)⁻¹).toPowerSeries.map f).subst y := by
  have hξ := HasSubst.of_constantCoeff_zero' (orderTwoForm (f b)).formalGroup.constantCoeff_exp
  have hy : y = (FormalCoordinate.map f (𝔶 b)).toPowerSeries.subst
      (orderTwoForm (f b)).formalGroup.exp := by
    rw [FormalCoordinate.toPowerSeries_map, toPowerSeries_formalTranslate,
      ← map_formalTranslateY, map_orderTwoForm b f]
    exact (Prod.mk.inj h.eq_subst_exp_formalGroup).2
  rw [hy, ← FormalCoordinate.toPowerSeries_map, map_inv, FormalCoordinate.subst_inv_subst _ hξ]

/-- *$`x = \mathfrak{x}_b(y)`*: over a $`\mathbb{Q}`-algebra {lean}`R`, the normalized
parametrization {lean}`x` of $`y^2 + f(b)xy = x^3 + x` is the series
$`\mathfrak{x}_b = (\lambda_b / \xi) \circ \mathfrak{y}_b^{-1}` over {lean}`S` (the translate of
{lean}`x` by $`(0, 0)` composed with $`\mathfrak{y}_b^{-1}`), mapped to {lean}`R`, evaluated at
{lean}`y`. -/
theorem eq_subst_map (h : IsNormalizedCubicParametrization (f b) x y) :
    x = (PowerSeries.map f
      ((orderTwoForm b).formalTranslateX.subst ((𝔶 b)⁻¹).toPowerSeries)).subst y := by
  have hy := HasSubst.of_constantCoeff_zero' h.constantCoeff_y
  have hinv := ((𝔶 b)⁻¹).hasSubst
  rw [(Prod.mk.inj h.eq_subst_exp_formalGroup).1, h.exp_formalGroup_eq_subst,
    ← subst_comp_subst_apply (hinv.map f) hy, ← map_orderTwoForm b f, map_formalTranslateX]
  exact congrArg (subst y) (map_subst hinv _).symm

/-- *$`\mathcal{O}[[\eta]] = \mathcal{O}[[y]]`*: over a $`\mathbb{Q}`-algebra {lean}`R`, if the
coefficient {lean}`b` lies in a subring {lean}`𝒪`, the series in $`\eta` =
{lean}`(orderTwoForm (b : R)).formalGroup.exp` with coefficients in {lean}`𝒪` are the series in
{lean}`y` with coefficients in {lean}`𝒪`. -/
theorem substSubring_exp_formalGroup {𝒪 : Subring R} {b : 𝒪}
    (h : IsNormalizedCubicParametrization (b : R) x y) :
    substSubring 𝒪 (orderTwoForm (b : R)).formalGroup.exp
        (orderTwoForm (b : R)).formalGroup.constantCoeff_exp =
      substSubring 𝒪 y h.constantCoeff_y := by
  have e : (orderTwoForm (b : R)).formalGroup.exp =
      (((𝔶 b)⁻¹).toPowerSeries.map 𝒪.subtype).subst y :=
    h.exp_formalGroup_eq_subst (f := 𝒪.subtype)
  simp only [e]
  exact substSubring_map_subtype_subst_eq ((𝔶 b)⁻¹).isUnit_coeff_one _

end TauCeti.IsNormalizedCubicParametrization
