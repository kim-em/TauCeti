/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
public import TauCeti.AlgebraicGeometry.EllipticCurve.NodePolynomial

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.AddPolynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import scripts.DocRoles

set_option doc.verso true

/-!
# Points reducing to the singular point

Let $`v` be a valuation on a field $`F`, with valuation ring $`O`, maximal ideal $`\mathfrak{m}` and
residue field $`k`, and let $`W` be a Weierstrass curve over $`F` with an integral model $`W_O` over
$`O`. When the reduced curve $`W_k` is singular, the points of $`W(F)` with nonsingular reduction
form the subgroup $`E_0(F)` ({name}`WeierstrassCurve.Affine.nonsingularReduction`). When $`F` is
complete for a discrete valuation with perfect residue field and the equation is minimal, the index
$`[E(F) : E_0(F)]` is the local index $`c_v` that Tate's algorithm computes. This file gives
conditions on the equation under which no point of $`W(F)` reduces to the singular point, so that
$`E_0(F) = W(F)` and the index is one.

The input is a computation at an integral solution $`(x_0, y_0)` of $`W_O`. Translating it to the
origin by $`x \mapsto x + x_0`, $`y \mapsto y + y_0` gives an equation with $`a_6 = 0`, whose $`a_3`
and $`-a_4` are the values at $`(x_0, y_0)` of the two partial derivatives of the Weierstrass
polynomial, and whose discriminant is that of $`W`. For such an equation

$`\Delta = b_2^2 (a_4^2 + a_1 a_3 a_4 - a_2 a_3^2) - 8 (2 a_4 + a_1 a_3)^3 - 27 a_3^4 + 9 b_2 (2 a_4 + a_1 a_3) a_3^2`,

so $`\Delta` lies in the square of any ideal containing both partial values
({name}`WeierstrassCurve.Affine.Δ_mem_sq_of_equation`). If $`(x_0, y_0)` reduces to the singular
point of $`W_k`, both partial values lie in $`\mathfrak{m}`, hence $`\Delta \in \mathfrak{m}^2`. If
moreover the singular point is a nonsplit node, the tangent form $`a_4^2 + a_1 a_3 a_4 - a_2 a_3^2`
is anisotropic modulo $`\mathfrak{m}`, so its value is a unit times the square of $`a_3` or of
$`a_4`; the remaining terms are of higher order, so $`\Delta` is a unit times a square. This gives
three criteria for $`E_0(F) = W(F)`:

* $`\Delta \notin \mathfrak{m}^2`; for a discrete valuation with normalized additive valuation
  $`\operatorname{ord}` this is $`\operatorname{ord}(\Delta) \le 1`, the reduction symbols $`I_0`
  and $`I_1`;
* the reduction is a nonsplit node and $`\Delta` is not a unit times a square; for a discrete
  valuation this is nonsplit multiplicative reduction of type $`I_n` with
  $`n = \operatorname{ord}(\Delta)` odd;
* the reduction is singular at the origin and $`a_6 \notin \mathfrak{m}^2`; on such an equation with
  $`b_2 \in \mathfrak{m}` this is Tate's test for the reduction symbol $`\mathrm{II}`.

In each case Tate's algorithm reports the local index $`1` (Silverman, _Advanced Topics_, IV.9,
Table 4.1), and the theorems here show that $`E_0(F) = W(F)` there, for an arbitrary valuation and
without completeness.

When the reduction is singular at the origin, that is $`a_3, a_4, a_6 \in \mathfrak{m}`, the points
outside $`E_0(F)` are the affine points $`(x, y)` with $`x, y \in \mathfrak{m}`, since the singular
point of $`W_k` is unique.

## Main results

* {forward}`WeierstrassCurve.Δ_mem_maximalIdeal_sq_of_isSingular`: over a local ring, a solution
  reducing to a singular point forces $`\Delta \in \mathfrak{m}^2`.
* {forward}`WeierstrassCurve.exists_associated_sq_Δ_of_isSingular`: over a valuation ring, a
  solution reducing to a nonsplit node forces $`\Delta` to be a unit times a square.
* {forward}`WeierstrassCurve.mem_maximalIdeal_of_isSingular`: over a local ring, if the reduction is
  singular at the origin, a point reducing to a singular point has coordinates in $`\mathfrak{m}`.
* {forward}`WeierstrassCurve.a₆_mem_maximalIdeal_sq_of_isSingular`: over a local ring, if the
  reduction is singular at the origin, a solution reducing to it forces $`a_6 \in \mathfrak{m}^2`.
* {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_forall_not_isSingular`: if no
  integral solution reduces to a singular point, then $`E_0(F) = W(F)`.
* {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_forall_mem_maximalIdeal_not_equation`:
  if the reduction is singular at the origin and no integral solution has both coordinates in
  $`\mathfrak{m}`, then $`E_0(F) = W(F)`.
* {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_Δ_notMem`,
  {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_not_splits` and
  {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_a₆_notMem`: the three criteria
  above.
* {forward}`WeierstrassCurve.Affine.some_notMem_nonsingularReduction_iff`: when the reduction is
  singular at the origin, an affine point has singular reduction exactly when both of its
  coordinates lie in the maximal ideal, and
  {forward}`WeierstrassCurve.Affine.exists_eq_some_of_notMem_nonsingularReduction` writes such a
  point with integral coordinates.
* {forward}`WeierstrassCurve.Affine.some_coe_notMem_nonsingularReduction_iff`: the same criterion
  for points with coordinates in the valuation ring.
* {forward}`WeierstrassCurve.Affine.exists_chord_of_add_notMem_nonsingularReduction`: the identities
  satisfied by the chord through two points whose sum has singular reduction.
* {forward}`WeierstrassCurve.Affine.two_nsmul_notMem_of_slope_mem`: twice a point with singular
  reduction whose tangent slope lies in the maximal ideal has singular reduction.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VII.2 and VII.6.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, IV.9.
* J. Tate, _Algorithm for determining the type of a singular fibre in an elliptic pencil_, in
  _Modular Functions of One Variable IV_, LNM 476 (1975), 33–52.
-/

public section

open IsLocalRing Polynomial
open TauCeti.IsLocalRing (isUnit_iff_not_dvd)

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- *A solution reducing to a singular point forces $`\Delta \in \mathfrak{m}^2`.* Over a local
ring, if an integral solution $`(x, y)` of the Weierstrass equation reduces to a singular point of
the reduced curve, then the discriminant lies in the square of the maximal ideal. -/
theorem Δ_mem_maximalIdeal_sq_of_isSingular (W : WeierstrassCurve R) {x y : R}
    (h : W.toAffine.Equation x y)
    (hs : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.Δ ∈ maximalIdeal R ^ 2 :=
  W.toAffine.Δ_mem_sq_of_equation h hs.evalEval_polynomialX_mem_maximalIdeal
    hs.evalEval_polynomialY_mem_maximalIdeal

/-- *A point reducing to the singular point at the origin has coordinates in the maximal ideal.*
Over a local ring, suppose that {name}`a₃`, {name}`a₄` and {name}`a₆` lie in the maximal ideal, so
that the reduced curve is singular at the origin. If $`(x, y)` reduces to a singular point of the
reduced curve, that point is the origin, since the reduced curve has only one singular point, so
{lean}`x` and {lean}`y` lie in the maximal ideal. -/
theorem mem_maximalIdeal_of_isSingular (W : WeierstrassCurve R)
    (h₃ : W.a₃ ∈ maximalIdeal R) (h₄ : W.a₄ ∈ maximalIdeal R) (h₆ : W.a₆ ∈ maximalIdeal R)
    {x y : R} (hs : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    x ∈ maximalIdeal R ∧ y ∈ maximalIdeal R := by
  have h0 : (W.map (residue R)).toAffine.IsSingular 0 0 := by
    simp [(residue_eq_zero_iff _).mpr h₃, (residue_eq_zero_iff _).mpr h₄,
      (residue_eq_zero_iff _).mpr h₆]
  obtain ⟨hx, hy⟩ := Affine.eq_of_isSingular_of_isSingular hs h0
  exact ⟨(residue_eq_zero_iff x).mp hx, (residue_eq_zero_iff y).mp hy⟩

/-- *A solution reducing to the singular point at the origin forces $`a_6 \in \mathfrak{m}^2`.* Over
a local ring, suppose that {name}`a₃`, {name}`a₄` and {name}`a₆` lie in the maximal ideal, so that
the reduced curve is singular at the origin. If an integral solution $`(x, y)` reduces to a singular
point, that point is the origin, so {lean}`x` and {lean}`y` lie in the maximal ideal, and then
{name}`a₆` lies in its square. -/
theorem a₆_mem_maximalIdeal_sq_of_isSingular (W : WeierstrassCurve R)
    (h₃ : W.a₃ ∈ maximalIdeal R) (h₄ : W.a₄ ∈ maximalIdeal R) (h₆ : W.a₆ ∈ maximalIdeal R)
    {x y : R} (h : W.toAffine.Equation x y)
    (hs : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.a₆ ∈ maximalIdeal R ^ 2 := by
  obtain ⟨hx, hy⟩ := W.mem_maximalIdeal_of_isSingular h₃ h₄ h₆ hs
  rw [Affine.equation_iff'] at h
  have ha₆ : W.a₆ = y * y + W.a₁ * (x * y) + W.a₃ * y -
      ((x * x) * x + (W.a₂ * x) * x + W.a₄ * x) := by
    linear_combination -h
  rw [ha₆, pow_two]
  refine sub_mem (add_mem (add_mem ?_ ?_) ?_) (add_mem (add_mem ?_ ?_) ?_)
  · exact Ideal.mul_mem_mul hy hy
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx hy)
  · exact Ideal.mul_mem_mul h₃ hy
  · exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) hx
  · exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ hx) hx
  · exact Ideal.mul_mem_mul h₄ hx

/-! ### Solutions reducing to a nonsplit node -/

section ValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]

/-- On an equation through the origin whose reduction is a node at the origin with no rational
tangent direction, the discriminant is a unit times the square of {name}`a₃` or of {name}`a₄`. -/
private theorem exists_associated_sq_Δ_of_a₆_eq_zero (W : WeierstrassCurve R) (h₆ : W.a₆ = 0)
    (h₃ : W.a₃ ∈ maximalIdeal R) (h₄ : W.a₄ ∈ maximalIdeal R) (hb₂ : IsUnit W.b₂)
    (hroot : ∀ t : ResidueField R, t ^ 2 + residue R W.a₁ * t - residue R W.a₂ ≠ 0) :
    ∃ m : R, Associated (m ^ 2) W.Δ := by
  have hb : residue R W.b₂ ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr hb₂
  -- in a valuation ring one of `a₃` and `a₄` divides the other
  obtain ⟨c, hc | hc⟩ := PreValuationRing.cond W.a₄ W.a₃
  · refine ⟨W.a₄, ?_⟩
    have hΔ : W.Δ = W.a₄ ^ 2 * (W.b₂ ^ 2 * (1 + W.a₁ * c - W.a₂ * c ^ 2) + W.a₄ *
        (-8 * (2 + W.a₁ * c) ^ 3 - 27 * c ^ 4 * W.a₄ + 9 * W.b₂ * (2 + W.a₁ * c) * c ^ 2)) := by
      simp only [Δ, b₄, b₆, b₈, h₆, ← hc]
      ring
    -- the value of the tangent form at `(1, c)` is a unit, since the form is anisotropic
    have hq : 1 + residue R W.a₁ * residue R c - residue R W.a₂ * residue R c ^ 2 ≠ 0 := by
      intro h0
      by_cases hc0 : residue R c = 0
      · simp [hc0] at h0
      · refine hroot (residue R c)⁻¹ ?_
        rw [show (residue R c)⁻¹ ^ 2 + residue R W.a₁ * (residue R c)⁻¹ - residue R W.a₂ =
          (residue R c)⁻¹ ^ 2 * (1 + residue R W.a₁ * residue R c -
            residue R W.a₂ * residue R c ^ 2) by field_simp, h0, mul_zero]
    have hu : IsUnit (W.b₂ ^ 2 * (1 + W.a₁ * c - W.a₂ * c ^ 2) + W.a₄ *
        (-8 * (2 + W.a₁ * c) ^ 3 - 27 * c ^ 4 * W.a₄ + 9 * W.b₂ * (2 + W.a₁ * c) * c ^ 2)) := by
      rw [← residue_ne_zero_iff_isUnit]
      simpa [(residue_eq_zero_iff _).mpr h₄] using mul_ne_zero (pow_ne_zero 2 hb) hq
    exact ⟨hu.unit, by rw [IsUnit.unit_spec, hΔ]⟩
  · refine ⟨W.a₃, ?_⟩
    have hΔ : W.Δ = W.a₃ ^ 2 * (W.b₂ ^ 2 * (c ^ 2 + W.a₁ * c - W.a₂) +
        W.a₃ * (-8 * (2 * c + W.a₁) ^ 3 - 27 * W.a₃ + 9 * W.b₂ * (2 * c + W.a₁))) := by
      simp only [Δ, b₄, b₆, b₈, h₆, ← hc]
      ring
    have hu : IsUnit (W.b₂ ^ 2 * (c ^ 2 + W.a₁ * c - W.a₂) +
        W.a₃ * (-8 * (2 * c + W.a₁) ^ 3 - 27 * W.a₃ + 9 * W.b₂ * (2 * c + W.a₁))) := by
      rw [← residue_ne_zero_iff_isUnit]
      simpa [(residue_eq_zero_iff _).mpr h₃] using
        mul_ne_zero (pow_ne_zero 2 hb) (hroot (residue R c))
    exact ⟨hu.unit, by rw [IsUnit.unit_spec, hΔ]⟩

/-- *A solution reducing to a nonsplit node forces {name}`Δ` to be a unit times a square.* Over a
valuation ring, suppose that {name}`c₄` is a unit and that the node polynomial
({name}`WeierstrassCurve.nodePolynomial`) does not split over the residue field, so that a singular
point of the reduced curve is a node whose tangent directions are not rational. If an integral
solution $`(x, y)` reduces to a singular point, then {name}`Δ` is associated to the square of an
element; for a discrete valuation with normalized additive valuation $`\operatorname{ord}`,
$`\operatorname{ord}(\Delta)` is even. -/
theorem exists_associated_sq_Δ_of_isSingular (W : WeierstrassCurve R) {x y : R}
    (h : W.toAffine.Equation x y)
    (hs : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y))
    (hc₄ : residue R W.c₄ ≠ 0) (hn : ¬ (W.nodePolynomial.map (residue R)).Splits) :
    ∃ m : R, Associated (m ^ 2) W.Δ := by
  set W' := VariableChange.mk 1 x 0 y • W
  have hX := hs.evalEval_polynomialX_mem_maximalIdeal
  have hY := hs.evalEval_polynomialY_mem_maximalIdeal
  have h₆ : W'.a₆ = 0 := (variableChange_translate_a₆ W x y).trans (neg_eq_zero.mpr h)
  have h₃ : W'.a₃ ∈ maximalIdeal R := variableChange_translate_a₃ W x y ▸ hY
  have h₄ : W'.a₄ ∈ maximalIdeal R :=
    variableChange_translate_a₄ W x y ▸ (maximalIdeal R).neg_mem hX
  -- the translated reduction is singular at the origin
  have h0 : (W'.map (residue R)).toAffine.IsSingular 0 0 := by
    simp [h₆, (residue_eq_zero_iff _).mpr h₃, (residue_eq_zero_iff _).mpr h₄]
  -- there `c₄ = b₂²`, so `b₂` is a unit
  have hb₂ : IsUnit W'.b₂ := by
    have hc := Affine.c₄_eq_b₂_sq_of_isSingular_zero h0
    rw [map_c₄, map_b₂, variableChange_translate_c₄] at hc
    rw [← residue_ne_zero_iff_isUnit]
    exact fun hb ↦ hc₄ (by rw [hc, hb, zero_pow two_ne_zero])
  -- a rational root of the tangent quadratic would split the node polynomial
  have hroot : ∀ t : ResidueField R, t ^ 2 + residue R W'.a₁ * t - residue R W'.a₂ ≠ 0 := by
    intro t ht
    refine hn ?_
    rw [← W.splits_variableChange_nodePolynomial_map_iff (residue R) (VariableChange.mk 1 x 0 y),
      ← map_nodePolynomial, nodePolynomial_eq_of_isSingular_zero _ h0, map_a₁, map_a₂]
    have hfac : C 1 * X ^ 2 + C (residue R W'.a₁) * X + C (-residue R W'.a₂) =
        (X - C t) * (X - C (-residue R W'.a₁ - t)) := by
      rw [show -residue R W'.a₂ = t * (-residue R W'.a₁ - t) by linear_combination ht, C_mul,
        map_sub, map_neg, C_1]
      ring
    rw [hfac]
    exact (Splits.C _).mul ((Splits.X_sub_C _).mul (Splits.X_sub_C _))
  obtain ⟨m, hm⟩ := W'.exists_associated_sq_Δ_of_a₆_eq_zero h₆ h₃ h₄ hb₂ hroot
  exact ⟨m, variableChange_translate_Δ W x y ▸ hm⟩

end ValuationRing

/-! ### Criteria for every point to have nonsingular reduction -/

namespace Affine

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]

/-- *If no integral solution reduces to a singular point, every point has nonsingular
reduction*: $`E_0(F) = W(F)`. Points whose $`x`-coordinate has a pole reduce to the point at
infinity, and every other affine point is an integral solution of the integral model. -/
theorem nonsingularReduction_eq_top_of_forall_not_isSingular
    (h : ∀ x y : v.valuationSubring, (integralModel v.valuationSubring W).toAffine.Equation x y →
      ¬ ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine.IsSingular
        (residue _ x) (residue _ y)) :
    W.nonsingularReduction v = ⊤ := by
  refine eq_top_iff.mpr fun P _ ↦ ?_
  rcases P with _ | ⟨x, y, hxy⟩
  · exact zero_mem _
  rcases le_or_gt (v x) 1 with hx | hx
  · rw [some_mem_nonsingularReduction_iff v hxy hx]
    set x₀ : v.valuationSubring := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩
    set y₀ : v.valuationSubring := ⟨y, (v.mem_valuationSubring_iff y).mpr
      (valuation_y_le_one_of_valuation_x_le_one v hxy.left hx)⟩
    have hE : (integralModel v.valuationSubring W).toAffine.Equation x₀ y₀ :=
      (equation_integralModel_iff v).2 hxy.left
    by_contra hn
    exact h x₀ y₀ hE (isSingular_iff_equation_and_not_nonsingular.mpr ⟨hE.map _, hn⟩)
  · exact mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some])

/-- *If $`\Delta \notin \mathfrak{m}^2`, every point has nonsingular reduction*: $`E_0(F) = W(F)`.
For a discrete valuation with normalized additive valuation $`\operatorname{ord}` the hypothesis is
$`\operatorname{ord}(\Delta) \le 1`, which on a minimal equation is the reduction symbol $`I_0` or
$`I_1`. -/
theorem nonsingularReduction_eq_top_of_Δ_notMem
    (h : (integralModel v.valuationSubring W).Δ ∉ maximalIdeal v.valuationSubring ^ 2) :
    W.nonsingularReduction v = ⊤ :=
  nonsingularReduction_eq_top_of_forall_not_isSingular v fun _ _ hE hs ↦
    h (Δ_mem_maximalIdeal_sq_of_isSingular _ hE hs)

/-- *If the reduction is singular at the origin and no integral solution lies in
$`\mathfrak{m} \times \mathfrak{m}`, every point has nonsingular reduction*: $`E_0(F) = W(F)`. Here
{name}`a₃`, {name}`a₄` and {name}`a₆` of the integral model lie in the maximal ideal, so that the
singular point of the reduced curve is the origin, and the points reducing to it are the integral
solutions with both coordinates in the maximal ideal. -/
theorem nonsingularReduction_eq_top_of_forall_mem_maximalIdeal_not_equation
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    (h : ∀ x y : v.valuationSubring, x ∈ maximalIdeal v.valuationSubring →
      y ∈ maximalIdeal v.valuationSubring →
        ¬ (integralModel v.valuationSubring W).toAffine.Equation x y) :
    W.nonsingularReduction v = ⊤ :=
  nonsingularReduction_eq_top_of_forall_not_isSingular v fun x y hE hs ↦
    have hxy := mem_maximalIdeal_of_isSingular _ h₃ h₄ h₆ hs
    h x y hxy.1 hxy.2 hE

/-- *At a nonsplit node with {name}`Δ` not a unit times a square, every point has nonsingular
reduction*: $`E_0(F) = W(F)`. Here the node polynomial ({name}`WeierstrassCurve.nodePolynomial`) of
the integral model does not split over the residue field (so {name}`c₄` is a unit, since the node
polynomial is constant otherwise), so the singular point of the reduced curve, if any, is a node
without rational tangent directions, and the discriminant of the integral model is not associated to
a square. For a discrete valuation, on a minimal equation, this is nonsplit multiplicative reduction
of type $`I_n` with $`n` odd. -/
theorem nonsingularReduction_eq_top_of_not_splits
    (hn : ¬ ((integralModel v.valuationSubring W).nodePolynomial.map (residue _)).Splits)
    (hΔ : ∀ m : v.valuationSubring, ¬ Associated (m ^ 2) (integralModel v.valuationSubring W).Δ) :
    W.nonsingularReduction v = ⊤ :=
  have hc₄ : residue _ (integralModel v.valuationSubring W).c₄ ≠ 0 := fun h ↦ hn <| by
    rw [nodePolynomial_map_eq_quadratic, map_mul, h]
    simp only [map_zero, mul_zero, zero_mul, zero_add]
    exact Splits.C _
  nonsingularReduction_eq_top_of_forall_not_isSingular v fun _ _ hE hs ↦
    have ⟨m, hm⟩ := exists_associated_sq_Δ_of_isSingular _ hE hs hc₄ hn
    hΔ m hm

/-- *If the reduction is singular at the origin and $`a_6 \notin \mathfrak{m}^2`, every point has
nonsingular reduction*: $`E_0(F) = W(F)`. Here {name}`a₃`, {name}`a₄` and {name}`a₆` of the integral
model lie in the maximal ideal, so that the reduced curve is singular at the origin. For a discrete
valuation, on an equation with $`b_2 \in \mathfrak{m}` as well, these are the conditions at which
Tate's algorithm stops with the symbol $`\mathrm{II}`. -/
theorem nonsingularReduction_eq_top_of_a₆_notMem
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    (h : (integralModel v.valuationSubring W).a₆ ∉ maximalIdeal v.valuationSubring ^ 2) :
    W.nonsingularReduction v = ⊤ :=
  nonsingularReduction_eq_top_of_forall_not_isSingular v fun _ _ hE hs ↦
    h (a₆_mem_maximalIdeal_sq_of_isSingular _ h₃ h₄ h₆ hE hs)

/-! ### Points with singular reduction -/

-- `↓`: tried before `simp` rewrites the membership inside `∉` with
-- `mem_nonsingularReduction_iff`, after which this left-hand side no longer matches.
/-- *When the reduction is singular at the origin, the points with singular reduction are the affine
points with both coordinates in the maximal ideal.* Here {name}`a₃`, {name}`a₄` and {name}`a₆` of
the integral model lie in the maximal ideal, and $`(x, y)` lies outside $`E_0(F)` exactly when
{lean}`v x < 1` and {lean}`v y < 1`. -/
@[simp↓]
theorem some_notMem_nonsingularReduction_iff
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {x y : F} (h : W.Nonsingular x y) :
    Point.some x y h ∉ W.nonsingularReduction v ↔ v x < 1 ∧ v y < 1 := by
  have h0 : ((integralModel v.valuationSubring W).map (residue _)).toAffine.IsSingular 0 0 :=
    (isSingular_zero _).2 <| by simp [(residue_eq_zero_iff _).2, h₃, h₄, h₆]
  constructor
  · intro hn
    have hx : v x ≤ 1 := not_lt.1 fun hx ↦
      hn (mem_nonsingularReduction_of_one_lt v (by rwa [Point.xCoord_some]))
    rw [some_mem_nonsingularReduction_iff v h hx] at hn
    have hy := valuation_y_le_one_of_valuation_x_le_one v h.left hx
    have hE := ((equation_integralModel_iff v (x := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)
      (y := ⟨y, (v.mem_valuationSubring_iff y).mpr hy⟩)).2 h.left).map (residue _)
    obtain ⟨hx0, hy0⟩ := eq_of_isSingular_of_isSingular
      (isSingular_iff_equation_and_not_nonsingular.2 ⟨hE, hn⟩) h0
    exact ⟨(Valuation.mem_maximalIdeal_iff (v := v)).1 ((residue_eq_zero_iff _).1 hx0),
      (Valuation.mem_maximalIdeal_iff (v := v)).1 ((residue_eq_zero_iff _).1 hy0)⟩
  · rintro ⟨hx, hy⟩ hm
    rw [some_mem_nonsingularReduction_iff v h hx.le,
      (residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hx),
      (residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hy)] at hm
    exact (isSingular_iff_equation_and_not_nonsingular.1 h0).2 hm

/-- *When the reduction is singular at the origin, a point with integral coordinates has singular
reduction exactly when both coordinates lie in the maximal ideal.* This is
{name}`WeierstrassCurve.Affine.some_notMem_nonsingularReduction_iff` for coordinates in the
valuation ring. -/
theorem some_coe_notMem_nonsingularReduction_iff
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {x y : v.valuationSubring} (h : W.Nonsingular (x : F) (y : F)) :
    Point.some _ _ h ∉ W.nonsingularReduction v ↔
      x ∈ maximalIdeal v.valuationSubring ∧ y ∈ maximalIdeal v.valuationSubring := by
  rw [some_notMem_nonsingularReduction_iff v h₃ h₄ h₆, Valuation.mem_maximalIdeal_iff,
    Valuation.mem_maximalIdeal_iff]

/-- *When the reduction is singular at the origin, a point with singular reduction is an affine
point whose coordinates lie in the maximal ideal of the valuation ring.* Here {name}`a₃`, {name}`a₄`
and {name}`a₆` of the integral model lie in the maximal ideal. -/
theorem exists_eq_some_of_notMem_nonsingularReduction
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {P : W.Point} (hP : P ∉ W.nonsingularReduction v) :
    ∃ (x y : v.valuationSubring) (h : W.Nonsingular x y), P = .some _ _ h ∧
      x ∈ maximalIdeal v.valuationSubring ∧ y ∈ maximalIdeal v.valuationSubring := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd (zero_mem _) hP
  obtain ⟨hx, hy⟩ := (some_notMem_nonsingularReduction_iff v h₃ h₄ h₆ h).1 hP
  exact ⟨⟨x, (v.mem_valuationSubring_iff x).2 hx.le⟩, ⟨y, (v.mem_valuationSubring_iff y).2 hy.le⟩,
    h, rfl, (Valuation.mem_maximalIdeal_iff (v := v)).2 hx,
    (Valuation.mem_maximalIdeal_iff (v := v)).2 hy⟩

/-- *The chord through two points whose sum has singular reduction.* Let $`(x_1, y_1)` and
$`(x_2, y_2)` be points of $`W(F)` with integral coordinates, at a reduction singular at the origin,
and suppose that their sum has singular reduction. Then the sum is an affine point $`(x_3, y_3)`
with $`x_3, y_3 \in \mathfrak{m}`, and the slope $`\ell =`
{lean}`W.slope (x₁ : F) (x₂ : F) (y₁ : F) (y₂ : F)` of the line through the two points is integral,
with

* $`\mathcal{l}^2 + a_1 \mathcal{l} - a_2 = x_1 + x_2 + x_3`,
* $`y_1 - y_2 = \mathcal{l} (x_1 - x_2)`,
* $`a_4 - a_3 \mathcal{l} - (2 \mathcal{l} + a_1) (y_1 - \mathcal{l} x_1) = x_1 x_2 + x_1 x_3 + x_2 x_3`,
  and
* $`x_1 x_2 x_3 = (y_1 - \mathcal{l} x_1)^2 + a_3 (y_1 - \mathcal{l} x_1) - a_6`.

All but the second identity compare coefficients in the Weierstrass cubic restricted to the line
$`y = \mathcal{l} (x - x_1) + y_1`, whose roots are {lean}`x₁`, {lean}`x₂` and $`x_3`. The
coefficients are those of the integral model. -/
theorem exists_chord_of_add_notMem_nonsingularReduction
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (h₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (h₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {x₁ y₁ x₂ y₂ : v.valuationSubring} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hPQ : Point.some _ _ h₁ + Point.some _ _ h₂ ∉ W.nonsingularReduction v) :
    ∃ (x₃ y₃ ℓ : v.valuationSubring) (h : W.Nonsingular x₃ y₃),
      Point.some _ _ h₁ + Point.some _ _ h₂ = .some _ _ h ∧ (ℓ : F) = W.slope x₁ x₂ y₁ y₂ ∧
      x₃ ∈ maximalIdeal v.valuationSubring ∧ y₃ ∈ maximalIdeal v.valuationSubring ∧
      ℓ ^ 2 + (integralModel v.valuationSubring W).a₁ * ℓ -
        (integralModel v.valuationSubring W).a₂ = x₁ + x₂ + x₃ ∧
      y₁ - y₂ = ℓ * (x₁ - x₂) ∧
      (integralModel v.valuationSubring W).a₄ - (integralModel v.valuationSubring W).a₃ * ℓ -
        (2 * ℓ + (integralModel v.valuationSubring W).a₁) * (y₁ - ℓ * x₁) =
          x₁ * x₂ + x₁ * x₃ + x₂ * x₃ ∧
      x₁ * x₂ * x₃ = (y₁ - ℓ * x₁) ^ 2 + (integralModel v.valuationSubring W).a₃ * (y₁ - ℓ * x₁) -
        (integralModel v.valuationSubring W).a₆ := by
  have hxy : ¬((x₁ : F) = x₂ ∧ (y₁ : F) = W.negY x₂ y₂) := by
    rintro ⟨hx, hy⟩
    exact hPQ (by rw [Point.add_of_Y_eq hx hy]; exact zero_mem _)
  rw [Point.add_some hxy] at hPQ ⊢
  obtain ⟨hx₃, hy₃⟩ := (some_notMem_nonsingularReduction_iff v h₃ h₄ h₆ _).1 hPQ
  set ℓ := W.slope (x₁ : F) x₂ y₁ y₂
  have hO {z : F} (hz : v z < 1) : z ∈ v.valuationSubring :=
    (v.mem_valuationSubring_iff z).2 hz.le
  have hint (z : v.valuationSubring) : v (z : F) ≤ 1 := (v.mem_valuationSubring_iff _).1 z.property
  have hℓ : ℓ ∈ v.valuationSubring := (v.mem_valuationSubring_iff ℓ).2
    (valuation_le_one_of_valuation_addX_le_one v (hint x₁) (hint x₂) hx₃.le)
  -- the coefficients of `X` and `1` in `W(X, ℓ (X − x₁) + y₁) = −(X − x₁) (X − x₂) (X − x₃)`
  obtain ⟨-, hc, hd⟩ := coeffs_of_addPolynomial_eq (W.addPolynomial_slope h₁.left h₂.left hxy)
  -- the line passes through both points
  have hL : (y₁ : F) - y₂ = ℓ * (x₁ - x₂) := by
    linear_combination -Y_eq_slope_mul_add h₁.left h₂.left hxy
  have h2 : ((2 : v.valuationSubring) : F) = 2 := by
    simpa using map_ofNat (algebraMap v.valuationSubring F) 2
  refine ⟨⟨_, hO hx₃⟩, ⟨_, hO hy₃⟩, ⟨ℓ, hℓ⟩, nonsingular_add h₁ h₂ hxy, rfl, rfl,
    (Valuation.mem_maximalIdeal_iff (v := v)).2 hx₃,
    (Valuation.mem_maximalIdeal_iff (v := v)).2 hy₃, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    push_cast
  · simp only [addX, ← integralModel_a₁_eq v.valuationSubring W,
      ← integralModel_a₂_eq v.valuationSubring W, ValuationSubring.algebraMap_apply]
    ring
  · exact hL
  · simp only [← integralModel_a₁_eq v.valuationSubring W,
      ← integralModel_a₃_eq v.valuationSubring W, ← integralModel_a₄_eq v.valuationSubring W,
      ValuationSubring.algebraMap_apply] at hc
    rw [h2]
    linear_combination hc
  · simp only [← integralModel_a₃_eq v.valuationSubring W,
      ← integralModel_a₆_eq v.valuationSubring W, ValuationSubring.algebraMap_apply] at hd
    linear_combination -hd

/-- *Twice a point whose tangent slope lies in $`\mathfrak{m}` has singular reduction.* Here the
reduction is singular at the origin, with $`a_3 \in \mathfrak{m}` and $`a_2 \in \mathfrak{m}`
({name}`a₄` and {name}`a₆` then lie in $`\mathfrak{m}` too, by the slope and curve equations). If
$`(x, y)` has integral coordinates in $`\mathfrak{m}` and the tangent there has slope
$`\mathcal{l} \in \mathfrak{m}`, that is $`\ell (2 y + a_1 x + a_3) = 3 x^2 + 2 a_2 x + a_4 - a_1 y`
with $`2 y + a_1 x + a_3 \ne 0`, then both coordinates of twice the point lie in $`\mathfrak{m}`. -/
theorem two_nsmul_notMem_of_slope_mem
    (h₂ : (integralModel v.valuationSubring W).a₂ ∈ maximalIdeal v.valuationSubring)
    (h₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    {x y ℓ : v.valuationSubring} {hxy : W.Nonsingular x y}
    (hx : x ∈ maximalIdeal v.valuationSubring) (hy : y ∈ maximalIdeal v.valuationSubring)
    (hℓ : ℓ ∈ maximalIdeal v.valuationSubring)
    (hne : 2 * y + (integralModel v.valuationSubring W).a₁ * x +
      (integralModel v.valuationSubring W).a₃ ≠ 0)
    (hslope : ℓ * (2 * y + (integralModel v.valuationSubring W).a₁ * x +
      (integralModel v.valuationSubring W).a₃) = 3 * x ^ 2 +
        2 * (integralModel v.valuationSubring W).a₂ * x + (integralModel v.valuationSubring W).a₄ -
          (integralModel v.valuationSubring W).a₁ * y) :
    2 • Point.some _ _ hxy ∉ W.nonsingularReduction v := by
  set Wo := integralModel v.valuationSubring W
  have h₄ : Wo.a₄ ∈ maximalIdeal v.valuationSubring := by
    have : Wo.a₄ = ℓ * (2 * y + Wo.a₁ * x + Wo.a₃) - 3 * x ^ 2 - 2 * Wo.a₂ * x + Wo.a₁ * y := by
      linear_combination -hslope
    rw [this]
    exact add_mem (sub_mem (sub_mem (Ideal.mul_mem_right _ _ hℓ)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hx 2 two_pos)))
      (Ideal.mul_mem_left _ _ hx)) (Ideal.mul_mem_left _ _ hy)
  have h₆ : Wo.a₆ ∈ maximalIdeal v.valuationSubring := by
    have hE := (Wo.toAffine.equation_iff x y).1 ((equation_integralModel_iff v).2 hxy.left)
    have : Wo.a₆ = y ^ 2 + Wo.a₁ * x * y + Wo.a₃ * y - x ^ 3 - Wo.a₂ * x ^ 2 - Wo.a₄ * x := by
      linear_combination -hE
    rw [this]
    exact sub_mem (sub_mem (sub_mem (add_mem (add_mem (Ideal.pow_mem_of_mem _ hy 2 two_pos)
      (Ideal.mul_mem_left _ _ hy)) (Ideal.mul_mem_left _ _ hy))
      (Ideal.pow_mem_of_mem _ hx 3 three_pos))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hx 2 two_pos)))
      (Ideal.mul_mem_left _ _ hx)
  have hy' : (y : F) ≠ W.negY x y := by
    rw [← coe_negY_integralModel, Ne, Subtype.coe_inj]
    intro h
    exact hne (by rw [negY] at h; linear_combination h)
  have h2 : ((2 : v.valuationSubring) : F) = 2 := by
    simpa using map_ofNat (algebraMap v.valuationSubring F) 2
  have h3 : ((3 : v.valuationSubring) : F) = 3 := by
    simpa using map_ofNat (algebraMap v.valuationSubring F) 3
  have hslopeF : W.slope (x : F) x y y = ℓ := by
    rw [slope_of_Y_ne rfl hy', div_eq_iff (sub_ne_zero.2 hy')]
    have := congrArg ((↑) : v.valuationSubring → F) hslope
    push_cast at this
    rw [h2, h3] at this
    simp only [negY, ← integralModel_a₁_eq v.valuationSubring W,
      ← integralModel_a₂_eq v.valuationSubring W, ← integralModel_a₃_eq v.valuationSubring W,
      ← integralModel_a₄_eq v.valuationSubring W, ValuationSubring.algebraMap_apply]
    linear_combination -this
  have hx₃ : Wo.toAffine.addX x x ℓ ∈ maximalIdeal v.valuationSubring :=
    sub_mem (sub_mem (sub_mem (add_mem (Ideal.pow_mem_of_mem _ hℓ 2 two_pos)
      (Ideal.mul_mem_left _ _ hℓ)) h₂) hx) hx
  have hy₃ : Wo.toAffine.addY x x y ℓ ∈ maximalIdeal v.valuationSubring :=
    sub_mem (sub_mem (neg_mem (add_mem (Ideal.mul_mem_right _ _ hℓ) hy))
      (Ideal.mul_mem_left _ _ hx₃)) h₃
  -- the coordinates of `2 P` are the images of those computed in the integral model
  rw [two_nsmul, Point.add_self_of_Y_ne hy', some_notMem_nonsingularReduction_iff v h₃ h₄ h₆,
    hslopeF, ← coe_addX_integralModel, ← coe_addY_integralModel]
  exact ⟨(Valuation.mem_maximalIdeal_iff (v := v)).1 hx₃,
    (Valuation.mem_maximalIdeal_iff (v := v)).1 hy₃⟩

omit [IsIntegral v.valuationSubring W] in
/-- The chord from $`(\varpi X_1, \varpi^2 Y_1)`, with {lean}`X₁` a non-multiple of {lean}`ϖ`, to
$`(\varpi^2 X_2, \varpi^2 Y_2)` is not vertical and its slope is a multiple of {lean}`ϖ` in the
valuation ring: it is $`\varpi (Y_1 - Y_2) / (X_1 - \varpi X_2)`, and $`X_1 - \varpi X_2` is a unit.
-/
theorem exists_slope_eq_dvd_of_not_dvd {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) (hϖ₀ : ϖ ≠ 0)
    {X₁ Y₁ X₂ Y₂ : v.valuationSubring} (hX₁ : ¬ ϖ ∣ X₁) :
    ∃ L : v.valuationSubring, ϖ ∣ L ∧
      ¬(((ϖ * X₁ : v.valuationSubring) : F) = ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) ∧
        ((ϖ ^ 2 * Y₁ : v.valuationSubring) : F) =
          W.negY ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) ((ϖ ^ 2 * Y₂ : v.valuationSubring) : F)) ∧
      W.slope ((ϖ * X₁ : v.valuationSubring) : F) ((ϖ ^ 2 * X₂ : v.valuationSubring) : F)
        ((ϖ ^ 2 * Y₁ : v.valuationSubring) : F) ((ϖ ^ 2 * Y₂ : v.valuationSubring) : F) = L := by
  -- `x₁ − x₂ = ϖ u` with `u = X₁ − ϖ X₂` a unit
  have hu : IsUnit (X₁ - ϖ * X₂) := (isUnit_iff_not_dvd hϖ).2 fun hd ↦
    hX₁ (by simpa using dvd_add hd (dvd_mul_right ϖ X₂))
  obtain ⟨i, hi⟩ := hu.exists_right_inv
  have hi' : ((X₁ - ϖ * X₂ : v.valuationSubring) : F) * (i : F) = 1 := by
    exact_mod_cast congrArg ((↑) : v.valuationSubring → F) hi
  have hx : ((ϖ * X₁ : v.valuationSubring) : F) ≠ ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) :=
    fun he ↦ mul_ne_zero hϖ₀ hu.ne_zero (Subtype.val_injective (by
      push_cast at he ⊢
      linear_combination he))
  have hxy : ¬(((ϖ * X₁ : v.valuationSubring) : F) = ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) ∧
      ((ϖ ^ 2 * Y₁ : v.valuationSubring) : F) =
        W.negY ((ϖ ^ 2 * X₂ : v.valuationSubring) : F) ((ϖ ^ 2 * Y₂ : v.valuationSubring) : F)) :=
    fun hn ↦ hx hn.1
  -- the slope is `L = ϖ (Y₁ − Y₂) / u`
  refine ⟨ϖ * ((Y₁ - Y₂) * i), dvd_mul_right _ _, hxy, ?_⟩
  rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx)]
  push_cast at hi' ⊢
  linear_combination (-(ϖ : F) ^ 2 * ((Y₁ : F) - Y₂)) * hi'

end Affine

end WeierstrassCurve

end
