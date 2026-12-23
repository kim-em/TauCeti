/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
public import Mathlib.RingTheory.Henselian
-- Proof-only: the points with singular reduction when the reduction is singular at the origin.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SingularReduction
-- Proof-only: the coordinates of a solution in `(ϖ)` on the normal form at `IV*`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
-- Proof-only: lifting roots of a quadratic with unit discriminant.
import TauCeti.RingTheory.Henselian.Basic
-- Proof-only: divisibility and the derivative of a quadratic.
import TauCeti.Algebra.QuadraticDiscriminant
-- Proof-only: index three from a covering by three cosets.
import TauCeti.GroupTheory.Index.Three
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import scripts.DocRoles

set_option doc.verso true

/-!
# Points with singular reduction: the index three case $`\mathrm{IV}^*`

Let $`v` be a valuation on a field $`F` whose valuation ring $`O` has maximal ideal
$`\mathfrak{m} = (\varpi)`, and let $`W` be a Weierstrass curve over $`F` with an integral model
$`W_O` over $`O`. The points with nonsingular reduction form the subgroup $`E_0(F)` of $`W(F)`
({name}`WeierstrassCurve.Affine.nonsingularReduction`). When $`F` is complete for a discrete
valuation with perfect residue field and the equation is minimal, the index $`[E(F) : E_0(F)]` is
the local index $`c_v` that Tate's algorithm computes (Silverman, _Advanced Topics_, IV.9, Table
4.1). This file computes the index at the reduction symbol $`\mathrm{IV}^*`, where $`c_v` is $`3` or
$`1` according to whether the residue quadratic $`T^2 + (a_3 / \varpi^2) T - a_6 / \varpi^4` has a
root in the residue field.

Tate's algorithm stops at $`\mathrm{IV}^*` on an equation with $`\varpi \mid a_1`,
$`\varpi^2 \mid a_2`, $`a_3 = \varpi^2 A_3`, $`\varpi^3 \mid a_4`, $`a_6 = \varpi^4 A_6` and
$`\varpi^5 \nmid b_6 = \varpi^4 (A_3^2 + 4 A_6)`, so that the residue quadratic $`T^2 + A_3 T - A_6`
has distinct roots. A point $`(x, y)` with singular reduction has $`x, y \in \mathfrak{m}`;
comparing powers of $`\varpi` in the Weierstrass equation gives $`x = \varpi^2 X` and
$`y = \varpi^2 Y`, where the residue of $`Y` is a root of the residue quadratic. The two roots sort
the points with singular reduction into two classes, exchanged by negation, since
$`-(x, y) = (x, -y - a_1 x - a_3)` and the two roots add up to $`-A_3`.

* If $`P` and $`Q` have singular reduction in different classes, then $`P + Q` has nonsingular
  reduction. Indeed, if $`P`, $`Q` and $`P + Q` all have singular reduction, then the slope
  $`\mathcal{l}` of the chord through $`P` and $`Q` lies in $`\mathfrak{m}` because
  $`\mathcal{l}^2 + a_1 \mathcal{l} - a_2 = x_1 + x_2 + x_3`, so
  $`y_1 - y_2 = \mathcal{l} (x_1 - x_2)` is divisible by $`\varpi^3`, and $`P` and $`Q` are in the
  same class.
* If $`P` has singular reduction, so does $`2 P`: the tangent at $`P` has slope
  $`(3 x^2 + 2 a_2 x + a_4 - a_1 y) / (2 y + a_1 x + a_3)`, whose numerator is divisible by
  $`\varpi^3` and whose denominator is $`\varpi^2` times a unit, as the derivative $`2 Y + A_3` of
  the residue quadratic at the simple root $`Y` is a unit.

So if $`P` has singular reduction, every point lies in $`E_0(F)`, in $`P + E_0(F)` or in
$`-P + E_0(F)`, and these cosets are distinct since $`2 P \notin E_0(F)`: the index is $`3`.
Otherwise the index is $`1`. Over a Henselian valuation ring, a root of the residue quadratic lifts
to a root $`Y` of $`T^2 + A_3 T - A_6`, and $`(0, \varpi^2 Y)` is a point with singular reduction.

In particular $`[E(F) : E_0(F)]` divides $`3` with no further hypothesis. No completeness,
discreteness, minimality or hypothesis on the residue field is needed except where stated.

## Main results

* {forward}`WeierstrassCurve.Affine.index_nonsingularReduction_eq_three_of_isTateTerminal_IVStar_of_notMem`:
  at the symbol $`\mathrm{IV}^*`, if some point has singular reduction, then $`[E(F) : E_0(F)] = 3`.
* {forward}`WeierstrassCurve.Affine.index_nonsingularReduction_dvd_three_of_isTateTerminal_IVStar`:
  at the symbol $`\mathrm{IV}^*`, $`[E(F) : E_0(F)]` divides $`3`.
* {forward}`WeierstrassCurve.Affine.exists_notMem_nonsingularReduction_of_isTateTerminal_IVStar` and
  {forward}`WeierstrassCurve.Affine.index_nonsingularReduction_eq_three_of_isTateTerminal_IVStar`:
  at the symbol $`\mathrm{IV}^*` over a Henselian valuation ring, if the residue quadratic has a
  root, some point has singular reduction, and $`[E(F) : E_0(F)] = 3`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VII.6.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, IV.9.
* J. Tate, _Algorithm for determining the type of a singular fibre in an elliptic pencil_, in
  _Modular Functions of One Variable IV_, LNM 476 (1975), 33–52.
-/

public section

open IsLocalRing Polynomial TauCeti
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)

namespace WeierstrassCurve

namespace Affine

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W]

/-- At the symbol $`\mathrm{IV}^*`, the uniformiser is prime and the reduction is singular at the
origin: {name}`a₃`, {name}`a₄` and {name}`a₆` lie in the maximal ideal. -/
private theorem prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) :
    Prime ϖ ∧ (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring := by
  obtain ⟨-, -, ⟨A₃, h₃⟩, -, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨-, d₃, d₄, d₆⟩ := h.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ fun _ ↦ nofun
  refine ⟨(IsTateTerminal.prime_and_not_dvd_of_IVStar
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime) h h₃ h₆).1, ?_⟩
  simp only [hϖ, Ideal.mem_span_singleton]
  exact ⟨d₃, d₄, d₆⟩

/-- *At the symbol $`\mathrm{IV}^*`, negation exchanges the two classes.* The negative of a point
$`(\varpi^2 X, \varpi^2 Y)` is $`(\varpi^2 X, \varpi^2 Y')` with $`\varpi \mid Y' + Y + A_3`, where
$`a_3 = \varpi^2 A_3`, since $`-(x, y) = (x, -y - a_1 x - a_3)` and $`\varpi \mid a_1`. -/
private theorem exists_neg_eq_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {A₃ : v.valuationSubring}
    (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * A₃) {x y X Y : v.valuationSubring}
    {hxy : W.Nonsingular x y} (hx : x = ϖ ^ 2 * X) (hy : y = ϖ ^ 2 * Y) :
    ∃ (Y' : v.valuationSubring) (h' : W.Nonsingular x ((ϖ ^ 2 * Y' : v.valuationSubring) : F)),
      -Point.some _ _ hxy = Point.some _ _ h' ∧ ϖ ∣ Y' + Y + A₃ := by
  obtain ⟨A₁, hA₁⟩ := (isTateTerminal_IVStar.1 h).1
  have hneg : W.negY x y = ((ϖ ^ 2 * (-Y - A₃ - ϖ * A₁ * X) : v.valuationSubring) : F) := by
    rw [← coe_negY_integralModel, negY, hx, hy, hA₁, h₃]
    congr 1
    ring
  refine ⟨_, hneg ▸ (nonsingular_neg ..).2 hxy, ?_, ⟨-(A₁ * X), by ring⟩⟩
  rw [Point.neg_some, Point.some.injEq]
  exact ⟨rfl, hneg⟩

variable [DecidableEq F]

/-- At the symbol $`\mathrm{IV}^*`, a point with singular reduction is $`(\varpi^2 X, \varpi^2 Y)`
with {name}`X` and $`Y` integral and the residue of $`Y` a root of the residue quadratic
$`T^2 + A_3 T - A_6`. -/
private theorem exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {A₃ A₆ : v.valuationSubring}
    (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 4 * A₆) {x y : v.valuationSubring}
    {hxy : W.Nonsingular x y} (hP : Point.some _ _ hxy ∉ W.nonsingularReduction v) :
    ∃ X Y, x = ϖ ^ 2 * X ∧ y = ϖ ^ 2 * Y ∧ ϖ ∣ Y ^ 2 + A₃ * Y - A₆ := by
  obtain ⟨h₁, h₂, -, h₄, -, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨hp, m₃, m₄, m₆⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨hx, hy⟩ := (some_notMem_nonsingularReduction_iff v m₃ m₄ m₆ hxy).1 hP
  exact exists_eq_sq_mul_of_equation _ hp h₁ h₂ h₃ h₄ h₆
    ((equation_integralModel_iff v).2 hxy.left)
    ((mem_maximalIdeal_iff_dvd hϖ).1 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hx))
    ((mem_maximalIdeal_iff_dvd hϖ).1 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hy))

/-- *At the symbol $`\mathrm{IV}^*`, two points whose sum has singular reduction lie in the same
class.* If $`(x_1, y_1)`, $`(x_2, y_2)` and their sum all have singular reduction, then
$`\varpi^3 \mid y_1 - y_2`: the slope $`\mathcal{l}` of the chord lies in $`\mathfrak{m}` and
$`y_1 - y_2 = \mathcal{l} (x_1 - x_2)` with $`\varpi^2 \mid x_1, x_2`. -/
private theorem pow_three_dvd_sub_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar)
    {x₁ y₁ x₂ y₂ : v.valuationSubring} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hP : Point.some _ _ h₁ ∉ W.nonsingularReduction v)
    (hQ : Point.some _ _ h₂ ∉ W.nonsingularReduction v)
    (hPQ : Point.some _ _ h₁ + Point.some _ _ h₂ ∉ W.nonsingularReduction v) :
    ϖ ^ 3 ∣ y₁ - y₂ := by
  obtain ⟨ha₁, ha₂, ⟨A₃, h₃⟩, -, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨hp, m₃, m₄, m₆⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨X₁, -, rfl, -, -⟩ := exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hP
  obtain ⟨X₂, -, rfl, -, -⟩ := exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hQ
  obtain ⟨x₃, -, ℓ, -, -, -, hx₃, -, hs, hL, -⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v m₃ m₄ m₆ hPQ
  -- the slope is divisible by `ϖ`, since `ℓ² = x₁ + x₂ + x₃ + a₂ − a₁ ℓ`
  have hℓ : ϖ ∣ ℓ := by
    refine hp.dvd_of_dvd_pow (n := 2) ?_
    rw [show ℓ ^ 2 = ϖ * (ϖ * X₁) + ϖ * (ϖ * X₂) + x₃ + (integralModel v.valuationSubring W).a₂ -
        (integralModel v.valuationSubring W).a₁ * ℓ by linear_combination hs]
    exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _))
      ((mem_maximalIdeal_iff_dvd hϖ).1 hx₃)) ((dvd_pow_self ϖ two_ne_zero).trans ha₂))
      (ha₁.mul_right ℓ)
  rw [hL, show ϖ ^ 2 * X₁ - ϖ ^ 2 * X₂ = ϖ ^ 2 * (X₁ - X₂) by ring, pow_succ']
  exact mul_dvd_mul hℓ (dvd_mul_right _ _)

/-- *At the symbol $`\mathrm{IV}^*`, twice a point with singular reduction has singular reduction.*
At $`(\varpi^2 X, \varpi^2 Y)` the tangent has slope
$`(3 x^2 + 2 a_2 x + a_4 - a_1 y) / (2 y + a_1 x + a_3)`, whose numerator is $`\varpi^3` times an
integer and whose denominator is $`\varpi^2` times a unit, since the derivative $`2 Y + A_3` of the
residue quadratic at its simple root $`Y` is a unit. So the slope lies in $`\mathfrak{m}`. -/
private theorem two_nsmul_notMem_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {x y : v.valuationSubring}
    {hxy : W.Nonsingular x y} (hP : Point.some _ _ hxy ∉ W.nonsingularReduction v) :
    2 • Point.some _ _ hxy ∉ W.nonsingularReduction v := by
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h₃⟩, ⟨A₄, hA₄⟩, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨-, m₃, _, _⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨hp, hb⟩ := IsTateTerminal.prime_and_not_dvd_of_IVStar
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime) h h₃ h₆
  obtain ⟨X, Y, rfl, rfl, hY⟩ :=
    exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hP
  -- the denominator `2 y + a₁ x + a₃` of the tangent slope is `ϖ² D` with `D` a unit
  have hDu : IsUnit (2 * Y + A₃ + ϖ * A₁ * X) := by
    by_contra hn
    refine not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul (p := ϖ) hb hY ?_
    rw [show 2 * Y + A₃ = (2 * Y + A₃ + ϖ * A₁ * X) - ϖ * (A₁ * X) by ring]
    exact dvd_sub ((mem_maximalIdeal_iff_dvd hϖ).1 ((mem_maximalIdeal _).2 hn)) (dvd_mul_right _ _)
  have hden : 2 * (ϖ ^ 2 * Y) + (integralModel v.valuationSubring W).a₁ * (ϖ ^ 2 * X) +
      (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * (2 * Y + A₃ + ϖ * A₁ * X) := by
    rw [hA₁, h₃]
    ring
  -- the slope is `ϖ N / D`, where the numerator `3 x² + 2 a₂ x + a₄ − a₁ y` is `ϖ³ N`
  refine two_nsmul_notMem_of_slope_mem v
    ((mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * A₂, by rw [hA₂]; ring⟩) m₃
    ((mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * X, by ring⟩)
    ((mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * Y, by ring⟩)
    (ℓ := ϖ * ((3 * ϖ * X ^ 2 + 2 * ϖ * A₂ * X + A₄ - A₁ * Y) * ↑hDu.unit⁻¹))
    ((mem_maximalIdeal_iff_dvd hϖ).2 (dvd_mul_right _ _)) ?_ ?_
  · rw [hden]
    exact mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hDu.ne_zero
  · rw [hden, hA₁, hA₂, hA₄]
    linear_combination (ϖ ^ 3 * (3 * ϖ * X ^ 2 + 2 * ϖ * A₂ * X + A₄ - A₁ * Y)) *
      hDu.val_inv_mul

/-! ### The index at $`\mathrm{IV}^*` -/

/-- *At the reduction symbol $`\mathrm{IV}^*`, if some point has singular reduction, then
$`[E(F) : E_0(F)] = 3`.* Here {lean}`ϖ` generates the maximal ideal of the valuation ring, and
Tate's algorithm, run on the integral model with uniformiser {lean}`ϖ`, stops with the symbol
$`\mathrm{IV}^*`: $`\varpi \mid a_1`, $`\varpi^2 \mid a_2`, $`\varpi^2 \mid a_3`,
$`\varpi^3 \mid a_4`, $`\varpi^4 \mid a_6` and $`\varpi^5 \nmid b_6`. If {lean}`P` has singular
reduction, then $`E_0(F)`, $`P + E_0(F)` and $`-P + E_0(F)` are the three cosets. -/
theorem index_nonsingularReduction_eq_three_of_isTateTerminal_IVStar_of_notMem
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) : (W.nonsingularReduction v).index = 3 := by
  obtain ⟨-, -, ⟨A₃, h₃⟩, -, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IVStar.1 h
  obtain ⟨hp, hb⟩ := IsTateTerminal.prime_and_not_dvd_of_IVStar
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime) h h₃ h₆
  obtain ⟨-, m₃, m₄, m₆⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨x₀, y₀, h₀, rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  obtain ⟨X₀, Y₀, hx₀, hy₀, hY₀⟩ :=
    exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hP
  -- the derivative `2 Y₀ + A₃` of the residue quadratic at `Y₀` is a unit
  have hY₀' : ¬ ϖ ∣ 2 * Y₀ + A₃ := not_dvd_two_mul_add_of_not_dvd_sq_add_four_mul hb hY₀
  refine AddSubgroup.index_eq_three_of_two_nsmul_notMem
    (two_nsmul_notMem_of_isTateTerminal_IVStar v hϖ h hP) fun Q ↦ ?_
  by_cases hQ : Q ∈ W.nonsingularReduction v
  · exact Or.inl hQ
  obtain ⟨x, y, hxy, rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hQ
  obtain ⟨X, Y, -, hy, hY⟩ := exists_eq_sq_mul_of_notMem_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hQ
  -- `Y` is congruent to one of the two roots `Y₀` and `-Y₀ - A₃` of the residue quadratic
  have hcancel {z : v.valuationSubring} (hz : ϖ ^ 3 ∣ ϖ ^ 2 * z) : ϖ ∣ z :=
    (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).1 (by rwa [← pow_succ])
  rcases hp.dvd_or_dvd (show ϖ ∣ (Y - Y₀) * (Y + Y₀ + A₃) by
    rw [show (Y - Y₀) * (Y + Y₀ + A₃) = (Y ^ 2 + A₃ * Y - A₆) - (Y₀ ^ 2 + A₃ * Y₀ - A₆) by ring]
    exact dvd_sub hY hY₀) with hd | hd
  · -- `Q` is in the class of `P`, so `-P + Q ∈ E₀(F)`
    refine Or.inr (Or.inl (by_contra fun hn ↦ hY₀' ?_))
    -- `-P = (x₀, ϖ² Y₀')` with `Y₀' ≡ -Y₀ - A₃`, and `-P`, `Q` are in the same class
    obtain ⟨Y₀', h₀', hneg, hY₀''⟩ :=
      exists_neg_eq_of_isTateTerminal_IVStar v h h₃ hx₀ hy₀ (hxy := h₀)
    rw [hneg] at hn
    have hd' := hcancel (show ϖ ^ 3 ∣ ϖ ^ 2 * (Y₀' - Y) by
      rw [mul_sub, ← hy]
      exact pow_three_dvd_sub_of_isTateTerminal_IVStar v hϖ h (by rwa [← hneg, neg_mem_iff]) hQ hn)
    rw [show 2 * Y₀ + A₃ = (Y₀' + Y₀ + A₃) - (Y₀' - Y) - (Y - Y₀) by ring]
    exact dvd_sub (dvd_sub hY₀'' hd') hd
  · -- `Q` is in the class of `-P`, so `P + Q ∈ E₀(F)`
    refine Or.inr (Or.inr (by_contra fun hn ↦ hY₀' ?_))
    have hd' := hcancel (show ϖ ^ 3 ∣ ϖ ^ 2 * (Y₀ - Y) by
      rw [mul_sub, ← hy₀, ← hy]
      exact pow_three_dvd_sub_of_isTateTerminal_IVStar v hϖ h hP hQ hn)
    rw [show 2 * Y₀ + A₃ = (Y + Y₀ + A₃) + (Y₀ - Y) by ring]
    exact dvd_add hd hd'

/-- *At the reduction symbol $`\mathrm{IV}^*`, $`[E(F) : E_0(F)]` divides $`3`.* It is $`3` when
some point has singular reduction, and $`1` otherwise. Here {lean}`ϖ` generates the maximal ideal of
the valuation ring, and Tate's algorithm, run on the integral model with uniformiser {lean}`ϖ`,
stops with the symbol $`\mathrm{IV}^*`. -/
theorem index_nonsingularReduction_dvd_three_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) :
    (W.nonsingularReduction v).index ∣ 3 := by
  by_cases hP : ∃ P, P ∉ W.nonsingularReduction v
  · obtain ⟨P, hP⟩ := hP
    rw [index_nonsingularReduction_eq_three_of_isTateTerminal_IVStar_of_notMem v hϖ h hP]
  · push Not at hP
    rw [AddSubgroup.index_eq_one.2 (eq_top_iff.2 fun P _ ↦ hP P)]
    exact one_dvd 3

/-- *At the reduction symbol $`\mathrm{IV}^*`, some point has singular reduction* when the valuation
ring is Henselian, for instance complete, and the residue quadratic $`T^2 + A_3 T - A_6` has a root
in the residue field, where $`a_3 = \varpi^2 A_3` and $`a_6 = \varpi^4 A_6`. Here {lean}`ϖ`
generates the maximal ideal of the valuation ring, and Tate's algorithm, run on the integral model
with uniformiser {lean}`ϖ`, stops with the symbol $`\mathrm{IV}^*`. The root is simple, so it lifts
to a root $`Y` of $`T^2 + A_3 T - A_6`, and the point is $`(0, \varpi^2 Y)`. -/
theorem exists_notMem_nonsingularReduction_of_isTateTerminal_IVStar
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {A₃ A₆ : v.valuationSubring}
    (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 4 * A₆)
    (hroot : ∃ t : ResidueField v.valuationSubring, t ^ 2 + residue _ A₃ * t - residue _ A₆ = 0) :
    ∃ P : W.Point, P ∉ W.nonsingularReduction v := by
  obtain ⟨-, m₃, m₄, m₆⟩ := prime_and_mem_maximalIdeal_of_isTateTerminal_IVStar v hϖ h
  obtain ⟨hp, hb⟩ := IsTateTerminal.prime_and_not_dvd_of_IVStar
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime) h h₃ h₆
  -- lift the root of the residue quadratic by Hensel's lemma
  obtain ⟨t, ht⟩ := hroot
  obtain ⟨t₀, rfl⟩ := residue_surjective t
  obtain ⟨Y, hY₀, -, hu⟩ := TauCeti.HenselianRing.exists_quadratic_root_of_isUnit_discrim
    (I := maximalIdeal v.valuationSubring) (b := A₃) (c := -A₆)
    (by simpa using (TauCeti.IsLocalRing.isUnit_iff_not_dvd hϖ).2 hb)
    ((residue_eq_zero_iff _).1 (by simpa [sub_eq_add_neg] using ht))
  have hY : Y ^ 2 + A₃ * Y - A₆ = 0 := by linear_combination hY₀
  have hY' : ¬ ϖ ∣ 2 * Y + A₃ := (TauCeti.IsLocalRing.isUnit_iff_not_dvd hϖ).1 hu
  have hns : (integralModel v.valuationSubring W).toAffine.Nonsingular 0 (ϖ ^ 2 * Y) := by
    rw [nonsingular_iff']
    refine ⟨by
      rw [equation_iff, h₃, h₆]
      linear_combination ϖ ^ 4 * hY, Or.inr ?_⟩
    rw [h₃, mul_zero, add_zero, show 2 * (ϖ ^ 2 * Y) + ϖ ^ 2 * A₃ = ϖ ^ 2 * (2 * Y + A₃) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hp.ne_zero) fun h0 ↦ hY' (h0 ▸ dvd_zero ϖ)
  have hF := (nonsingular_integralModel_iff v).1 hns
  have hy : v ((ϖ ^ 2 * Y : v.valuationSubring) : F) < 1 :=
    (Valuation.mem_maximalIdeal_iff (v := v)).1
      ((mem_maximalIdeal_iff_dvd hϖ).2 (Dvd.intro (ϖ * Y) (by ring)))
  exact ⟨Point.some _ _ hF, (some_notMem_nonsingularReduction_iff v m₃ m₄ m₆ hF).2 ⟨by simp, hy⟩⟩

/-- *At the reduction symbol $`\mathrm{IV}^*`, $`[E(F) : E_0(F)] = 3`* when the valuation ring is
Henselian, for instance complete, and the residue quadratic $`T^2 + A_3 T - A_6` has a root in the
residue field, where $`a_3 = \varpi^2 A_3` and $`a_6 = \varpi^4 A_6`. This is the local index
$`c_v = 3` that Tate's algorithm reports at $`\mathrm{IV}^*` in that case. Here {lean}`ϖ` generates
the maximal ideal of the valuation ring, and Tate's algorithm, run on the integral model with
uniformiser {lean}`ϖ`, stops with the symbol $`\mathrm{IV}^*`. -/
theorem index_nonsingularReduction_eq_three_of_isTateTerminal_IVStar
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar) {A₃ A₆ : v.valuationSubring}
    (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 4 * A₆)
    (hroot : ∃ t : ResidueField v.valuationSubring, t ^ 2 + residue _ A₃ * t - residue _ A₆ = 0) :
    (W.nonsingularReduction v).index = 3 := by
  obtain ⟨P, hP⟩ := exists_notMem_nonsingularReduction_of_isTateTerminal_IVStar v hϖ h h₃ h₆ hroot
  exact index_nonsingularReduction_eq_three_of_isTateTerminal_IVStar_of_notMem v hϖ h hP

end Affine

end WeierstrassCurve

end
