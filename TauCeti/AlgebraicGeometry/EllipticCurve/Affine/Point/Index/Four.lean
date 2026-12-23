/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SingularReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
-- Proof-only: the residue quadratic at the last stage of the `Iₙ*` subprocedure.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
-- Proof-only: index two from sums of outside elements.
import TauCeti.GroupTheory.Index.Two
-- Proof-only: Hensel's lemma for a polynomial that is not monic.
import TauCeti.RingTheory.Henselian.Basic
-- Proof-only: units and the maximal ideal of a local ring with principal maximal ideal.
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
-- Proof-only: a root of a quadratic with unit discriminant is simple.
-- Proof-only: simplicity of a residue root from the quadratic discriminant.
import TauCeti.Algebra.QuadraticDiscriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# Points with singular reduction: the index four case $`I_n^*`

Let $`v` be a valuation on a field $`F`, with valuation ring $`O`, maximal ideal
$`\mathfrak{m} = (\varpi)` and residue field $`\kappa`, and let $`W` be a Weierstrass curve over
$`F` with an integral model $`W_O` over $`O`. The points with nonsingular reduction form the
subgroup $`E_0(F)` of $`W(F)` ({name}`WeierstrassCurve.Affine.nonsingularReduction`). When $`F` is
complete for a discrete valuation with perfect residue field and the equation is minimal, the index
$`[E(F) : E_0(F)]` is the local index $`c_v` that Tate's algorithm computes (Silverman, _Advanced
Topics_, IV.9, Table 4.1). This file computes the index at the reduction symbols $`I_n^*` with
$`n \ge 1`, which Tate's algorithm reaches through the subprocedure of its Step 7
({name}`WeierstrassCurve.IsTateOddStage`, {name}`WeierstrassCurve.IsTateEvenStage`). The
subprocedure stops at stage $`n` when a quadratic over $`\kappa` has distinct roots:

* at $`n = 2k + 1`, with $`a_3 = \varpi^{k+2} A_3` and $`a_6 = \varpi^{2k+4} A_6`, the quadratic
  $`T^2 + A_3 T - A_6`;
* at $`n = 2k + 2`, with $`a_2 = \varpi A_2`, $`a_4 = \varpi^{k+3} A_4` and
  $`a_6 = \varpi^{2k+5} A_6`, the quadratic $`A_2 T^2 + A_4 T + A_6`.

Table 4.1 reports $`c_v = 4` when this quadratic has a root in $`\kappa`, and $`c_v = 2` otherwise.
This file proves that over a Henselian valuation ring, and that the index divides $`4` in general.

Every stage of the subprocedure satisfies the normal form $`\varpi \mid a_1`,
$`\varpi \parallel a_2`, $`\varpi^2 \mid a_3`, $`\varpi^3 \mid a_4`, $`\varpi^4 \mid a_6` of stage
$`1`, where the residue cubic is $`T^2 (T + A_2)` with $`A_2 = a_2 / \varpi` a unit. A point with
singular reduction is $`(x, y)` with $`x, y \in \mathfrak{m}`. If $`\varpi^2 \nmid x`, the
Weierstrass equation divided by $`\varpi^2` and $`\varpi^3` shows that $`\varpi^2 \mid y` and
$`x = \varpi X` with $`X \equiv -A_2`: the point reduces to the simple root of the residue cubic. If
$`\varpi^2 \mid x`, then $`\varpi^2 \mid y` as well. Let $`S` be the set of points
$`(\varpi^2 X, \varpi^2 Y)` with $`X` and $`Y` integral. Along the chord through two points the
Weierstrass cubic factors as $`-(X - x_1)(X - x_2)(X - x_3)`, so that
$`x_1 + x_2 + x_3 = \mathcal{l}^2 + a_1 \mathcal{l} - a_2` and
$`x_1 x_2 x_3 = \nu^2 + a_3 \nu - a_6` for the line $`y = \mathcal{l} x + \nu`. Comparing powers of
$`\varpi` in these two identities shows:

* two points with singular reduction outside $`S` add to a point with nonsingular reduction;
* a point with singular reduction outside $`S` plus a point of $`S` has singular reduction;
* two points of $`S` do not add to a point of $`S`.

Hence the points outside $`S` form a subgroup $`H` of $`W(F)` containing $`E_0(F)`, and both
$`[H : E_0(F)]` and $`[W(F) : H]` divide $`2`. Over a Henselian valuation ring the simple root of
the residue cubic lifts to a point of $`H` outside $`E_0(F)`, so $`[H : E_0(F)] = 2`. Following the
subprocedure on the coordinates of a point of $`S` shows that it is
$`(\varpi^{k+2} X, \varpi^{k+2} Y)` with $`Y` (at $`n = 2k + 1`) or $`X` (at $`n = 2k + 2`) a root
of the quadratic above modulo $`\varpi`. So $`S` is empty when the quadratic has no root in
$`\kappa`. Conversely, over a Henselian valuation ring a root, which is simple, lifts to a point of
$`S`, and then $`[W(F) : H] = 2`.

No discreteness, completeness, minimality or perfectness is assumed. Only the existence of points
with singular reduction uses the Henselian hypothesis.

## Main results

All in the namespace {name}`WeierstrassCurve.Affine`:

* {forward (full := WeierstrassCurve.Affine.index_nonsingularReduction_dvd_four_of_isTateTerminal_IStar)}`index_nonsingularReduction_dvd_four_of_isTateTerminal_IStar`:
  at $`I_n^*` with $`n \ge 1`, the index $`[E(F) : E_0(F)]` divides $`4`.
* {forward (full := WeierstrassCurve.Affine.index_nonsingularReduction_dvd_two_of_isTateTerminal_IStar_two_mul_add_one)}`index_nonsingularReduction_dvd_two_of_isTateTerminal_IStar_two_mul_add_one`
  and
  {forward (full := WeierstrassCurve.Affine.index_nonsingularReduction_dvd_two_of_isTateTerminal_IStar_two_mul_add_two)}`index_nonsingularReduction_dvd_two_of_isTateTerminal_IStar_two_mul_add_two`:
  if the quadratic of the last stage has no root in $`\kappa`, the index divides $`2`.
* {forward (full := WeierstrassCurve.Affine.index_nonsingularReduction_eq_two_of_isTateTerminal_IStar_two_mul_add_one)}`index_nonsingularReduction_eq_two_of_isTateTerminal_IStar_two_mul_add_one`
  and
  {forward (full := WeierstrassCurve.Affine.index_nonsingularReduction_eq_two_of_isTateTerminal_IStar_two_mul_add_two)}`index_nonsingularReduction_eq_two_of_isTateTerminal_IStar_two_mul_add_two`:
  over a Henselian valuation ring, if the quadratic has no root in $`\kappa`, the index is $`2`.
* {forward (full := WeierstrassCurve.Affine.index_nonsingularReduction_eq_four_of_isTateTerminal_IStar_two_mul_add_one)}`index_nonsingularReduction_eq_four_of_isTateTerminal_IStar_two_mul_add_one`
  and
  {forward (full := WeierstrassCurve.Affine.index_nonsingularReduction_eq_four_of_isTateTerminal_IStar_two_mul_add_two)}`index_nonsingularReduction_eq_four_of_isTateTerminal_IStar_two_mul_add_two`:
  over a Henselian valuation ring, if the quadratic has a root in $`\kappa`, the index is $`4`.

## References

* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, IV.9.
* J. Tate, _Algorithm for determining the type of a singular fibre in an elliptic pencil_, in
  _Modular Functions of One Variable IV_, LNM 476 (1975), 33–52.
-/

public section

open IsLocalRing Polynomial
open TauCeti.IsLocalRing (isUnit_add_of_dvd isUnit_iff_not_dvd mem_maximalIdeal_iff_dvd)

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve R) {π : R}

namespace Affine

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W]

/-- The valuation ring of `v`. -/
local notation "𝒪" => v.valuationSubring

/-! ### The normal form of the stopping test -/

/-- The data of the normal form of stage $`1`: {lean}`ϖ` is prime, the reduction is singular at the
origin, and $`a_2 = \varpi A_2` with $`A_2` a unit. -/
private theorem stage_data {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    Prime ϖ ∧ (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring ∧
      ∃ A₂ : v.valuationSubring, (integralModel v.valuationSubring W).a₂ = ϖ * A₂ ∧ ¬ ϖ ∣ A₂ := by
  obtain ⟨-, ⟨A₂, hA₂⟩, h₂', h₃, h₄, h₆⟩ := isTateOddStage_iff.1 hst
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact h₂' (by simp [hA₂])
  refine ⟨(Ideal.span_singleton_prime hϖ0).mp (hϖ ▸ (maximalIdeal.isMaximal _).isPrime),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ (by norm_num)).trans h₃),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ (by norm_num)).trans h₄),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ (by norm_num)).trans h₆), A₂, hA₂,
    fun hd ↦ h₂' ?_⟩
  rw [hA₂, pow_two]
  exact mul_dvd_mul_left ϖ hd

/-! ### The points with both coordinates divisible by $`\varpi^2` -/

/-- The affine points $`(x, y)` of $`W(F)` with $`x` and $`y` integral and divisible by $`\varpi^2`.
In the $`I_n^*` branch of Tate's algorithm these are the points with singular reduction whose
$`x`-coordinate does not reduce, after division by {lean}`ϖ`, to the simple root of the residue
cubic. -/
private def farPoints (ϖ : v.valuationSubring) : Set W.Point :=
  {P | ∃ (x y : v.valuationSubring) (h : W.Nonsingular (x : F) (y : F)), P = .some _ _ h ∧
    ϖ ^ 2 ∣ x ∧ ϖ ^ 2 ∣ y}

/-- The negative of a point $`(\varpi^2 X, \varpi^2 Y)` is again of this form, when
$`\varpi^2 \mid a_3`. -/
private theorem neg_mem_farPoints {ϖ : v.valuationSubring}
    (h₃ : ϖ ^ 2 ∣ (integralModel v.valuationSubring W).a₃) {P : W.Point}
    (hP : P ∈ farPoints v ϖ) : -P ∈ farPoints v ϖ := by
  obtain ⟨x, y, h, rfl, hx, hy⟩ := hP
  have hnegY : W.negY (x : F) (y : F) =
      ((-y - (integralModel v.valuationSubring W).a₁ * x -
        (integralModel v.valuationSubring W).a₃ : v.valuationSubring) : F) := by
    rw [negY, ← coe_integralModel_a₁ v, ← coe_integralModel_a₃ v]
    push_cast
    ring
  refine ⟨x, _, hnegY ▸ (nonsingular_neg ..).2 h, ?_, hx,
    dvd_sub (dvd_sub (dvd_neg.2 hy) (hx.mul_left _)) h₃⟩
  rw [Point.neg_some, Point.some.injEq]
  exact ⟨rfl, hnegY⟩

/-- *A point with singular reduction not of the form $`(\varpi^2 X, \varpi^2 Y)` reduces to the
simple root.* On the normal form of stage $`1`, it is $`(\varpi X, \varpi^2 Y)` with
$`X \equiv -A_2` modulo {lean}`ϖ`, where $`a_2 = \varpi A_2`; in particular {name}`X` is a unit. -/
private theorem exists_eq_of_notMem_farPoints {ϖ : v.valuationSubring}
    (hp : Prime ϖ) (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W))
    {A₂ : v.valuationSubring} (hA₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    {x y : v.valuationSubring} (h : W.Nonsingular (x : F) (y : F)) (hx : ϖ ∣ x) (hy : ϖ ∣ y)
    (hF : Point.some _ _ h ∉ farPoints v ϖ) :
    ∃ X Y : v.valuationSubring, x = ϖ * X ∧ y = ϖ ^ 2 * Y ∧ ¬ ϖ ∣ X ∧ ϖ ∣ X + A₂ := by
  obtain ⟨h₁, -, -, h₃, h₄, h₆⟩ := isTateOddStage_iff.1 hst
  obtain ⟨X, rfl⟩ := hx
  obtain ⟨Y, rfl⟩ := hy
  have hE := (equation_integralModel_iff v).2 h.left
  by_cases hX : ϖ ∣ X
  · obtain ⟨X, rfl⟩ := hX
    have hY := (integralModel _ W).dvd_of_equation_sq_mul hp h₃
      ((dvd_pow_self ϖ (by norm_num)).trans h₄) ((pow_dvd_pow ϖ (by norm_num)).trans h₆)
      (X := X) (Y := Y) (by rwa [pow_two, mul_assoc])
    exact absurd ⟨_, _, h, rfl, ⟨X, by ring⟩, by rw [pow_two]; exact mul_dvd_mul_left ϖ hY⟩ hF
  obtain ⟨⟨Y, rfl⟩, hXA⟩ := (integralModel _ W).dvd_and_dvd_add_of_equation hp h₁ hA₂ h₃ h₄ h₆ hX hE
  exact ⟨X, Y, rfl, by ring, hX, hXA⟩

/-- At $`I^*_{2k+1}`, with $`a_3 = \varpi^{k+2} A_3` and $`a_6 = \varpi^{2k+4} A_6`, a point
$`(\varpi^2 X, \varpi^2 Y)` is $`(\varpi^{k+2} X', \varpi^{k+2} Y')` with $`Y'` a root of
$`T^2 + A_3 T - A_6` modulo {lean}`ϖ`. -/
private theorem exists_root_of_mem_farPoints_odd {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 1)))
    {A₃ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ (k + 2) * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 4) * A₆) {P : W.Point}
    (hP : P ∈ farPoints v ϖ) :
    ∃ t : ResidueField v.valuationSubring, t ^ 2 + residue _ A₃ * t - residue _ A₆ = 0 := by
  obtain ⟨hp, -, -, -, A₂, hA₂, hA₂'⟩ :=
    stage_data v hϖ (h.isTateOddStage_zero_of_IStar)
  obtain ⟨h₁, h₂, -, h₃', h₄, h₆'⟩ :=
    isTateOddStage_iff.1 (h.isTateOddStage_of_IStar_two_mul_add_one).1
  obtain ⟨x, y, hxy, -, hx, hy⟩ := hP
  have hE := (equation_integralModel_iff v).2 hxy.left
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := (integralModel _ W).pow_dvd_and_pow_dvd_of_equation hp h₁ hA₂
    hA₂' h₃' h₄ h₆' hE hx hy
  have hq := (integralModel _ W).dvd_quadratic_of_equation_odd hp.ne_zero h₁ h₂ h₃ h₄ h₆ hE
  exact ⟨residue _ Y,
    by simpa using (residue_eq_zero_iff _).2 ((mem_maximalIdeal_iff_dvd hϖ).2 hq)⟩

/-- At $`I^*_{2k+1}`, with $`a_3 = \varpi^{k+2} A_3` and $`a_6 = \varpi^{2k+4} A_6`, a root
{lean}`t` of the residue quadratic $`T^2 + A_3 T - A_6` gives a point $`(0, \varpi^{k+2} Y)`, when
the valuation ring is Henselian: the root is simple, since the discriminant $`A_3^2 + 4 A_6` is
$`b_6 / \varpi^{2k+4}`, a unit by the stopping test, so it lifts to a root $`Y` of
$`T^2 + A_3 T - A_6`. -/
private theorem exists_mem_farPoints_odd [HenselianLocalRing v.valuationSubring]
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 1)))
    {A₃ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ (k + 2) * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 4) * A₆)
    {t : ResidueField v.valuationSubring} (ht : t ^ 2 + residue _ A₃ * t - residue _ A₆ = 0) :
    ∃ P : W.Point, P ∈ farPoints v ϖ := by
  set Wo := integralModel v.valuationSubring W
  obtain ⟨hp, -⟩ := stage_data v hϖ (h.isTateOddStage_zero_of_IStar)
  obtain ⟨-, hb₆⟩ := h.isTateOddStage_of_IStar_two_mul_add_one
  have hD : IsUnit (A₃ ^ 2 + 4 * A₆) := by
    rw [isUnit_iff_not_dvd hϖ]
    rintro ⟨e, he⟩
    exact hb₆ ⟨e, by rw [b₆, h₃, h₆]; linear_combination ϖ ^ (2 * k + 4) * he⟩
  -- lift the root `t` to a root `Y` of `T² + A₃ T − A₆`
  obtain ⟨Y₀, rfl⟩ := residue_surjective t
  obtain ⟨Y, hY₀, -, hu⟩ := TauCeti.HenselianRing.exists_quadratic_root_of_isUnit_discrim
    (I := maximalIdeal v.valuationSubring) (b := A₃) (c := -A₆) (by simpa using hD)
    ((residue_eq_zero_iff _).1 (by simpa [sub_eq_add_neg] using ht))
  have hY' : Y ^ 2 + A₃ * Y - A₆ = 0 := by linear_combination hY₀
  -- the point `(0, ϖ^(k+2) Y)`
  have hns : Wo.toAffine.Nonsingular 0 (ϖ ^ (k + 2) * Y) := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff, h₃, h₆]; linear_combination ϖ ^ (2 * k + 4) * hY', .inr ?_⟩
    rw [h₃]
    exact fun h0 ↦ mul_ne_zero (pow_ne_zero (k + 2) hp.ne_zero) hu.ne_zero
      (by linear_combination h0)
  have hF : W.Nonsingular ((0 : v.valuationSubring) : F)
      ((ϖ ^ (k + 2) * Y : v.valuationSubring) : F) :=
    (nonsingular_integralModel_iff v).1 hns
  exact ⟨Point.some _ _ hF, _, _, hF, rfl, dvd_zero _,
    ((pow_dvd_pow ϖ (by omega)).mul_right Y)⟩

/-- At $`I^*_{2k+2}`, with $`a_2 = \varpi A_2`, $`a_4 = \varpi^{k+3} A_4` and
$`a_6 = \varpi^{2k+5} A_6`, a point $`(\varpi^2 X, \varpi^2 Y)` is
$`(\varpi^{k+2} X', \varpi^{k+2} Y')` with $`X'` a root of $`A_2 T^2 + A_4 T + A_6` modulo
{lean}`ϖ`. -/
private theorem exists_root_of_mem_farPoints_even {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 2)))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ (k + 3) * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 5) * A₆) {P : W.Point}
    (hP : P ∈ farPoints v ϖ) : ∃ t : ResidueField v.valuationSubring,
      residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0 := by
  obtain ⟨h₁, -, h₂', h₃, -, -⟩ :=
    isTateEvenStage_iff.1 (h.isTateEvenStage_of_IStar_two_mul_add_two).1
  obtain ⟨hp, -⟩ := stage_data v hϖ (h.isTateOddStage_zero_of_IStar)
  have hA₂ : ¬ ϖ ∣ A₂ := fun hd ↦ h₂' (by rw [h₂, pow_two]; exact mul_dvd_mul_left ϖ hd)
  obtain ⟨x, y, hxy, -, hx, hy⟩ := hP
  have hE := (equation_integralModel_iff v).2 hxy.left
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := (integralModel _ W).pow_dvd_and_pow_dvd_of_equation hp h₁ h₂ hA₂
    ((pow_dvd_pow ϖ (by omega)).trans h₃) ⟨A₄, h₄⟩ ⟨ϖ * A₆, by rw [h₆]; ring⟩ hE hx hy
  have hq := (integralModel _ W).dvd_quadratic_of_equation_even hp h₁ h₂ h₃ h₄ h₆ hE
  exact ⟨residue _ X,
    by simpa using (residue_eq_zero_iff _).2 ((mem_maximalIdeal_iff_dvd hϖ).2 hq)⟩

/-- At $`I^*_{2k+2}`, with $`a_2 = \varpi A_2`, $`a_4 = \varpi^{k+3} A_4` and
$`a_6 = \varpi^{2k+5} A_6`, a root {lean}`t` of the residue quadratic $`A_2 T^2 + A_4 T + A_6` gives
a point $`(\varpi^{k+2} X, 0)`, when the valuation ring is Henselian: the discriminant
$`A_4^2 - 4 A_2 A_6` is $`(a_4^2 - 4 a_2 a_6) / \varpi^{2k+6}`, a unit by the stopping test, so
{lean}`t` is a simple root and lifts to a root {name}`X` of
$`\varpi^{k+1} T^3 + A_2 T^2 + A_4 T + A_6`. -/
private theorem exists_mem_farPoints_even [HenselianLocalRing v.valuationSubring]
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 2)))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ (k + 3) * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 5) * A₆)
    {t : ResidueField v.valuationSubring}
    (ht : residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0) :
    ∃ P : W.Point, P ∈ farPoints v ϖ := by
  set Wo := integralModel v.valuationSubring W
  obtain ⟨hp, -⟩ := stage_data v hϖ (h.isTateOddStage_zero_of_IStar)
  obtain ⟨-, hdisc⟩ := h.isTateEvenStage_of_IStar_two_mul_add_two
  -- the discriminant `A₄² − 4 A₂ A₆` is a unit, so `2 A₂ z + A₄` is a unit at a root `z`
  have hD : ¬ ϖ ∣ discrim A₂ A₄ A₆ := by
    rw [discrim]
    rintro ⟨e, he⟩
    exact hdisc ⟨e, by rw [discrim, h₂, h₄, h₆]; linear_combination ϖ ^ (2 * k + 6) * he⟩
  have hsimple (z : v.valuationSubring) (hz : ϖ ∣ A₂ * z ^ 2 + A₄ * z + A₆) :
      IsUnit (2 * A₂ * z + A₄) :=
    (isUnit_iff_not_dvd hϖ).2
      (TauCeti.not_dvd_two_mul_mul_add_of_not_dvd_discrim hD (by rwa [← sq]))
  -- the cubic `ϖ^(k+1) T³ + A₂ T² + A₄ T + A₆` and its derivative
  set f : v.valuationSubring[X] := C (ϖ ^ (k + 1)) * X ^ 3 + C A₂ * X ^ 2 + C A₄ * X + C A₆ with hf
  have heval (z : v.valuationSubring) :
      f.eval z = ϖ * (ϖ ^ k * z ^ 3) + (A₂ * z ^ 2 + A₄ * z + A₆) := by
    simp only [hf, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have hder (z : v.valuationSubring) :
      f.derivative.eval z = 2 * A₂ * z + A₄ + ϖ * (3 * ϖ ^ k * z ^ 2) := by
    simp only [hf, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X, derivative_C,
      eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
    push_cast
    ring
  obtain ⟨X₀, rfl⟩ := residue_surjective t
  have hX₀ : ϖ ∣ A₂ * X₀ ^ 2 + A₄ * X₀ + A₆ := by
    rw [← mem_maximalIdeal_iff_dvd hϖ, ← residue_eq_zero_iff]
    simpa using ht
  have hderUnit : IsUnit (f.derivative.eval X₀) := by
    rw [hder]
    exact isUnit_add_of_dvd hϖ (hsimple X₀ hX₀) (dvd_mul_right _ _)
  obtain ⟨X, hX, -⟩ := HenselianRing.exists_isRoot (f := f)
    (a₀ := X₀) (by rw [heval, mem_maximalIdeal_iff_dvd hϖ]; exact dvd_add (dvd_mul_right _ _) hX₀)
    (hderUnit.map _)
  have hroot := hX.eq_zero
  rw [heval] at hroot
  have hu : IsUnit (2 * A₂ * X + A₄ + ϖ * (3 * ϖ ^ k * X ^ 2)) :=
    isUnit_add_of_dvd hϖ (hsimple X ⟨-(ϖ ^ k * X ^ 3), by linear_combination hroot⟩)
      (dvd_mul_right _ _)
  -- the point `(ϖ^(k+2) X, 0)`
  have hns : Wo.toAffine.Nonsingular (ϖ ^ (k + 2) * X) 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff, h₂, h₄, h₆]; linear_combination (-ϖ ^ (2 * k + 5)) * hroot,
      .inl ?_⟩
    rw [h₂, h₄]
    exact fun h0 ↦ mul_ne_zero (neg_ne_zero.2 (pow_ne_zero (k + 3) hp.ne_zero)) hu.ne_zero
      (by linear_combination h0)
  have hF : W.Nonsingular ((ϖ ^ (k + 2) * X : v.valuationSubring) : F)
      ((0 : v.valuationSubring) : F) :=
    (nonsingular_integralModel_iff v).1 hns
  exact ⟨Point.some _ _ hF, _, _, hF, rfl, (pow_dvd_pow ϖ (by omega)).mul_right X, dvd_zero _⟩

/-! ### Points with singular reduction -/

variable [DecidableEq F]

/-- A point $`(\varpi^2 X, \varpi^2 Y)` has singular reduction. -/
private theorem notMem_of_mem_farPoints {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hm₃ : (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring)
    (hm₄ : (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring)
    (hm₆ : (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring)
    {P : W.Point} (hP : P ∈ farPoints v ϖ) : P ∉ W.nonsingularReduction v := by
  obtain ⟨x, y, h, rfl, hx, hy⟩ := hP
  exact (some_coe_notMem_nonsingularReduction_iff v hm₃ hm₄ hm₆ h).2
    ⟨(mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans hx),
      (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans hy)⟩

/-- *Two points with singular reduction, neither of the form $`(\varpi^2 X, \varpi^2 Y)`, add to a
point with nonsingular reduction.* Both are $`(\varpi X_i, \varpi^2 Y_i)` with $`X_i \equiv -A_2`.
If their sum $`(x_3, y_3)` had singular reduction, the chord slope $`\mathcal{l}` would be divisible
by {lean}`ϖ`, so $`x_1 x_2 x_3 = \nu^2 + a_3 \nu - a_6` would force $`\varpi^2 \mid x_3`, and then
$`x_1 + x_2 + x_3 = \mathcal{l}^2 + a_1 \mathcal{l} - a_2` would read $`-2 A_2 \equiv -A_2` modulo
{lean}`ϖ`. -/
private theorem add_mem_of_notMem_farPoints {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v)
    (hPF : P ∉ farPoints v ϖ) (hQF : Q ∉ farPoints v ϖ) : P + Q ∈ W.nonsingularReduction v := by
  obtain ⟨hp, hm₃, hm₄, hm₆, A₂, hA₂, hA₂'⟩ := stage_data v hϖ hst
  obtain ⟨⟨α₁, hα₁⟩, -, -, ⟨α₃, hα₃⟩, -, ⟨α₆, hα₆⟩⟩ := isTateOddStage_iff.1 hst
  obtain ⟨x₁, y₁, h₁, rfl, hx₁, hy₁⟩ :=
    exists_eq_some_of_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hP
  obtain ⟨x₂, y₂, h₂, rfl, hx₂, hy₂⟩ :=
    exists_eq_some_of_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hQ
  obtain ⟨X₁, Y₁, rfl, rfl, hX₁, ⟨c₁, hc₁⟩⟩ := exists_eq_of_notMem_farPoints v hp hst hA₂ h₁
    ((mem_maximalIdeal_iff_dvd hϖ).1 hx₁) ((mem_maximalIdeal_iff_dvd hϖ).1 hy₁) hPF
  obtain ⟨X₂, Y₂, rfl, rfl, hX₂, ⟨c₂, hc₂⟩⟩ := exists_eq_of_notMem_farPoints v hp hst hA₂ h₂
    ((mem_maximalIdeal_iff_dvd hϖ).1 hx₂) ((mem_maximalIdeal_iff_dvd hϖ).1 hy₂) hQF
  by_contra hPQ
  obtain ⟨x₃, -, L, -, -, -, hx₃, -, he₁, -, -, he₃⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hPQ
  obtain ⟨X₃, rfl⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hx₃
  -- `ϖ ∣ ℓ`
  obtain ⟨L, rfl⟩ : ϖ ∣ L := hp.dvd_of_dvd_pow (n := 2)
    ⟨X₁ + X₂ + X₃ - α₁ * L + A₂, by rw [hα₁, hA₂] at he₁; linear_combination he₁⟩
  -- `ϖ² ∣ x₃`
  have hu : IsUnit (X₁ * X₂) :=
    ((isUnit_iff_not_dvd hϖ).2 hX₁).mul ((isUnit_iff_not_dvd hϖ).2 hX₂)
  obtain ⟨X₃, rfl⟩ : ϖ ∣ X₃ := by
    refine (hu.dvd_mul_left).1 ⟨(Y₁ - L * X₁) ^ 2 + α₃ * (Y₁ - L * X₁) - α₆, ?_⟩
    refine mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero) ?_
    rw [hα₃, hα₆] at he₃
    linear_combination he₃
  -- `ϖ ∣ A₂`
  rw [hα₁, hA₂] at he₁
  refine hA₂' ⟨c₁ + c₂ - L ^ 2 - α₁ * L + X₃, mul_left_cancel₀ hp.ne_zero ?_⟩
  linear_combination he₁ + ϖ * hc₁ + ϖ * hc₂

/-- *A point with singular reduction not of the form $`(\varpi^2 X, \varpi^2 Y)`, plus a point of
that form, has singular reduction.* The first is $`(\varpi X_1, \varpi^2 Y_1)` with $`X_1` a unit
and the second is $`(\varpi^2 X_2, \varpi^2 Y_2)`, so the chord has slope
$`\varpi (Y_1 - Y_2) / (X_1 - \varpi X_2)`, divisible by {lean}`ϖ`, and the sum has both coordinates
in the maximal ideal. -/
private theorem add_notMem_of_mem_farPoints {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hPF : P ∉ farPoints v ϖ) (hQ : Q ∈ farPoints v ϖ) :
    P + Q ∉ W.nonsingularReduction v := by
  obtain ⟨hp, hm₃, hm₄, hm₆, A₂, hA₂, -⟩ := stage_data v hϖ hst
  obtain ⟨x₁, y₁, h₁, rfl, hx₁, hy₁⟩ :=
    exists_eq_some_of_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hP
  obtain ⟨X₁, Y₁, rfl, rfl, hX₁, -⟩ := exists_eq_of_notMem_farPoints v hp hst hA₂ h₁
    ((mem_maximalIdeal_iff_dvd hϖ).1 hx₁) ((mem_maximalIdeal_iff_dvd hϖ).1 hy₁) hPF
  obtain ⟨x₂, y₂, h₂, rfl, ⟨X₂, rfl⟩, ⟨Y₂, rfl⟩⟩ := hQ
  obtain ⟨L, hLd, hxy, hℓ⟩ := exists_slope_eq_dvd_of_not_dvd (W := W) v hϖ hp.ne_zero hX₁
  rw [Point.add_some hxy, some_notMem_nonsingularReduction_iff v hm₃ hm₄ hm₆, hℓ]
  set X₃ := L ^ 2 + (integralModel v.valuationSubring W).a₁ * L -
    (integralModel v.valuationSubring W).a₂ - ϖ * X₁ - ϖ ^ 2 * X₂ with hX₃
  have hdX₃ : ϖ ∣ X₃ := by
    obtain ⟨l, hl⟩ := hLd
    rw [hX₃, hA₂, hl]
    exact ⟨ϖ * l ^ 2 + (integralModel v.valuationSubring W).a₁ * l - A₂ - X₁ - ϖ * X₂, by ring⟩
  have hx₃ : W.addX ((ϖ * X₁ : v.valuationSubring) : F) ((ϖ ^ 2 * X₂ : v.valuationSubring) : F)
      (L : F) = ((X₃ : v.valuationSubring) : F) := by
    rw [addX, ← coe_integralModel_a₁ v, ← coe_integralModel_a₂ v, hX₃]
    push_cast
    ring
  have hy₃ : W.addY ((ϖ * X₁ : v.valuationSubring) : F) ((ϖ ^ 2 * X₂ : v.valuationSubring) : F)
      ((ϖ ^ 2 * Y₁ : v.valuationSubring) : F) (L : F) =
        ((-(L * (X₃ - ϖ * X₁) + ϖ ^ 2 * Y₁) - (integralModel v.valuationSubring W).a₁ * X₃ -
          (integralModel v.valuationSubring W).a₃ : v.valuationSubring) : F) := by
    rw [addY, negAddY, hx₃, negY, ← coe_integralModel_a₁ v, ← coe_integralModel_a₃ v]
    push_cast
    ring
  rw [hx₃, hy₃, ← Valuation.mem_maximalIdeal_iff, ← Valuation.mem_maximalIdeal_iff,
    mem_maximalIdeal_iff_dvd hϖ, mem_maximalIdeal_iff_dvd hϖ]
  refine ⟨hdX₃, ?_⟩
  refine dvd_sub (dvd_sub (dvd_neg.2 (dvd_add ?_ ?_)) (hdX₃.mul_left _))
    ((mem_maximalIdeal_iff_dvd hϖ).1 hm₃)
  · exact hLd.mul_right _
  · exact (dvd_pow_self ϖ two_ne_zero).mul_right _

/-- *Two points of the form $`(\varpi^2 X, \varpi^2 Y)` do not add to a point of that form.* If they
did, all three would have singular reduction, and
$`x_1 + x_2 + x_3 = \mathcal{l}^2 + a_1 \mathcal{l} - a_2` would force first
$`\varpi \mid \mathcal{l}` and then $`\varpi^2 \mid a_2`. -/
private theorem add_notMem_farPoints {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : W.Point}
    (hP : P ∈ farPoints v ϖ) (hQ : Q ∈ farPoints v ϖ) : P + Q ∉ farPoints v ϖ := by
  intro hPQ
  obtain ⟨hp, hm₃, hm₄, hm₆, A₂, hA₂, hA₂'⟩ := stage_data v hϖ hst
  obtain ⟨⟨α₁, hα₁⟩, -⟩ := isTateOddStage_iff.1 hst
  have hPQb := notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hPQ
  obtain ⟨x₁, y₁, h₁, rfl, ⟨X₁, rfl⟩, -⟩ := hP
  obtain ⟨x₂, y₂, h₂, rfl, ⟨X₂, rfl⟩, -⟩ := hQ
  obtain ⟨x₃, y₃, L, h₃, heq, -, -, -, he₁, -, -, -⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v hm₃ hm₄ hm₆ hPQb
  obtain ⟨x₃', y₃', h₃', he, ⟨X₃, rfl⟩, -⟩ := hPQ
  obtain rfl : x₃ = ϖ ^ 2 * X₃ :=
    Subtype.val_injective (Point.some.inj (heq.symm.trans he)).1
  rw [hα₁, hA₂] at he₁
  obtain ⟨L, rfl⟩ : ϖ ∣ L := hp.dvd_of_dvd_pow (n := 2)
    ⟨ϖ * X₁ + ϖ * X₂ + ϖ * X₃ - α₁ * L + A₂, by linear_combination he₁⟩
  exact hA₂' ⟨L ^ 2 + α₁ * L - X₁ - X₂ - X₃,
    mul_left_cancel₀ hp.ne_zero (by linear_combination -he₁)⟩

/-! ### The subgroup of points not of the form $`(\varpi^2 X, \varpi^2 Y)` -/

/-- On the normal form of stage $`1`, the points not of the form $`(\varpi^2 X, \varpi^2 Y)`, namely
$`E_0(F)` and the points reducing to the simple root of the residue cubic, form a subgroup of
$`W(F)`. -/
private def nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) : AddSubgroup W.Point where
  carrier := (farPoints v ϖ)ᶜ
  zero_mem' hF := by
    obtain ⟨-, hm₃, hm₄, hm₆, -⟩ := stage_data v hϖ hst
    exact notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hF (zero_mem _)
  add_mem' {P Q} hP hQ hF := by
    obtain ⟨-, hm₃, hm₄, hm₆, -⟩ := stage_data v hϖ hst
    have h₃ : ϖ ^ 2 ∣ (integralModel v.valuationSubring W).a₃ := (isTateOddStage_iff.1 hst).2.2.2.1
    by_cases hP0 : P ∈ W.nonsingularReduction v <;> by_cases hQ0 : Q ∈ W.nonsingularReduction v
    · exact notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hF (add_mem hP0 hQ0)
    · refine add_notMem_of_mem_farPoints v hϖ hst hQ0 hQ (neg_mem_farPoints v h₃ hF) ?_
      simpa using hP0
    · refine add_notMem_of_mem_farPoints v hϖ hst hP0 hP (neg_mem_farPoints v h₃ hF) ?_
      simpa [add_neg_cancel_comm] using hQ0
    · exact notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hF
        (add_mem_of_notMem_farPoints v hϖ hst hP0 hQ0 hP hQ)
  neg_mem' {P} hP hF :=
    hP (by simpa using neg_mem_farPoints v (isTateOddStage_iff.1 hst).2.2.2.1 hF)

private theorem mem_nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P : W.Point} :
    P ∈ nearSubgroup v hϖ hst ↔ P ∉ farPoints v ϖ :=
  Iff.rfl

/-- Two points of the form $`(\varpi^2 X, \varpi^2 Y)` add to a point not of that form. -/
private theorem add_mem_nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : W.Point}
    (hP : P ∉ nearSubgroup v hϖ hst) (hQ : Q ∉ nearSubgroup v hϖ hst) :
    P + Q ∈ nearSubgroup v hϖ hst :=
  (mem_nearSubgroup v hϖ hst).2 <| add_notMem_farPoints v hϖ hst
    (not_not.1 ((mem_nearSubgroup v hϖ hst).not.1 hP))
    (not_not.1 ((mem_nearSubgroup v hϖ hst).not.1 hQ))

/-- $`E_0(F)` lies in the subgroup of points not of the form $`(\varpi^2 X, \varpi^2 Y)`. -/
private theorem le_nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    W.nonsingularReduction v ≤ nearSubgroup v hϖ hst := fun _ hP ↦ by
  obtain ⟨-, hm₃, hm₄, hm₆, -⟩ := stage_data v hϖ hst
  exact (mem_nearSubgroup v hϖ hst).2 fun hF ↦ notMem_of_mem_farPoints v hϖ hm₃ hm₄ hm₆ hF hP

/-- Two points not of the form $`(\varpi^2 X, \varpi^2 Y)` and outside $`E_0(F)` add into $`E_0(F)`.
-/
private theorem add_mem_addSubgroupOf_nearSubgroup {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P Q : nearSubgroup v hϖ hst}
    (hP : P ∉ (W.nonsingularReduction v).addSubgroupOf (nearSubgroup v hϖ hst))
    (hQ : Q ∉ (W.nonsingularReduction v).addSubgroupOf (nearSubgroup v hϖ hst)) :
    P + Q ∈ (W.nonsingularReduction v).addSubgroupOf (nearSubgroup v hϖ hst) := by
  rw [AddSubgroup.mem_addSubgroupOf] at hP hQ ⊢
  exact add_mem_of_notMem_farPoints v hϖ hst hP hQ ((mem_nearSubgroup v hϖ hst).1 P.property)
    ((mem_nearSubgroup v hϖ hst).1 Q.property)

/-- $`E_0(F)` has index dividing $`2` in the subgroup of points not of the form
$`(\varpi^2 X, \varpi^2 Y)`. -/
private theorem relIndex_nearSubgroup_dvd_two {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    (W.nonsingularReduction v).relIndex (nearSubgroup v hϖ hst) ∣ 2 :=
  AddSubgroup.index_dvd_two_of_add_mem fun _ _ ↦ add_mem_addSubgroupOf_nearSubgroup v hϖ hst

/-- The subgroup of points not of the form $`(\varpi^2 X, \varpi^2 Y)` has index dividing $`2`. -/
private theorem index_nearSubgroup_dvd_two {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    (nearSubgroup v hϖ hst).index ∣ 2 :=
  AddSubgroup.index_dvd_two_of_add_mem fun _ _ ↦ add_mem_nearSubgroup v hϖ hst

/-- If some point has the form $`(\varpi^2 X, \varpi^2 Y)`, the subgroup of the other points has
index $`2`. -/
private theorem index_nearSubgroup_eq_two {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) {P : W.Point}
    (hP : P ∈ farPoints v ϖ) : (nearSubgroup v hϖ hst).index = 2 :=
  AddSubgroup.index_eq_two_of_add_mem (fun _ _ ↦ add_mem_nearSubgroup v hϖ hst) (a := P)
    fun hK ↦ (mem_nearSubgroup v hϖ hst).1 hK hP

/-- If no point has the form $`(\varpi^2 X, \varpi^2 Y)`, the subgroup of the other points is
everything. -/
private theorem index_nearSubgroup_eq_one {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W))
    (hF : ∀ P : W.Point, P ∉ farPoints v ϖ) : (nearSubgroup v hϖ hst).index = 1 :=
  AddSubgroup.index_eq_one.2 ((AddSubgroup.eq_top_iff' _).2 fun P ↦
    (mem_nearSubgroup v hϖ hst).2 (hF P))

/-- *On the normal form of stage $`1`, some point reduces to the simple root of the residue cubic*,
when the valuation ring is Henselian. With $`a_2 = \varpi A_2`, $`a_4 = \varpi^3 \alpha_4` and
$`a_6 = \varpi^4 \alpha_6`, the simple root $`-A_2` of the reduction of
$`T^3 + A_2 T^2 + \varpi \alpha_4 T + \varpi \alpha_6` lifts to a root {name}`X`, and
$`(\varpi X, 0)` is a point with singular reduction that is not of the form
$`(\varpi^2 X, \varpi^2 Y)`. -/
private theorem exists_notMem_notMem_farPoints [HenselianLocalRing v.valuationSubring]
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    ∃ P : W.Point, P ∉ W.nonsingularReduction v ∧ P ∉ farPoints v ϖ := by
  obtain ⟨hp, hm₃, hm₄, hm₆, A₂, hA₂, hA₂'⟩ := stage_data v hϖ hst
  obtain ⟨-, -, -, -, ⟨α₄, hα₄⟩, ⟨α₆, hα₆⟩⟩ := isTateOddStage_iff.1 hst
  set Wo := integralModel v.valuationSubring W
  set f : v.valuationSubring[X] := X ^ 3 + C A₂ * X ^ 2 + C (ϖ * α₄) * X + C (ϖ * α₆) with hf
  have hmon : f.Monic := by
    rw [hf]
    monicity!
  -- the derivative `3 z² + 2 A₂ z + ϖ α₄` is a unit at every `z ≡ −A₂`
  have hder (z : v.valuationSubring) :
      f.derivative.eval z = 3 * z ^ 2 + 2 * A₂ * z + ϖ * α₄ := by
    simp only [hf, derivative_add, derivative_X_pow, derivative_C_mul_X_pow, derivative_C_mul_X,
      derivative_C, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
    push_cast
    ring
  have hunit (z : v.valuationSubring) (hz : ϖ ∣ z + A₂) :
      IsUnit (3 * z ^ 2 + 2 * A₂ * z + ϖ * α₄) := by
    obtain ⟨m, hm⟩ := hz
    have hz' : 3 * z ^ 2 + 2 * A₂ * z + ϖ * α₄ =
        A₂ ^ 2 + ϖ * (3 * ϖ * m ^ 2 - 4 * A₂ * m + α₄) := by
      linear_combination (3 * z - A₂ + 3 * ϖ * m) * hm
    rw [hz']
    exact isUnit_add_of_dvd hϖ (((isUnit_iff_not_dvd hϖ).2 hA₂').pow 2) (dvd_mul_right ϖ _)
  have hf₀ : f.eval (-A₂) ∈ maximalIdeal v.valuationSubring := by
    rw [mem_maximalIdeal_iff_dvd hϖ]
    exact ⟨α₆ - α₄ * A₂, by
      simp only [hf, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring⟩
  obtain ⟨X₀, hX₀, hX₀A⟩ :=
    HenselianLocalRing.is_henselian f hmon (-A₂) hf₀ (hder _ ▸ hunit _ (by simp))
  rw [sub_neg_eq_add, mem_maximalIdeal_iff_dvd hϖ] at hX₀A
  have hroot : X₀ ^ 3 + A₂ * X₀ ^ 2 + ϖ * α₄ * X₀ + ϖ * α₆ = 0 := by
    simpa [hf] using hX₀.eq_zero
  -- the point `(ϖ X₀, 0)`
  have hns : Wo.toAffine.Nonsingular (ϖ * X₀) 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff, hA₂, hα₄, hα₆]; linear_combination (-ϖ ^ 3) * hroot, .inl ?_⟩
    rw [hA₂, hα₄]
    exact fun h0 ↦ mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hp.ne_zero)) (hunit X₀ hX₀A).ne_zero
      (by linear_combination h0)
  have hF : W.Nonsingular ((ϖ * X₀ : v.valuationSubring) : F) ((0 : v.valuationSubring) : F) :=
    (nonsingular_integralModel_iff v).1 hns
  refine ⟨Point.some _ _ hF, (some_coe_notMem_nonsingularReduction_iff v hm₃ hm₄ hm₆ hF).2
    ⟨(mem_maximalIdeal_iff_dvd hϖ).2 (dvd_mul_right ϖ X₀), zero_mem _⟩, ?_⟩
  rintro ⟨x, y, h, he, ⟨X, rfl⟩, -⟩
  have hx : ϖ * X₀ = ϖ ^ 2 * X := Subtype.val_injective (Point.some.inj he).1
  have hX₀ : ϖ ∣ X₀ := ⟨X, mul_left_cancel₀ hp.ne_zero (by rw [hx]; ring)⟩
  exact hA₂' (by simpa using dvd_sub hX₀A hX₀)

/-- $`E_0(F)` has index $`2` in the subgroup of points not of the form $`(\varpi^2 X, \varpi^2 Y)`,
when the valuation ring is Henselian. -/
private theorem relIndex_nearSubgroup_eq_two [HenselianLocalRing v.valuationSubring]
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    (W.nonsingularReduction v).relIndex (nearSubgroup v hϖ hst) = 2 := by
  obtain ⟨P, hP, hPF⟩ := exists_notMem_notMem_farPoints v hϖ hst
  exact AddSubgroup.index_eq_two_of_add_mem
    (fun _ _ ↦ add_mem_addSubgroupOf_nearSubgroup v hϖ hst)
    (a := ⟨P, (mem_nearSubgroup v hϖ hst).2 hPF⟩) (by rwa [AddSubgroup.mem_addSubgroupOf])

/-! ### The index at the symbol $`I_n^*` -/

/-- The stage-one normal form of the $`I_n^*` subprocedure already forces
$`[E(F) : E_0(F)]` to divide $`4`, without a terminal stopping condition. -/
theorem index_nonsingularReduction_dvd_four_of_isTateOddStage_zero {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (hst : IsTateOddStage ϖ 0 (integralModel v.valuationSubring W)) :
    (W.nonsingularReduction v).index ∣ 4 := by
  rw [← AddSubgroup.relIndex_mul_index (le_nearSubgroup v hϖ hst)]
  exact mul_dvd_mul (relIndex_nearSubgroup_dvd_two v hϖ hst) (index_nearSubgroup_dvd_two v hϖ hst)

/-- *At the symbol $`I_n^*`, $`[E(F) : E_0(F)]` divides $`4`.* Here {lean}`ϖ` generates the maximal
ideal and Tate's algorithm stops at $`I_n^*` with $`n \ge 1` on the integral model. -/
theorem index_nonsingularReduction_dvd_four_of_isTateTerminal_IStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {n : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (n + 1))) :
    (W.nonsingularReduction v).index ∣ 4 :=
  index_nonsingularReduction_dvd_four_of_isTateOddStage_zero v hϖ h.isTateOddStage_zero_of_IStar

/-- *At the symbol $`I^*_{2k+1}` with no rational root of the residue quadratic, $`[E(F) : E_0(F)]`
divides $`2`.* Here {lean}`ϖ` generates the maximal ideal, Tate's algorithm stops at $`I^*_{2k+1}`
on the integral model, and with $`a_3 = \varpi^{k+2} A_3` and $`a_6 = \varpi^{2k+4} A_6` the
quadratic $`T^2 + A_3 T - A_6` of the last stage of the subprocedure has no root in the residue
field. -/
theorem index_nonsingularReduction_dvd_two_of_isTateTerminal_IStar_two_mul_add_one
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 1)))
    {A₃ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ (k + 2) * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 4) * A₆)
    (hroot : ∀ t : ResidueField v.valuationSubring,
      t ^ 2 + residue _ A₃ * t - residue _ A₆ ≠ 0) :
    (W.nonsingularReduction v).index ∣ 2 := by
  have hst := h.isTateOddStage_zero_of_IStar
  rw [← AddSubgroup.relIndex_mul_index (le_nearSubgroup v hϖ hst),
    index_nearSubgroup_eq_one v hϖ hst fun P hP ↦
      (exists_root_of_mem_farPoints_odd v hϖ h h₃ h₆ hP).elim hroot, mul_one]
  exact relIndex_nearSubgroup_dvd_two v hϖ hst

/-- *At the symbol $`I^*_{2k+1}` with no rational root of the residue quadratic,
$`[E(F) : E_0(F)] = 2`*, when the valuation ring is Henselian, for instance complete. This is the
local index $`c_v = 2` that Tate's algorithm reports at $`I^*_{2k+1}` in that case. Here {lean}`ϖ`
generates the maximal ideal, Tate's algorithm stops at $`I^*_{2k+1}` on the integral model, and with
$`a_3 = \varpi^{k+2} A_3` and $`a_6 = \varpi^{2k+4} A_6` the quadratic $`T^2 + A_3 T - A_6` has no
root in the residue field. -/
theorem index_nonsingularReduction_eq_two_of_isTateTerminal_IStar_two_mul_add_one
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 1)))
    {A₃ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ (k + 2) * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 4) * A₆)
    (hroot : ∀ t : ResidueField v.valuationSubring,
      t ^ 2 + residue _ A₃ * t - residue _ A₆ ≠ 0) :
    (W.nonsingularReduction v).index = 2 := by
  have hst := h.isTateOddStage_zero_of_IStar
  rw [← AddSubgroup.relIndex_mul_index (le_nearSubgroup v hϖ hst),
    index_nearSubgroup_eq_one v hϖ hst fun P hP ↦
      (exists_root_of_mem_farPoints_odd v hϖ h h₃ h₆ hP).elim hroot, mul_one]
  exact relIndex_nearSubgroup_eq_two v hϖ hst

/-- *At the symbol $`I^*_{2k+1}` with a rational root of the residue quadratic,
$`[E(F) : E_0(F)] = 4`*, when the valuation ring is Henselian, for instance complete. This is the
local index $`c_v = 4` that Tate's algorithm reports at $`I^*_{2k+1}` in that case. Here {lean}`ϖ`
generates the maximal ideal, Tate's algorithm stops at $`I^*_{2k+1}` on the integral model, and with
$`a_3 = \varpi^{k+2} A_3` and $`a_6 = \varpi^{2k+4} A_6` the quadratic $`T^2 + A_3 T - A_6` has a
root {lean}`t` in the residue field. -/
theorem index_nonsingularReduction_eq_four_of_isTateTerminal_IStar_two_mul_add_one
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 1)))
    {A₃ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ (k + 2) * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 4) * A₆)
    {t : ResidueField v.valuationSubring} (ht : t ^ 2 + residue _ A₃ * t - residue _ A₆ = 0) :
    (W.nonsingularReduction v).index = 4 := by
  have hst := h.isTateOddStage_zero_of_IStar
  obtain ⟨P, hP⟩ := exists_mem_farPoints_odd v hϖ h h₃ h₆ ht
  rw [← AddSubgroup.relIndex_mul_index (le_nearSubgroup v hϖ hst),
    relIndex_nearSubgroup_eq_two v hϖ hst, index_nearSubgroup_eq_two v hϖ hst hP]

/-- *At the symbol $`I^*_{2k+2}` with no rational root of the residue quadratic, $`[E(F) : E_0(F)]`
divides $`2`.* Here {lean}`ϖ` generates the maximal ideal, Tate's algorithm stops at $`I^*_{2k+2}`
on the integral model, and with $`a_2 = \varpi A_2`, $`a_4 = \varpi^{k+3} A_4` and
$`a_6 = \varpi^{2k+5} A_6` the quadratic $`A_2 T^2 + A_4 T + A_6` of the last stage of the
subprocedure has no root in the residue field. -/
theorem index_nonsingularReduction_dvd_two_of_isTateTerminal_IStar_two_mul_add_two
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 2)))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ (k + 3) * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 5) * A₆)
    (hroot : ∀ t : ResidueField v.valuationSubring,
      residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ ≠ 0) :
    (W.nonsingularReduction v).index ∣ 2 := by
  have hst := h.isTateOddStage_zero_of_IStar
  rw [← AddSubgroup.relIndex_mul_index (le_nearSubgroup v hϖ hst),
    index_nearSubgroup_eq_one v hϖ hst fun P hP ↦
      (exists_root_of_mem_farPoints_even v hϖ h h₂ h₄ h₆ hP).elim hroot, mul_one]
  exact relIndex_nearSubgroup_dvd_two v hϖ hst

/-- *At the symbol $`I^*_{2k+2}` with no rational root of the residue quadratic,
$`[E(F) : E_0(F)] = 2`*, when the valuation ring is Henselian, for instance complete. This is the
local index $`c_v = 2` that Tate's algorithm reports at $`I^*_{2k+2}` in that case. Here {lean}`ϖ`
generates the maximal ideal, Tate's algorithm stops at $`I^*_{2k+2}` on the integral model, and with
$`a_2 = \varpi A_2`, $`a_4 = \varpi^{k+3} A_4` and $`a_6 = \varpi^{2k+5} A_6` the quadratic
$`A_2 T^2 + A_4 T + A_6` has no root in the residue field. -/
theorem index_nonsingularReduction_eq_two_of_isTateTerminal_IStar_two_mul_add_two
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 2)))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ (k + 3) * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 5) * A₆)
    (hroot : ∀ t : ResidueField v.valuationSubring,
      residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ ≠ 0) :
    (W.nonsingularReduction v).index = 2 := by
  have hst := h.isTateOddStage_zero_of_IStar
  rw [← AddSubgroup.relIndex_mul_index (le_nearSubgroup v hϖ hst),
    index_nearSubgroup_eq_one v hϖ hst fun P hP ↦
      (exists_root_of_mem_farPoints_even v hϖ h h₂ h₄ h₆ hP).elim hroot, mul_one]
  exact relIndex_nearSubgroup_eq_two v hϖ hst

/-- *At the symbol $`I^*_{2k+2}` with a rational root of the residue quadratic,
$`[E(F) : E_0(F)] = 4`*, when the valuation ring is Henselian, for instance complete. This is the
local index $`c_v = 4` that Tate's algorithm reports at $`I^*_{2k+2}` in that case. Here {lean}`ϖ`
generates the maximal ideal, Tate's algorithm stops at $`I^*_{2k+2}` on the integral model, and with
$`a_2 = \varpi A_2`, $`a_4 = \varpi^{k+3} A_4` and $`a_6 = \varpi^{2k+5} A_6` the quadratic
$`A_2 T^2 + A_4 T + A_6` has a root {lean}`t` in the residue field. -/
theorem index_nonsingularReduction_eq_four_of_isTateTerminal_IStar_two_mul_add_two
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ}) {k : ℕ}
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar (2 * k + 2)))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ (k + 3) * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ (2 * k + 5) * A₆)
    {t : ResidueField v.valuationSubring}
    (ht : residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0) :
    (W.nonsingularReduction v).index = 4 := by
  have hst := h.isTateOddStage_zero_of_IStar
  obtain ⟨P, hP⟩ := exists_mem_farPoints_even v hϖ h h₂ h₄ h₆ ht
  rw [← AddSubgroup.relIndex_mul_index (le_nearSubgroup v hϖ hst),
    relIndex_nearSubgroup_eq_two v hϖ hst, index_nearSubgroup_eq_two v hϖ hst hP]

end Affine

end WeierstrassCurve

end
