/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
-- Proof-only: the points with singular reduction when the reduction is singular at the origin, the
-- chord through two of them, and the solutions divisible by `ϖ` on the normal form of `I₀*`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
-- Proof-only: a common root of a cubic and its derivative divides the discriminant.
import TauCeti.Algebra.CubicDiscriminant
-- Proof-only: membership in the maximal ideal `(ϖ)` is divisibility by `ϖ`.
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
-- Proof-only: a multiple of `ϖ` in the valuation ring has value less than `1`.
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Points with singular reduction at the reduction symbol $`I_0^*`

Let $`v` be a valuation on a field $`F`, with valuation ring $`O`, maximal ideal
$`\mathfrak{m} = (\varpi)` and residue field $`k`, and let $`W` be a Weierstrass curve over $`F`
with an integral model $`W_O` over $`O`. The points with nonsingular reduction form the subgroup
$`E_0(F)` of $`W(F)` ({name}`WeierstrassCurve.Affine.nonsingularReduction`). When $`F` is complete
for a discrete valuation with perfect residue field and the equation is minimal, the index
$`[E(F) : E_0(F)]` is the local index $`c_v` that Tate's algorithm computes (Silverman, _Advanced
Topics_, IV.9, Table 4.1). This file computes it at the reduction symbol $`I_0^*`, where Tate's
algorithm reports $`c_v = 1 + \#\{\text{roots of the residue cubic in } k\}`.

At $`I_0^*` the integral model is in the normal form $`\varpi \mid a_1`, $`a_2 = \varpi A_2`,
$`\varpi^2 \mid a_3`, $`a_4 = \varpi^2 A_4`, $`a_6 = \varpi^3 A_6`, and the *residue cubic*
$`T^3 + A_2 T^2 + A_4 T + A_6` has nonzero discriminant over $`k`
({name}`WeierstrassCurve.IsTateTerminal`). A point with singular reduction is an affine point
$`(x, y)` with $`x, y \in \mathfrak{m}`
({name}`WeierstrassCurve.Affine.some_notMem_nonsingularReduction_iff`). Comparing powers of
$`\varpi` in the Weierstrass equation shows $`x = \varpi X` and $`y = \varpi^2 Y` with
$`X, Y \in O`, and the residue of $`X` is a root of the residue cubic.

Two points $`P = (\varpi X_1, y_1)` and $`Q = (\varpi X_2, y_2)` with singular reduction are then
congruent modulo $`E_0(F)` up to sign exactly when $`X_1` and $`X_2` have the same residue:
$`P + Q \in E_0(F)` if and only if $`X_1 \equiv X_2`
({forward}`WeierstrassCurve.Affine.add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero`).
If the residues differ, the line through $`P` and $`Q` has slope
$`\mathcal{l} = (y_1 - y_2) / (x_1 - x_2) \in \varpi O`, since $`v(x_1 - x_2) = v(\varpi)` and
$`\varpi^2 \mid y_1 - y_2`, so the third intersection point and with it $`P + Q` has coordinates in
$`\mathfrak{m}`. If the residues agree and $`P + Q = -(\varpi X_3, y_3)` has singular reduction as
well, then $`\mathcal{l} \in \mathfrak{m}`, and dividing the factorisation

$`x^3 + a_2 x^2 + a_4 x + a_6 - (\ell (x - x_1) + y_1)^2 - (a_1 x + a_3) (\ell (x - x_1) + y_1) = (x - x_1) (x - x_2) (x - x_3)`

of the Weierstrass cubic along the line by $`\varpi^3` at $`x = \varpi T` shows that the residue
cubic is $`(T - X_1) (T - X_2) (T - X_3)` modulo $`\varpi`. A repeated root would make its
discriminant vanish, which the stopping test for $`I_0^*` excludes.

So the cosets of $`E_0(F)` other than $`E_0(F)` itself correspond to the roots of the residue cubic
in $`k` that some point with singular reduction reduces to. Over a Henselian valuation ring every
root $`t` occurs: it lifts to a root $`X` of $`T^3 + A_2 T^2 + A_4 T + A_6` in $`O`, since the roots
of the residue cubic are simple, and $`(\varpi X, 0)` is a point of $`W` with singular reduction.
Hence $`[E(F) : E_0(F)] = 1 + \#\{\text{roots of the residue cubic in } k\}`, which is $`1`, $`2` or
$`4`.

## Main results

* {forward}`WeierstrassCurve.Affine.exists_xCoord_eq_of_isTateTerminal_IStar_zero`: a point with
  singular reduction has $`x = \varpi X`, with the residue of $`X` a root of the residue cubic.
* {forward}`WeierstrassCurve.Affine.exists_yCoord_eq_of_isTateTerminal_IStar_zero`:
  a point with singular reduction has $`y = \varpi^2 Y`.
* {forward}`WeierstrassCurve.Affine.add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero`:
  for two points $`(\varpi X_1, y_1)` and $`(\varpi X_2, y_2)` with singular reduction, the sum has
  nonsingular reduction exactly when $`X_1` and $`X_2` have the same residue.
* {forward}`WeierstrassCurve.Affine.exists_notMem_nonsingularReduction_of_isTateTerminal_IStar_zero`:
  over a Henselian valuation ring, every root of the residue cubic is the residue of $`x / \varpi`
  for some point with singular reduction.
* {forward}`WeierstrassCurve.Affine.index_nonsingularReduction_eq_of_isTateTerminal_IStar_zero`:
  over a Henselian valuation ring,
  $`[E(F) : E_0(F)] = 1 + \#\{\text{roots of the residue cubic in } k\}`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VII.6.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, IV.9.
* J. Tate, _Algorithm for determining the type of a singular fibre in an elliptic pencil_, in
  _Modular Functions of One Variable IV_, LNM 476 (1975), 33–52.
-/

public section

open IsLocalRing Polynomial
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)

namespace WeierstrassCurve

namespace Affine

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]

omit [DecidableEq F] in
/-- The consequences of the stopping test for $`I_0^*` used below, given $`a_2 = \varpi A_2`,
$`a_4 = \varpi^2 A_4` and $`a_6 = \varpi^3 A_6`: {lean}`ϖ` is prime, $`\varpi \mid a_1`,
$`\varpi^2 \mid a_3`, and {lean}`ϖ` does not divide the discriminant of the residue cubic
$`T^3 + A_2 T^2 + A_4 T + A_6`. -/
private theorem prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) :
    Prime ϖ ∧ ϖ ∣ (integralModel v.valuationSubring W).a₁ ∧
      ϖ ^ 2 ∣ (integralModel v.valuationSubring W).a₃ ∧ ¬ ϖ ∣ (Cubic.mk 1 A₂ A₄ A₆).discr := by
  obtain ⟨h₁, -, h₃, -, -, hD⟩ := isTateTerminal_IStar_zero.1 h
  -- The discriminant is homogeneous of weight `6` in `(a₂, a₄, a₆)`.
  have hdiscr : (Cubic.mk 1 (integralModel v.valuationSubring W).a₂
      (integralModel v.valuationSubring W).a₄ (integralModel v.valuationSubring W).a₆).discr =
      ϖ ^ 6 * (Cubic.mk 1 A₂ A₄ A₆).discr := by
    simp only [h₂, h₄, h₆, Cubic.discr]
    ring
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact hD (by simp [hdiscr])
  refine ⟨(Ideal.span_singleton_prime hϖ0).mp (hϖ ▸ (maximalIdeal.isMaximal _).isPrime), h₁, h₃,
    fun hd ↦ hD ?_⟩
  rw [hdiscr, pow_succ]
  exact mul_dvd_mul_left _ hd

omit [DecidableEq F] in
/-- At $`I_0^*`, the coefficients {name}`a₃`, {name}`a₄` and {name}`a₆` of the integral model lie in
the maximal ideal, as {name}`some_notMem_nonsingularReduction_iff` requires. -/
private theorem mem_maximalIdeal_of_isTateTerminal_IStar_zero {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0)) :
    (integralModel v.valuationSubring W).a₃ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₄ ∈ maximalIdeal v.valuationSubring ∧
      (integralModel v.valuationSubring W).a₆ ∈ maximalIdeal v.valuationSubring := by
  obtain ⟨-, -, h₃, h₄, h₆, -⟩ := isTateTerminal_IStar_zero.1 h
  exact ⟨(mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans h₃),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ two_ne_zero).trans h₄),
    (mem_maximalIdeal_iff_dvd hϖ).2 ((dvd_pow_self ϖ three_ne_zero).trans h₆)⟩

/-- A point with singular reduction at $`I_0^*`, with $`x = \varpi X`, has $`y = \varpi^2 Y`, and
{name}`X` is a root of the residue cubic modulo {lean}`ϖ`. -/
private theorem exists_yCoord_eq_and_dvd_cubic {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) {X : v.valuationSubring}
    (hX : P.xCoord = ((ϖ * X : v.valuationSubring) : F)) :
    ∃ Y : v.valuationSubring, P.yCoord = ((ϖ ^ 2 * Y : v.valuationSubring) : F) ∧
      ϖ ∣ X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ := by
  obtain ⟨hp, h₁, h₃, -⟩ :=
    prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  obtain ⟨x, y, hxy, rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  rw [Point.xCoord_some] at hX
  obtain rfl := Subtype.val_injective hX
  obtain ⟨⟨Y, rfl⟩, hX⟩ := (integralModel v.valuationSubring W).sq_dvd_and_dvd_cubic_of_equation hp
    h₁ h₂ h₃ h₄ h₆ ((equation_integralModel_iff v).2 hxy.left)
  exact ⟨Y, Point.yCoord_some hxy, hX⟩

/-- *At $`I_0^*`, a point with singular reduction has $`x = \varpi X`, with the residue of {name}`X`
a root of the residue cubic.* Here {lean}`ϖ` generates the maximal ideal of the valuation ring,
Tate's algorithm stops at $`I_0^*` on the integral model, and $`a_2 = \varpi A_2`,
$`a_4 = \varpi^2 A_4`, $`a_6 = \varpi^3 A_6`, so that the residue cubic is
$`T^3 + A_2 T^2 + A_4 T + A_6` over the residue field. -/
theorem exists_xCoord_eq_of_isTateTerminal_IStar_zero
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) :
    ∃ X : v.valuationSubring, P.xCoord = ((ϖ * X : v.valuationSubring) : F) ∧
      residue _ X ^ 3 + residue _ A₂ * residue _ X ^ 2 + residue _ A₄ * residue _ X +
        residue _ A₆ = 0 := by
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  obtain ⟨x, y, hxy, rfl, hx, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  obtain ⟨X, rfl⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hx
  obtain ⟨-, -, hc⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hP (Point.xCoord_some hxy)
  refine ⟨X, Point.xCoord_some hxy, ?_⟩
  simpa using (residue_eq_zero_iff _).2 ((mem_maximalIdeal_iff_dvd hϖ).2 hc)

/-- *At $`I_0^*`, a point with singular reduction has $`y = \varpi^2 Y`.* Here {lean}`ϖ` generates
the maximal ideal of the valuation ring and Tate's algorithm stops at $`I_0^*` on the integral
model. -/
theorem exists_yCoord_eq_of_isTateTerminal_IStar_zero
    {ϖ : v.valuationSubring} (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0)) {P : W.Point}
    (hP : P ∉ W.nonsingularReduction v) :
    ∃ Y : v.valuationSubring, P.yCoord = ((ϖ ^ 2 * Y : v.valuationSubring) : F) := by
  obtain ⟨-, ⟨A₂, h₂⟩, -, ⟨A₄, h₄⟩, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IStar_zero.1 h
  obtain ⟨X, hX, -⟩ := exists_xCoord_eq_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆ hP
  obtain ⟨Y, hY, -⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hP hX
  exact ⟨Y, hY⟩

/-! ### Sums of points with singular reduction -/

/-- *At $`I_0^*`, three collinear points with singular reduction reduce to the three roots of the
residue cubic.* If $`P = (\varpi X_1, y_1)`, $`Q = (\varpi X_2, y_2)` and
$`P + Q = -(\varpi X_3, y_3)` all have singular reduction, then
$`T^3 + A_2 T^2 + A_4 T + A_6 \equiv (T - X_1) (T - X_2) (T - X_3)` modulo {lean}`ϖ`: this is the
factorisation of the Weierstrass cubic along the line through {lean}`P` and {lean}`Q`, divided by
$`\varpi^3`. -/
private theorem exists_dvd_of_add_notMem_nonsingularReduction {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v)
    (hPQ : P + Q ∉ W.nonsingularReduction v) {X₁ X₂ : v.valuationSubring}
    (hX₁ : P.xCoord = ((ϖ * X₁ : v.valuationSubring) : F))
    (hX₂ : Q.xCoord = ((ϖ * X₂ : v.valuationSubring) : F)) :
    ∃ X₃ : v.valuationSubring, ϖ ∣ X₁ + X₂ + X₃ + A₂ ∧
      ϖ ∣ X₁ * X₂ + X₁ * X₃ + X₂ * X₃ - A₄ ∧ ϖ ∣ X₁ * X₂ * X₃ + A₆ := by
  obtain ⟨hp, ⟨A₁, hA₁⟩, ⟨A₃, hA₃⟩, -⟩ :=
    prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  obtain ⟨Y₁, hY₁, -⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hP hX₁
  obtain ⟨x₁, y₁, h₁, rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hP
  obtain ⟨x₂, y₂, h₂', rfl, -, -⟩ := exists_eq_some_of_notMem_nonsingularReduction v m₃ m₄ m₆ hQ
  -- the chord through `P` and `Q`, with slope `ℓ` and third point `(x₃, y₃)`
  obtain ⟨x₃, y₃, ℓ, -, -, -, hx₃, -, hb, -, hc, -⟩ :=
    exists_chord_of_add_notMem_nonsingularReduction v m₃ m₄ m₆ hPQ
  obtain ⟨X₃, rfl⟩ := (mem_maximalIdeal_iff_dvd hϖ).1 hx₃
  rw [Point.xCoord_some] at hX₁ hX₂
  rw [Point.yCoord_some] at hY₁
  obtain rfl := Subtype.val_injective hX₁
  obtain rfl := Subtype.val_injective hX₂
  obtain rfl := Subtype.val_injective hY₁
  have hE := (equation_integralModel_iff v).2 h₁.left
  rw [equation_iff, hA₁, h₂, hA₃, h₄, h₆] at hE
  rw [hA₁, h₂] at hb
  rw [hA₁, hA₃, h₄] at hc
  -- the slope lies in `𝔪`: `ℓ (ℓ + ϖ A₁) = ϖ (X₁ + X₂ + X₃ + A₂)`
  obtain ⟨L, rfl⟩ : ϖ ∣ ℓ := by
    have hprod : ϖ ∣ ℓ * (ℓ + ϖ * A₁) := ⟨X₁ + X₂ + X₃ + A₂, by linear_combination hb⟩
    rcases hp.dvd_or_dvd hprod with hℓ | hℓ
    · exact hℓ
    · simpa using (dvd_add_left (dvd_mul_right ϖ A₁)).1 hℓ
  -- divide the coefficients of `X²` and `X` along the chord by `ϖ` and `ϖ²`, and the constant
  -- coefficient, which the equation at `P` determines from the other two, by `ϖ³`
  refine ⟨X₃, ⟨L ^ 2 + A₁ * L, ?_⟩,
    ⟨2 * X₁ * L ^ 2 + (A₁ * X₁ - 2 * Y₁ - A₃) * L - A₁ * Y₁, ?_⟩,
    ⟨X₁ ^ 2 * L ^ 2 - (2 * X₁ * Y₁ + A₃ * X₁) * L + Y₁ ^ 2 + A₃ * Y₁, ?_⟩⟩
  · apply mul_left_cancel₀ hp.ne_zero
    linear_combination -hb
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination -hc
  · apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
    linear_combination -hE + ϖ ^ 2 * X₁ ^ 2 * hb - ϖ * X₁ * hc

/-- *At $`I_0^*`, two points with singular reduction whose $`x / \varpi` have different residues add
up to a point with singular reduction.* The line through $`P = (\varpi X_1, \varpi^2 Y_1)` and
$`Q = (\varpi X_2, \varpi^2 Y_2)` has slope $`\varpi (Y_1 - Y_2) / (X_1 - X_2)` with $`X_1 - X_2` a
unit, so the coordinates of $`P + Q` lie in $`\mathfrak{m}`. -/
private theorem add_notMem_nonsingularReduction_of_not_dvd_sub {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v)
    {X₁ X₂ : v.valuationSubring} (hX₁ : P.xCoord = ((ϖ * X₁ : v.valuationSubring) : F))
    (hX₂ : Q.xCoord = ((ϖ * X₂ : v.valuationSubring) : F)) (hX : ¬ ϖ ∣ X₁ - X₂) :
    P + Q ∉ W.nonsingularReduction v := by
  obtain ⟨hp, ⟨A₁, hA₁⟩, ⟨A₃, hA₃⟩, -⟩ :=
    prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  obtain ⟨Y₁, hY₁, -⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hP hX₁
  obtain ⟨Y₂, hY₂, -⟩ := exists_yCoord_eq_and_dvd_cubic v hϖ h h₂ h₄ h₆ hQ hX₂
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd (zero_mem _) hP
  rcases Q with _ | ⟨x₂, y₂, h₂'⟩
  · exact absurd (zero_mem _) hQ
  rw [Point.xCoord_some] at hX₁ hX₂
  rw [Point.yCoord_some] at hY₁ hY₂
  -- `X₁ − X₂` is a unit, so `x₁ ≠ x₂`
  have hu : IsUnit (X₁ - X₂) :=
    notMem_maximalIdeal.1 fun hm ↦ hX ((mem_maximalIdeal_iff_dvd hϖ).1 hm)
  have hx : x₁ ≠ x₂ := fun he ↦ hu.ne_zero <| sub_eq_zero.2 <|
    mul_left_cancel₀ hp.ne_zero (Subtype.val_injective (hX₁ ▸ hX₂ ▸ he))
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun hxy ↦ hx hxy.1
  have ha₁ : W.a₁ = ϖ * A₁ := by
    rw [← integralModel_a₁_eq v.valuationSubring W, hA₁]; simp
  have ha₂ : W.a₂ = ϖ * A₂ := by
    rw [← integralModel_a₂_eq v.valuationSubring W, h₂]; simp
  have ha₃ : W.a₃ = ϖ ^ 2 * A₃ := by
    rw [← integralModel_a₃_eq v.valuationSubring W, hA₃]; simp
  -- the slope is `ϖ L` with `L = (Y₁ − Y₂) / (X₁ − X₂)`
  set L : v.valuationSubring := (Y₁ - Y₂) * ↑hu.unit⁻¹
  have hinv : ((↑hu.unit⁻¹ : v.valuationSubring) : F) * ((X₁ : F) - X₂) = 1 := by
    have h := congrArg (fun z : v.valuationSubring ↦ (z : F)) hu.val_inv_mul
    push_cast at h
    exact h
  have hℓ : W.slope x₁ x₂ y₁ y₂ = ((ϖ * L : v.valuationSubring) : F) := by
    rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx), hX₁, hX₂, hY₁, hY₂]
    push_cast [L]
    linear_combination (-(ϖ : F) ^ 2 * ((Y₁ : F) - Y₂)) * hinv
  -- the coordinates of `P + Q`, as elements of `𝔪`
  set X₃ : v.valuationSubring := (ϖ * L) ^ 2 + ϖ * A₁ * (ϖ * L) - ϖ * A₂ - ϖ * X₁ - ϖ * X₂
  set Y₃ : v.valuationSubring := -((ϖ * L) * (X₃ - ϖ * X₁) + ϖ ^ 2 * Y₁) - ϖ * A₁ * X₃ - ϖ ^ 2 * A₃
  have hX₃ : X₃ ∈ maximalIdeal v.valuationSubring :=
    (mem_maximalIdeal_iff_dvd hϖ).2 ⟨ϖ * L ^ 2 + ϖ * A₁ * L - A₂ - X₁ - X₂, by ring⟩
  have hY₃ : Y₃ ∈ maximalIdeal v.valuationSubring :=
    (mem_maximalIdeal_iff_dvd hϖ).2 ⟨-(L * (X₃ - ϖ * X₁) + ϖ * Y₁) - A₁ * X₃ - ϖ * A₃, by ring⟩
  rw [Point.add_some hxy]
  refine (some_notMem_nonsingularReduction_iff v m₃ m₄ m₆ _).2 ⟨?_, ?_⟩
  · convert (Valuation.mem_maximalIdeal_iff (v := v)).1 hX₃ using 2
    rw [addX, hℓ, ha₁, ha₂, hX₁, hX₂]
    simp only [X₃]
    push_cast
    ring
  · convert (Valuation.mem_maximalIdeal_iff (v := v)).1 hY₃ using 2
    rw [addY, negY, negAddY, addX, hℓ, ha₁, ha₂, ha₃, hX₁, hX₂, hY₁]
    simp only [Y₃, X₃]
    push_cast
    ring

/-- *At $`I_0^*`, two points with singular reduction add up to a point with nonsingular reduction
exactly when their values of $`x / \varpi` have the same residue.* Here $`P = (\varpi X_1, y_1)` and
$`Q = (\varpi X_2, y_2)` have singular reduction, {lean}`ϖ` generates the maximal ideal of the
valuation ring, and Tate's algorithm stops at $`I_0^*` on the integral model. Since
$`-Q = (\varpi X_2, -y_2 - a_1 x_2 - a_3)`, this assigns to each coset of $`E_0(F)` other than
$`E_0(F)` itself a root of the residue cubic
({name}`exists_xCoord_eq_of_isTateTerminal_IStar_zero`), distinct cosets getting distinct roots.
That every root arises needs the Henselian hypothesis of
{forward}`exists_notMem_nonsingularReduction_of_isTateTerminal_IStar_zero`. -/
theorem add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0)) {P Q : W.Point}
    (hP : P ∉ W.nonsingularReduction v) (hQ : Q ∉ W.nonsingularReduction v)
    {X₁ X₂ : v.valuationSubring} (hX₁ : P.xCoord = ((ϖ * X₁ : v.valuationSubring) : F))
    (hX₂ : Q.xCoord = ((ϖ * X₂ : v.valuationSubring) : F)) :
    P + Q ∈ W.nonsingularReduction v ↔ residue _ X₁ = residue _ X₂ := by
  obtain ⟨-, ⟨A₂, h₂⟩, -, ⟨A₄, h₄⟩, ⟨A₆, h₆⟩, -⟩ := isTateTerminal_IStar_zero.1 h
  have hres : residue _ X₁ = residue _ X₂ ↔ ϖ ∣ X₁ - X₂ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_iff_dvd hϖ]
  rw [hres]
  constructor
  · intro hPQ
    by_contra hX
    exact add_notMem_nonsingularReduction_of_not_dvd_sub v hϖ h h₂ h₄ h₆ hP hQ hX₁ hX₂ hX hPQ
  · intro hX
    by_contra hPQ
    obtain ⟨X₃, hs₁, hs₂, hs₃⟩ :=
      exists_dvd_of_add_notMem_nonsingularReduction v hϖ h h₂ h₄ h₆ hP hQ hPQ hX₁ hX₂
    exact (prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆).2.2.2
      (TauCeti.Cubic.dvd_discr_of_dvd_sub hs₁ hs₂ hs₃ hX)

/-! ### Over a Henselian valuation ring -/

/-- *At $`I_0^*` over a Henselian valuation ring, every root of the residue cubic comes from a point
with singular reduction.* Here {lean}`ϖ` generates the maximal ideal of the valuation ring, Tate's
algorithm stops at $`I_0^*` on the integral model, and $`a_2 = \varpi A_2`, $`a_4 = \varpi^2 A_4`,
$`a_6 = \varpi^3 A_6`. A root {lean}`t` of the residue cubic $`T^3 + A_2 T^2 + A_4 T + A_6` is
simple, since the cubic has nonzero discriminant, so it lifts to a root {name}`X` of
$`T^3 + A_2 T^2 + A_4 T + A_6` in the valuation ring, and $`(\varpi X, 0)` is a point of {lean}`W`
with singular reduction. -/
theorem exists_notMem_nonsingularReduction_of_isTateTerminal_IStar_zero
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆)
    {t : ResidueField v.valuationSubring}
    (ht : t ^ 3 + residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0) :
    ∃ P : W.Point, P ∉ W.nonsingularReduction v ∧ ∃ X : v.valuationSubring,
      P.xCoord = ((ϖ * X : v.valuationSubring) : F) ∧ residue _ X = t := by
  obtain ⟨hp, -, -, hD⟩ :=
    prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆
  obtain ⟨m₃, m₄, m₆⟩ := mem_maximalIdeal_of_isTateTerminal_IStar_zero v hϖ h
  -- a root of `T³ + A₂ T² + A₄ T + A₆` modulo `ϖ` is simple
  have hsimple (z : v.valuationSubring) (hz : ϖ ∣ z ^ 3 + A₂ * z ^ 2 + A₄ * z + A₆) :
      IsUnit (3 * z ^ 2 + 2 * A₂ * z + A₄) :=
    notMem_maximalIdeal.1 fun hm ↦ hD (TauCeti.Cubic.dvd_discr hz
      (dvd_pow ((mem_maximalIdeal_iff_dvd hϖ).1 hm) two_ne_zero))
  -- lift `t` to a root `X` by Hensel's lemma
  set p : (v.valuationSubring)[X] := (Cubic.mk 1 A₂ A₄ A₆).toPoly
  have heval (z : v.valuationSubring) : p.eval z = z ^ 3 + A₂ * z ^ 2 + A₄ * z + A₆ := by
    simp [p, Cubic.toPoly]
  have hder (z : v.valuationSubring) : p.derivative.eval z = 3 * z ^ 2 + 2 * A₂ * z + A₄ := by
    simp [p, Cubic.toPoly]
    ring
  obtain ⟨t₀, rfl⟩ := residue_surjective t
  have ht₀ : ϖ ∣ t₀ ^ 3 + A₂ * t₀ ^ 2 + A₄ * t₀ + A₆ :=
    (mem_maximalIdeal_iff_dvd hϖ).1 ((residue_eq_zero_iff _).1 (by simpa using ht))
  obtain ⟨X, hX, hXt⟩ := HenselianLocalRing.is_henselian p Cubic.monic_of_a_eq_one' t₀
    ((mem_maximalIdeal_iff_dvd hϖ).2 (heval t₀ ▸ ht₀)) (hder t₀ ▸ hsimple t₀ ht₀)
  have hX0 : X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ = 0 := heval X ▸ hX.eq_zero
  -- the point `(ϖ X, 0)`
  have hns : (integralModel v.valuationSubring W).toAffine.Nonsingular (ϖ * X) 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff, h₂, h₄, h₆]; linear_combination -ϖ ^ 3 * hX0, Or.inl ?_⟩
    rw [h₂, h₄]
    have hne : 3 * X ^ 2 + 2 * A₂ * X + A₄ ≠ 0 := (hsimple X (hX0 ▸ dvd_zero ϖ)).ne_zero
    have hϖ2 : ϖ ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    intro hzero
    apply hne
    exact (mul_eq_zero.1 (by linear_combination -hzero)).resolve_left hϖ2
  have hF : W.Nonsingular ((ϖ * X : v.valuationSubring) : F) ((0 : v.valuationSubring) : F) := by
    have := ((integralModel v.valuationSubring W).toAffine.map_nonsingular
      (IsFractionRing.injective _ F) _ _).mpr hns
    rwa [← baseChange_integralModel_eq v.valuationSubring W]
  exact ⟨.some _ _ hF, (some_notMem_nonsingularReduction_iff v m₃ m₄ m₆ hF).2
    ⟨v.map_lt_one_of_maximalIdeal_eq_span_of_dvd hϖ (dvd_mul_right ϖ X),
      v.map_lt_one_of_maximalIdeal_eq_span_of_dvd hϖ (dvd_zero ϖ)⟩, X,
    Point.xCoord_some hF, by rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]⟩

/-- *At $`I_0^*` over a Henselian valuation ring, $`[E(F) : E_0(F)]` is one more than the number of
roots of the residue cubic.* Here {lean}`ϖ` generates the maximal ideal of the valuation ring,
Tate's algorithm stops at $`I_0^*` on the integral model, and $`a_2 = \varpi A_2`,
$`a_4 = \varpi^2 A_4`, $`a_6 = \varpi^3 A_6`, so that the residue cubic is
$`T^3 + A_2 T^2 + A_4 T + A_6` over the residue field. Since the residue cubic has nonzero
discriminant, the index is $`1`, $`2` or $`4`. When {lean}`F` is complete for a discrete valuation
with perfect residue field and the equation is minimal, this is the local index $`c_v` that Tate's
algorithm reports at $`I_0^*`. -/
theorem index_nonsingularReduction_eq_of_isTateTerminal_IStar_zero
    [HenselianLocalRing v.valuationSubring] {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆) :
    (W.nonsingularReduction v).index = 1 + Nat.card {t : ResidueField v.valuationSubring |
      t ^ 3 + residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0} := by
  classical
  set S := {t : ResidueField v.valuationSubring |
    t ^ 3 + residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ = 0}
  have hϖ0 : ϖ ≠ 0 :=
    (prime_and_dvd_and_not_dvd_discr_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆).1.ne_zero
  -- the residue of `x / ϖ` at a point with singular reduction
  choose X hX hroot using fun (P : W.Point) (hP : P ∉ W.nonsingularReduction v) ↦
    exists_xCoord_eq_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆ hP
  let g (P : W.Point) : Option S :=
    if hP : P ∈ W.nonsingularReduction v then none else some ⟨residue _ (X P hP), hroot P hP⟩
  -- two points lie in the same coset of `E₀(F)` exactly when they have the same value of `g`
  have key (P Q : W.Point) : g P = g Q ↔ -P + Q ∈ W.nonsingularReduction v := by
    by_cases hP : P ∈ W.nonsingularReduction v <;> by_cases hQ : Q ∈ W.nonsingularReduction v
    · simp only [g, hP, hQ, dite_true, true_iff]
      exact add_mem (neg_mem hP) hQ
    · simp only [g, hP, hQ, dite_true, dite_false, reduceCtorEq, false_iff]
      exact fun hPQ ↦ hQ (by simpa using add_mem hP hPQ)
    · simp only [g, hP, hQ, dite_true, dite_false, reduceCtorEq, false_iff]
      exact fun hPQ ↦ hP (by simpa using neg_mem (sub_mem hPQ hQ))
    · simp only [g, hP, hQ, dite_false, Option.some.injEq, Subtype.mk.injEq]
      rw [add_mem_nonsingularReduction_iff_of_isTateTerminal_IStar_zero v hϖ h
        ((neg_mem_iff (H := W.nonsingularReduction v)).not.2 hP) hQ
        (by rw [Point.xCoord_neg]; exact hX P hP) (hX Q hQ)]
  -- so `g` induces a bijection from `W(F) ⧸ E₀(F)` onto `Option S`
  let ĝ : W.Point ⧸ W.nonsingularReduction v → Option S :=
    Quotient.lift g fun P Q hPQ ↦ (key P Q).2 (QuotientAddGroup.leftRel_apply.1 hPQ)
  have hĝ : Function.Bijective ĝ := by
    refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_⟩
    · induction a using QuotientAddGroup.induction_on
      induction b using QuotientAddGroup.induction_on
      exact QuotientAddGroup.eq.2 ((key _ _).1 hab)
    · rcases s with _ | ⟨t, ht⟩
      · refine ⟨(0 : W.Point), ?_⟩
        simp only [ĝ, g, QuotientAddGroup.mk, Quotient.lift_mk, zero_mem, dite_true]
      · obtain ⟨P, hP, Y, hY, rfl⟩ :=
          exists_notMem_nonsingularReduction_of_isTateTerminal_IStar_zero v hϖ h h₂ h₄ h₆ ht
        refine ⟨P, ?_⟩
        simp only [ĝ, g, QuotientAddGroup.mk, Quotient.lift_mk, hP, dite_false, Option.some.injEq,
          Subtype.mk.injEq]
        exact congrArg _ (mul_left_cancel₀ hϖ0 (Subtype.val_injective ((hX P hP).symm.trans hY)))
  -- `S` is finite, being the set of roots of a nonzero polynomial
  have : Finite S := by
    refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot
      (Cubic.ne_zero_of_a_ne_zero (P := Cubic.mk 1 (residue _ A₂) (residue _ A₄) (residue _ A₆))
        one_ne_zero)).subset fun t ht ↦ ?_)
    simpa [S, Cubic.toPoly] using ht
  rw [AddSubgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective ĝ hĝ), Finite.card_option,
    add_comm]

end Affine

end WeierstrassCurve

end
