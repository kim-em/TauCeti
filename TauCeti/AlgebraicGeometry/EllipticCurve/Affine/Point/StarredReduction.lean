/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SingularReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
-- Proof-only: the maximal ideal of a local ring with principal maximal ideal.
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import scripts.DocRoles

set_option doc.verso true

/-!
# Points with singular reduction at the symbols $`I_0^*`, $`IV^*` and $`II^*`

Let $`v` be a valuation on a field $`F`, with valuation ring $`O`, maximal ideal
$`\mathfrak{m} = (\varpi)` and residue field $`k`, and let $`W` be a Weierstrass curve over $`F`
with an integral model $`W_O` over $`O`. The points with nonsingular reduction form the subgroup
$`E_0(F)` of $`W(F)` ({name}`WeierstrassCurve.Affine.nonsingularReduction`). When $`F` is complete
for a discrete valuation with perfect residue field and the equation is minimal, the index
$`[E(F) : E_0(F)]` is the local index $`c_v` that Tate's algorithm computes (Silverman, _Advanced
Topics_, IV.9, Table 4.1). This file shows that $`E_0(F) = W(F)`, so that the index is one, at three
of the symbols that Tate's algorithm reaches from the normal form $`\varpi \mid a_1, a_2`,
$`\varpi^2 \mid a_3, a_4`, $`\varpi^3 \mid a_6` of its Step 6:

* at $`I_0^*`, when the residue cubic $`T^3 + (a_2/\varpi) T^2 + (a_4/\varpi^2) T + a_6/\varpi^3`
  has no root in $`k`;
* at $`IV^*`, when the residue quadratic $`T^2 + (a_3/\varpi^2) T - a_6/\varpi^4` has no root in
  $`k`;
* at $`II^*`, always.

These are the cases in which Table 4.1 reports $`c_v = 1` at these symbols. In general Tate's
algorithm reports $`c_v = 1 + \#\{\text{roots of the cubic in } k\}` at $`I_0^*` and $`c_v = 3` at
$`IV^*` when the quadratic has a root in $`k`.

The reduction of $`W_O` is singular at the origin, so a point with singular reduction is an integral
solution $`(x, y)` with $`x, y \in \mathfrak{m}`
({name}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_forall_mem_maximalIdeal_not_equation`).
Comparing powers of $`\varpi` in the Weierstrass equation rules such solutions out. At $`I_0^*`,
writing $`x = \varpi X` and $`y = \varpi Y`, the equation divided by $`\varpi^2` forces
$`\varpi \mid Y`, and then divided by $`\varpi^3` forces $`X` to reduce to a root of the residue
cubic. From the normal form of Step 8, where $`\varpi \mid a_1`, $`\varpi^2 \mid a_2, a_3`,
$`\varpi^3 \mid a_4` and $`\varpi^4 \mid a_6`, the same comparison gives $`x, y \in \mathfrak{m}^2`,
and $`y / \varpi^2` reduces to a root of the residue quadratic. At $`II^*` that quadratic is $`T^2`,
so $`y \in \mathfrak{m}^3`, and the equation then forces $`\varpi^6 \mid a_6`, which the stopping
test for $`II^*` excludes.

## Main results

* {forward}`WeierstrassCurve.sq_dvd_and_dvd_cubic_of_equation`: over a domain with a prime
  $`\varpi`, on the normal form of Step 6 of Tate's algorithm, a solution $`(\varpi X, y)` has
  $`\varpi^2 \mid y`, and $`X` is a root of the residue cubic modulo $`\varpi`.
* {forward}`WeierstrassCurve.pow_six_dvd_a₆_of_equation`: over a domain with a prime $`\varpi`, a
  solution with both coordinates divisible by $`\varpi` on the normal form of Step 10 of Tate's
  algorithm gives $`\varpi^6 \mid a_6`. On the normal form of Step 8 such a solution gives a root of
  the residue quadratic modulo $`\varpi` ({forward}`WeierstrassCurve.exists_eq_sq_mul_of_equation`),
  and on the normal form of Tate's algorithm at $`III^*` it has $`\varpi^2 \mid x` and
  $`\varpi^3 \mid y` ({forward}`WeierstrassCurve.sq_dvd_and_pow_three_dvd_of_equation`).
* {forward}`WeierstrassCurve.dvd_quadratic_of_equation_odd`: on the normal form of an odd stage $`k`
  of the $`I_n^*` subprocedure of Step 7, a solution $`(\varpi^{k+2} X, \varpi^{k+2} Y)` makes $`Y`
  a root of the residue quadratic modulo $`\varpi`.
  {forward}`WeierstrassCurve.dvd_quadratic_of_equation_even` is the analogue at an even stage, where
  $`X` is a root of the residue quadratic modulo $`\varpi`.
* {forward}`WeierstrassCurve.dvd_and_dvd_add_of_equation`,
  {forward}`WeierstrassCurve.dvd_of_equation_sq_mul`,
  {forward}`WeierstrassCurve.dvd_and_dvd_of_equation_pow` and
  {forward}`WeierstrassCurve.pow_dvd_and_pow_dvd_of_equation`: coordinate divisibility on the
  normal forms of the $`I_n^*` subprocedure over a domain with a prime uniformiser.
* {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_isTateTerminal`: at an additive
  symbol, if no integral solution has both coordinates divisible by $`\varpi`, then
  $`E_0(F) = W(F)`.
* {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_isTateTerminal_IStar_zero`: at
  $`I_0^*`, if the residue cubic has no root in $`k`, then $`E_0(F) = W(F)`.
* {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_isTateTerminal_IVStar`: at
  $`IV^*`, if the residue quadratic has no root in $`k`, then $`E_0(F) = W(F)`.
* {forward}`WeierstrassCurve.Affine.nonsingularReduction_eq_top_of_isTateTerminal_IIStar`: at
  $`II^*`, $`E_0(F) = W(F)`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VII.6.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, IV.9.
* J. Tate, _Algorithm for determining the type of a singular fibre in an elliptic pencil_, in
  _Modular Functions of One Variable IV_, LNM 476 (1975), 33–52.
-/

public section

open IsLocalRing
open TauCeti.IsLocalRing (mem_maximalIdeal_iff_dvd)

namespace WeierstrassCurve

/-! ### Solutions with coordinates divisible by $`\varpi` -/

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve R) {ϖ : R}

section IStarPointDivisibility

variable {π : R}

/-- On the normal form $`\pi \mid a_1`, $`a_2 = \pi A_2`, $`\pi^2 \mid a_3`, $`\pi^3 \mid a_4`,
$`\pi^4 \mid a_6` of Step 7 of Tate's algorithm, a solution $`(\pi X, \pi Y)` with $`\pi \nmid X`
has $`\pi \mid Y` and $`X \equiv -A_2` modulo {lean}`π`: the residue of {lean}`X` is the simple root
of the residue cubic $`T^2 (T + A_2)`. -/
theorem dvd_and_dvd_add_of_equation (hπ : Prime π) (h₁ : π ∣ W.a₁) {A₂ : R}
    (h₂ : W.a₂ = π * A₂) (h₃ : π ^ 2 ∣ W.a₃) (h₄ : π ^ 3 ∣ W.a₄) (h₆ : π ^ 4 ∣ W.a₆) {X Y : R}
    (hX : ¬ π ∣ X) (h : W.toAffine.Equation (π * X) (π * Y)) : π ∣ Y ∧ π ∣ X + A₂ := by
  obtain ⟨α₁, hα₁⟩ := h₁
  obtain ⟨α₃, hα₃⟩ := h₃
  obtain ⟨α₄, hα₄⟩ := h₄
  obtain ⟨α₆, hα₆⟩ := h₆
  rw [Affine.equation_iff, hα₁, h₂, hα₃, hα₄, hα₆] at h
  -- the equation divided by `π²` gives `π ∣ Y²`
  obtain ⟨Y, rfl⟩ : π ∣ Y := hπ.dvd_of_dvd_pow (n := 2)
    ⟨X ^ 3 + A₂ * X ^ 2 + π * α₄ * X + π * α₆ - α₁ * X * Y - α₃ * Y,
      mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (by linear_combination h)⟩
  -- then the equation divided by `π³` gives `π ∣ X² (X + A₂)`
  refine ⟨dvd_mul_right π Y, (hπ.dvd_or_dvd (a := X ^ 2) ?_).resolve_left fun h' ↦
    hX (hπ.dvd_of_dvd_pow h')⟩
  exact ⟨Y ^ 2 + α₁ * X * Y + α₃ * Y - α₄ * X - α₆,
    mul_left_cancel₀ (pow_ne_zero 3 hπ.ne_zero) (by linear_combination -h)⟩

/-- If $`\pi^2 \mid a_3`, $`\pi \mid a_4` and $`\pi^3 \mid a_6`, a solution $`(\pi^2 X, \pi Y)` has
$`\pi \mid Y`. -/
theorem dvd_of_equation_sq_mul (hπ : Prime π) (h₃ : π ^ 2 ∣ W.a₃) (h₄ : π ∣ W.a₄)
    (h₆ : π ^ 3 ∣ W.a₆) {X Y : R} (h : W.toAffine.Equation (π ^ 2 * X) (π * Y)) : π ∣ Y := by
  obtain ⟨α₃, hα₃⟩ := h₃
  obtain ⟨α₄, hα₄⟩ := h₄
  obtain ⟨α₆, hα₆⟩ := h₆
  rw [Affine.equation_iff, hα₃, hα₄, hα₆] at h
  exact hπ.dvd_of_dvd_pow (n := 2)
    ⟨π ^ 3 * X ^ 3 + π * W.a₂ * X ^ 2 + α₄ * X + α₆ - W.a₁ * X * Y - α₃ * Y,
      mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (by linear_combination h)⟩

/-- *One stage of the $`I_n^*` subprocedure, on points.* With $`\pi \mid a_1`, $`a_2 = \pi A_2`,
$`\pi \nmid A_2`, and $`\pi^{j+1} \mid a_3`, $`\pi^{j+2} \mid a_4`, $`\pi^{2j+2} \mid a_6` for
$`j = i + 2`, a solution $`(\pi^j X, \pi^j Y)` has $`\pi \mid X` and $`\pi \mid Y`: the equation
divided by $`\pi^{2j}` forces $`\pi \mid Y`, and then divided by $`\pi^{2j+1}` it forces
$`\pi \mid A_2 X^2`. -/
theorem dvd_and_dvd_of_equation_pow (hπ : Prime π) (i : ℕ) (h₁ : π ∣ W.a₁) {A₂ : R}
    (h₂ : W.a₂ = π * A₂) (hA₂ : ¬ π ∣ A₂) (h₃ : π ^ (i + 3) ∣ W.a₃) (h₄ : π ^ (i + 4) ∣ W.a₄)
    (h₆ : π ^ (2 * i + 6) ∣ W.a₆) {X Y : R}
    (h : W.toAffine.Equation (π ^ (i + 2) * X) (π ^ (i + 2) * Y)) : π ∣ X ∧ π ∣ Y := by
  obtain ⟨α₁, hα₁⟩ := h₁
  obtain ⟨α₃, hα₃⟩ := h₃
  obtain ⟨α₄, hα₄⟩ := h₄
  obtain ⟨α₆, hα₆⟩ := h₆
  rw [Affine.equation_iff, hα₁, h₂, hα₃, hα₄, hα₆] at h
  obtain ⟨Y, rfl⟩ : π ∣ Y := hπ.dvd_of_dvd_pow (n := 2)
    ⟨π ^ (i + 1) * X ^ 3 + A₂ * X ^ 2 + π * α₄ * X + π * α₆ - α₁ * X * Y - α₃ * Y,
      mul_left_cancel₀ (pow_ne_zero (2 * i + 4) hπ.ne_zero) (by linear_combination h)⟩
  refine ⟨hπ.dvd_of_dvd_pow (n := 2) ((hπ.dvd_or_dvd (a := A₂) ?_).resolve_left hA₂),
    dvd_mul_right π Y⟩
  exact ⟨Y ^ 2 + α₁ * X * Y + α₃ * Y - π ^ i * X ^ 3 - α₄ * X - α₆,
    mul_left_cancel₀ (pow_ne_zero (2 * i + 5) hπ.ne_zero) (by linear_combination -h)⟩

/-- *The $`I_n^*` subprocedure, on points.* With $`\pi \mid a_1`, $`a_2 = \pi A_2`,
$`\pi \nmid A_2`, $`\pi^{k+2} \mid a_3`, $`\pi^{k+3} \mid a_4` and $`\pi^{2k+4} \mid a_6`, a
solution $`(x, y)` with $`\pi^2 \mid x` and $`\pi^2 \mid y` has $`\pi^{k+2} \mid x` and
$`\pi^{k+2} \mid y`. -/
theorem pow_dvd_and_pow_dvd_of_equation (hπ : Prime π) {k : ℕ} (h₁ : π ∣ W.a₁) {A₂ : R}
    (h₂ : W.a₂ = π * A₂) (hA₂ : ¬ π ∣ A₂) (h₃ : π ^ (k + 2) ∣ W.a₃) (h₄ : π ^ (k + 3) ∣ W.a₄)
    (h₆ : π ^ (2 * k + 4) ∣ W.a₆) {x y : R} (h : W.toAffine.Equation x y) (hx : π ^ 2 ∣ x)
    (hy : π ^ 2 ∣ y) : π ^ (k + 2) ∣ x ∧ π ^ (k + 2) ∣ y := by
  suffices ∀ i ≤ k, π ^ (i + 2) ∣ x ∧ π ^ (i + 2) ∣ y from this k le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨hx, hy⟩
  | succ i ih =>
    obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := ih (by omega)
    obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := W.dvd_and_dvd_of_equation_pow hπ i h₁ h₂ hA₂
      ((pow_dvd_pow π (by omega)).trans h₃) ((pow_dvd_pow π (by omega)).trans h₄)
      ((pow_dvd_pow π (by omega)).trans h₆) h
    exact ⟨⟨X, by ring⟩, ⟨Y, by ring⟩⟩

end IStarPointDivisibility

/-- *On the normal form of Step 6 of Tate's algorithm, a solution $`(\varpi X, y)` has
$`\varpi^2 \mid y`, and {lean}`X` is a root of the residue cubic modulo {lean}`ϖ`.* Over a domain
with a prime {lean}`ϖ`, suppose that $`\varpi \mid a_1`, $`\varpi^2 \mid a_3`, $`a_2 = \varpi A_2`,
$`a_4 = \varpi^2 A_4` and $`a_6 = \varpi^3 A_6`; the residue cubic is
$`T^3 + A_2 T^2 + A_4 T + A_6`. -/
theorem sq_dvd_and_dvd_cubic_of_equation (hϖ : Prime ϖ) (h₁ : ϖ ∣ W.a₁) {A₂ A₄ A₆ : R}
    (h₂ : W.a₂ = ϖ * A₂) (h₃ : ϖ ^ 2 ∣ W.a₃) (h₄ : W.a₄ = ϖ ^ 2 * A₄) (h₆ : W.a₆ = ϖ ^ 3 * A₆)
    {X y : R} (h : W.toAffine.Equation (ϖ * X) y) :
    ϖ ^ 2 ∣ y ∧ ϖ ∣ X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ := by
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₃, hA₃⟩ := h₃
  rw [Affine.equation_iff, hA₁, h₂, hA₃, h₄, h₆] at h
  -- `y² ≡ 0` modulo `ϖ`
  obtain ⟨Y, rfl⟩ : ϖ ∣ y := hϖ.dvd_of_dvd_pow (n := 2)
    ⟨ϖ ^ 2 * X ^ 3 + ϖ ^ 2 * A₂ * X ^ 2 + ϖ ^ 2 * A₄ * X + ϖ ^ 2 * A₆ - ϖ * A₁ * X * y -
      ϖ * A₃ * y, by linear_combination h⟩
  -- `ϖ² Y² ≡ 0` modulo `ϖ³`
  obtain ⟨Y, rfl⟩ : ϖ ∣ Y := hϖ.dvd_of_dvd_pow (n := 2) <|
    (mul_dvd_mul_iff_left (pow_ne_zero 2 hϖ.ne_zero)).mp
      ⟨X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ - A₁ * X * Y - A₃ * Y, by linear_combination h⟩
  -- `ϖ³ (X³ + A₂ X² + A₄ X + A₆) ≡ 0` modulo `ϖ⁴`
  exact ⟨⟨Y, by ring⟩, (mul_dvd_mul_iff_left (pow_ne_zero 3 hϖ.ne_zero)).mp
    ⟨Y ^ 2 + A₁ * X * Y + A₃ * Y, by linear_combination -h⟩⟩

/-- *On the normal form of an odd stage of the $`I_n^*` subprocedure of Step 7 of Tate's algorithm,
a solution $`(\varpi^{k+2} X, \varpi^{k+2} Y)` makes {lean}`Y` a root of the residue quadratic
modulo {lean}`ϖ`.* Over a domain with $`\varpi \ne 0`, suppose that $`\varpi \mid a_1`,
$`\varpi \mid a_2`, $`a_3 = \varpi^{k+2} A_3`, $`\varpi^{k+3} \mid a_4` and
$`a_6 = \varpi^{2k+4} A_6`. Then $`\varpi \mid Y^2 + A_3 Y - A_6`. At $`k = 0` this covers the
normal form of Step 8. -/
theorem dvd_quadratic_of_equation_odd (hϖ : ϖ ≠ 0) {k : ℕ} (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ∣ W.a₂)
    {A₃ A₆ : R} (h₃ : W.a₃ = ϖ ^ (k + 2) * A₃) (h₄ : ϖ ^ (k + 3) ∣ W.a₄)
    (h₆ : W.a₆ = ϖ ^ (2 * k + 4) * A₆) {X Y : R}
    (h : W.toAffine.Equation (ϖ ^ (k + 2) * X) (ϖ ^ (k + 2) * Y)) :
    ϖ ∣ Y ^ 2 + A₃ * Y - A₆ := by
  obtain ⟨α₁, hα₁⟩ := h₁
  obtain ⟨α₂, hα₂⟩ := h₂
  obtain ⟨α₄, hα₄⟩ := h₄
  rw [Affine.equation_iff, hα₁, hα₂, h₃, hα₄, h₆] at h
  -- `ϖ^(2k+4) (Y² + A₃ Y − A₆) ≡ 0` modulo `ϖ^(2k+5)`
  exact ⟨ϖ ^ (k + 1) * X ^ 3 + α₂ * X ^ 2 + α₄ * X - α₁ * X * Y,
    mul_left_cancel₀ (pow_ne_zero (2 * k + 4) hϖ) (by linear_combination h)⟩

/-- *On the normal form of an even stage of the $`I_n^*` subprocedure of Step 7 of Tate's algorithm,
a solution $`(\varpi^{k+2} X, \varpi^{k+2} Y)` makes {lean}`X` a root of the residue quadratic
modulo {lean}`ϖ`.* Over a domain with a prime {lean}`ϖ`, suppose that $`\varpi \mid a_1`,
$`a_2 = \varpi A_2`, $`\varpi^{k+3} \mid a_3`, $`a_4 = \varpi^{k+3} A_4` and
$`a_6 = \varpi^{2k+5} A_6`. Then $`\varpi \mid A_2 X^2 + A_4 X + A_6`. -/
theorem dvd_quadratic_of_equation_even (hϖ : Prime ϖ) {k : ℕ} (h₁ : ϖ ∣ W.a₁)
    {A₂ A₄ A₆ : R} (h₂ : W.a₂ = ϖ * A₂) (h₃ : ϖ ^ (k + 3) ∣ W.a₃)
    (h₄ : W.a₄ = ϖ ^ (k + 3) * A₄) (h₆ : W.a₆ = ϖ ^ (2 * k + 5) * A₆) {X Y : R}
    (h : W.toAffine.Equation (ϖ ^ (k + 2) * X) (ϖ ^ (k + 2) * Y)) :
    ϖ ∣ A₂ * X ^ 2 + A₄ * X + A₆ := by
  obtain ⟨α₁, hα₁⟩ := h₁
  obtain ⟨α₃, hα₃⟩ := h₃
  rw [Affine.equation_iff, hα₁, h₂, hα₃, h₄, h₆] at h
  -- the equation divided by `ϖ^(2k+4)` gives `ϖ ∣ Y²`
  obtain ⟨Y, rfl⟩ : ϖ ∣ Y := hϖ.dvd_of_dvd_pow (n := 2)
    ⟨ϖ ^ (k + 1) * X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ - α₁ * X * Y - α₃ * Y,
      mul_left_cancel₀ (pow_ne_zero (2 * k + 4) hϖ.ne_zero) (by linear_combination h)⟩
  -- then the equation divided by `ϖ^(2k+5)` gives `ϖ ∣ A₂ X² + A₄ X + A₆`
  exact ⟨Y ^ 2 + α₁ * X * Y + α₃ * Y - ϖ ^ k * X ^ 3,
    mul_left_cancel₀ (pow_ne_zero (2 * k + 5) hϖ.ne_zero) (by linear_combination -h)⟩

/-- On the normal form of Tate's algorithm at the symbol $`IV^*`, where $`\varpi \mid a_1`,
$`\varpi^2 \mid a_2`, $`a_3 = \varpi^2 A_3`, $`\varpi^3 \mid a_4` and $`a_6 = \varpi^4 A_6`, a
solution with both coordinates divisible by the prime {lean}`ϖ` is $`(\varpi^2 X, \varpi^2 Y)` with
$`Y^2 + A_3 Y - A_6` divisible by {lean}`ϖ`. -/
theorem exists_eq_sq_mul_of_equation (hϖ : Prime ϖ) (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    {A₃ A₆ : R} (h₃ : W.a₃ = ϖ ^ 2 * A₃) (h₄ : ϖ ^ 3 ∣ W.a₄) (h₆ : W.a₆ = ϖ ^ 4 * A₆) {x y : R}
    (h : W.toAffine.Equation x y) (hx : ϖ ∣ x) (hy : ϖ ∣ y) :
    ∃ X Y, x = ϖ ^ 2 * X ∧ y = ϖ ^ 2 * Y ∧ ϖ ∣ Y ^ 2 + A₃ * Y - A₆ := by
  have hϖ0 := hϖ.ne_zero
  obtain ⟨X, Y, rfl, rfl⟩ : ∃ X Y, x = ϖ ^ 2 * X ∧ y = ϖ ^ 2 * Y := by
    obtain ⟨A₁, hA₁⟩ := h₁
    obtain ⟨A₂, hA₂⟩ := h₂
    obtain ⟨A₄, hA₄⟩ := h₄
    obtain ⟨X, rfl⟩ := hx
    obtain ⟨Y, rfl⟩ := hy
    rw [Affine.equation_iff, hA₁, hA₂, h₃, hA₄, h₆] at h
    -- comparing powers of `ϖ` in the equation gives `ϖ ∣ Y`, then `ϖ ∣ X`
    obtain ⟨Y, rfl⟩ : ϖ ∣ Y := hϖ.dvd_of_dvd_pow (n := 2)
      ⟨X ^ 3 + ϖ * A₂ * X ^ 2 + ϖ * A₄ * X + ϖ * A₆ - A₁ * X * Y - A₃ * Y,
        mul_left_cancel₀ (pow_ne_zero 2 hϖ0) (by linear_combination h)⟩
    obtain ⟨X, rfl⟩ : ϖ ∣ X := hϖ.dvd_of_dvd_pow (n := 3)
      ⟨Y ^ 2 + A₁ * X * Y + A₃ * Y - A₂ * X ^ 2 - A₄ * X - A₆,
        mul_left_cancel₀ (pow_ne_zero 3 hϖ0) (by linear_combination -h)⟩
    exact ⟨X, Y, by ring, by ring⟩
  exact ⟨X, Y, rfl, rfl, W.dvd_quadratic_of_equation_odd hϖ0 (k := 0) h₁
    ((dvd_pow_self ϖ two_ne_zero).trans h₂) h₃ h₄ h₆ h⟩

/-- On the normal form of Tate's algorithm at the symbol $`III^*`, where $`\varpi \mid a_1`,
$`\varpi^2 \mid a_2`, $`\varpi^3 \mid a_3`, $`\varpi^3 \mid a_4` and $`\varpi^5 \mid a_6`, a
solution with both coordinates divisible by the prime {lean}`ϖ` has $`\varpi^2 \mid x` and
$`\varpi^3 \mid y`. -/
theorem sq_dvd_and_pow_three_dvd_of_equation (hϖ : Prime ϖ) (h₁ : ϖ ∣ W.a₁)
    (h₂ : ϖ ^ 2 ∣ W.a₂) (h₃ : ϖ ^ 3 ∣ W.a₃) (h₄ : ϖ ^ 3 ∣ W.a₄) (h₆ : ϖ ^ 5 ∣ W.a₆) {x y : R}
    (h : W.toAffine.Equation x y) (hx : ϖ ∣ x) (hy : ϖ ∣ y) :
    ϖ ^ 2 ∣ x ∧ ϖ ^ 3 ∣ y := by
  obtain ⟨A₃, hA₃⟩ := h₃
  obtain ⟨A₆, hA₆⟩ := h₆
  -- this is the normal form at `IV*` with `ϖ A₃` and `ϖ A₆`, whose residue quadratic is `T²`
  obtain ⟨X, Y, rfl, rfl, hY⟩ := W.exists_eq_sq_mul_of_equation hϖ h₁ h₂
    (A₃ := ϖ * A₃) (A₆ := ϖ * A₆) (by rw [hA₃]; ring) h₄ (by rw [hA₆]; ring) h hx hy
  obtain ⟨Y, rfl⟩ : ϖ ∣ Y := hϖ.dvd_of_dvd_pow (n := 2) <| by
    rw [show Y ^ 2 = Y ^ 2 + ϖ * A₃ * Y - ϖ * A₆ - ϖ * (A₃ * Y - A₆) by ring]
    exact dvd_sub hY (dvd_mul_right _ _)
  exact ⟨dvd_mul_right _ _, ⟨Y, by ring⟩⟩

/-- *On the normal form of Step 10 of Tate's algorithm, a solution divisible by {lean}`ϖ` forces
$`\varpi^6 \mid a_6`.* Over a domain with a prime {lean}`ϖ`, suppose that $`\varpi \mid a_1`,
$`\varpi^2 \mid a_2`, $`\varpi^3 \mid a_3`, $`\varpi^4 \mid a_4` and $`\varpi^5 \mid a_6`. If
$`(x, y)` is a solution with $`\varpi \mid x` and $`\varpi \mid y`, then $`\varpi^6 \mid a_6`. The
stopping test for $`II^*` asks for $`\varpi^6 \nmid a_6`, so there such a solution does not exist.
-/
theorem pow_six_dvd_a₆_of_equation (hϖ : Prime ϖ) (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    (h₃ : ϖ ^ 3 ∣ W.a₃) (h₄ : ϖ ^ 4 ∣ W.a₄) (h₆ : ϖ ^ 5 ∣ W.a₆) {x y : R}
    (h : W.toAffine.Equation x y) (hx : ϖ ∣ x) (hy : ϖ ∣ y) : ϖ ^ 6 ∣ W.a₆ := by
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := W.sq_dvd_and_pow_three_dvd_of_equation hϖ h₁ h₂ h₃
    ((pow_dvd_pow ϖ (by norm_num)).trans h₄) h₆ h hx hy
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  obtain ⟨A₃, hA₃⟩ := h₃
  obtain ⟨A₄, hA₄⟩ := h₄
  obtain ⟨A₆, hA₆⟩ := h₆
  rw [Affine.equation_iff, hA₁, hA₂, hA₃, hA₄, hA₆] at h
  -- `ϖ⁵ A₆ ≡ 0` modulo `ϖ⁶`
  have hA : ϖ ^ 5 * ϖ ∣ ϖ ^ 5 * A₆ :=
    ⟨Y ^ 2 + A₁ * X * Y + A₃ * Y - X ^ 3 - A₂ * X ^ 2 - A₄ * X, by linear_combination -h⟩
  rw [hA₆, pow_succ]
  exact mul_dvd_mul_left _ ((mul_dvd_mul_iff_left (pow_ne_zero 5 hϖ.ne_zero)).mp hA)

end Domain

/-! ### Every point has nonsingular reduction -/

namespace Affine

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]

/-- If Tate's algorithm stops at an additive symbol on the integral model with a generator {lean}`ϖ`
of the maximal ideal, and no integral solution has both coordinates divisible by {lean}`ϖ`, then
every point has nonsingular reduction. The stopping test forces $`\varpi \ne 0`, so {lean}`ϖ` is
prime, which the hypothesis on solutions may use. -/
theorem nonsingularReduction_eq_top_of_isTateTerminal {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    {s : TauCeti.ReductionSymbol} (hs : (integralModel v.valuationSubring W).IsTateTerminal ϖ s)
    (hsI : ∀ n, s ≠ .I n)
    (h : Prime ϖ → ∀ x y : v.valuationSubring, ϖ ∣ x → ϖ ∣ y →
      ¬ (integralModel v.valuationSubring W).toAffine.Equation x y) :
    W.nonsingularReduction v = ⊤ := by
  obtain ⟨-, h₃, h₄, h₆⟩ := hs.dvd_b₂_and_dvd_a₃_and_dvd_a₄_and_dvd_a₆ hsI
  have hp : Prime ϖ := (Ideal.span_singleton_prime (hs.ne_zero (hsI 0))).mp
    (hϖ ▸ (maximalIdeal.isMaximal _).isPrime)
  exact nonsingularReduction_eq_top_of_forall_mem_maximalIdeal_not_equation v
    ((mem_maximalIdeal_iff_dvd hϖ).2 h₃) ((mem_maximalIdeal_iff_dvd hϖ).2 h₄)
    ((mem_maximalIdeal_iff_dvd hϖ).2 h₆) fun x y hx hy ↦
      h hp x y ((mem_maximalIdeal_iff_dvd hϖ).1 hx) ((mem_maximalIdeal_iff_dvd hϖ).1 hy)

/-- *At the symbol $`I_0^*` with no rational root of the residue cubic, every point has nonsingular
reduction*: $`E_0(F) = W(F)`. Here {lean}`ϖ` generates the maximal ideal, Tate's algorithm stops at
$`I_0^*` on the integral model, and with $`a_2 = \varpi A_2`, $`a_4 = \varpi^2 A_4` and
$`a_6 = \varpi^3 A_6` the residue cubic $`T^3 + A_2 T^2 + A_4 T + A_6` has no root in the residue
field. -/
theorem nonsingularReduction_eq_top_of_isTateTerminal_IStar_zero {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ (.IStar 0))
    {A₂ A₄ A₆ : v.valuationSubring} (h₂ : (integralModel v.valuationSubring W).a₂ = ϖ * A₂)
    (h₄ : (integralModel v.valuationSubring W).a₄ = ϖ ^ 2 * A₄)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 3 * A₆)
    (hroot : ∀ t : ResidueField v.valuationSubring,
      t ^ 3 + residue _ A₂ * t ^ 2 + residue _ A₄ * t + residue _ A₆ ≠ 0) :
    W.nonsingularReduction v = ⊤ := by
  obtain ⟨h₁, -, h₃, -, -, _⟩ := isTateTerminal_IStar_zero.1 h
  refine nonsingularReduction_eq_top_of_isTateTerminal v hϖ h (by simp)
    fun hp x y hx _ hE ↦ ?_
  obtain ⟨t, rfl⟩ := hx
  have ht := (sq_dvd_and_dvd_cubic_of_equation _ hp h₁ h₂ h₃ h₄ h₆ hE).2
  have ht' : _ ∈ maximalIdeal v.valuationSubring := hϖ ▸ Ideal.mem_span_singleton.mpr ht
  exact hroot (residue _ t) (by simpa using (residue_eq_zero_iff _).mpr ht')

/-- *At the symbol $`IV^*` with no rational root of the residue quadratic, every point has
nonsingular reduction*: $`E_0(F) = W(F)`. Here {lean}`ϖ` generates the maximal ideal, Tate's
algorithm stops at $`IV^*` on the integral model, and with $`a_3 = \varpi^2 A_3` and
$`a_6 = \varpi^4 A_6` the residue quadratic $`T^2 + A_3 T - A_6` has no root in the residue field.
-/
theorem nonsingularReduction_eq_top_of_isTateTerminal_IVStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IVStar)
    {A₃ A₆ : v.valuationSubring} (h₃ : (integralModel v.valuationSubring W).a₃ = ϖ ^ 2 * A₃)
    (h₆ : (integralModel v.valuationSubring W).a₆ = ϖ ^ 4 * A₆)
    (hroot : ∀ t : ResidueField v.valuationSubring,
      t ^ 2 + residue _ A₃ * t - residue _ A₆ ≠ 0) :
    W.nonsingularReduction v = ⊤ := by
  obtain ⟨h₁, h₂, -, h₄, -, _⟩ := isTateTerminal_IVStar.1 h
  refine nonsingularReduction_eq_top_of_isTateTerminal v hϖ h (by simp)
    fun hp x y hx hy hE ↦ ?_
  obtain ⟨-, t, -, -, ht⟩ := exists_eq_sq_mul_of_equation _ hp h₁ h₂ h₃ h₄ h₆ hE hx hy
  have ht' : _ ∈ maximalIdeal v.valuationSubring := hϖ ▸ Ideal.mem_span_singleton.mpr ht
  exact hroot (residue _ t) (by simpa using (residue_eq_zero_iff _).mpr ht')

/-- *At the symbol $`II^*`, every point has nonsingular reduction*: $`E_0(F) = W(F)`. Here {lean}`ϖ`
generates the maximal ideal and Tate's algorithm stops at $`II^*` on the integral model. -/
theorem nonsingularReduction_eq_top_of_isTateTerminal_IIStar {ϖ : v.valuationSubring}
    (hϖ : maximalIdeal v.valuationSubring = Ideal.span {ϖ})
    (h : (integralModel v.valuationSubring W).IsTateTerminal ϖ .IIStar) :
    W.nonsingularReduction v = ⊤ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆, h₆'⟩ := isTateTerminal_IIStar.1 h
  exact nonsingularReduction_eq_top_of_isTateTerminal v hϖ h (by simp)
    fun hp x y hx hy hE ↦ h₆' (pow_six_dvd_a₆_of_equation _ hp h₁ h₂ h₃ h₄ h₆ hE hx hy)

end Affine

end WeierstrassCurve

end
