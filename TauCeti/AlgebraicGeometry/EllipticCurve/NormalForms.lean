/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal forms: transport, changes of variables, and elementary consequences

Mathlib's {name}`WeierstrassCurve.IsCharNeTwoNF` asserts $`a_1 = a_3 = 0` and its
{name}`WeierstrassCurve.IsShortNF` asserts $`a_1 = a_2 = a_3 = 0`, and its
{module}`Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms` file proves a great deal from those
hypotheses. This file collects further normal-form identities and transport results.

*Transport.* Both conditions are preserved by {name}`WeierstrassCurve.map` and
{forward_lean (ns := WeierstrassCurve.Affine.Point)}`baseChange` — the coefficients of
{name}`WeierstrassCurve.map` applied to $`W` and $`f` are the images of $`W`'s, so a vanishing
coefficient stays vanishing. That matters as soon as a statement is about a curve over $`\mathbb{Z}`
and a point over $`\mathbb{Q}` (such as the classical Nagell–Lutz theorem): the hypothesis is
natural on the integral model, while the point lives on the base change, and these instances carry
the class silently across the crossing.

*Completing the square.* Over any commutative ring in which $`2` is invertible, the change
{name}`WeierstrassCurve.toCharNeTwoNF` gives explicit formulas for its three remaining coefficients
$`a_2`, $`a_4`, and $`a_6`.

*Changes of variables between normal forms.* When $`2` is a non-zero-divisor, a change of variables
carrying one characteristic-≠-2 normal form to another has $`s = t = 0`. Between short normal forms
it also satisfies $`3 \cdot r = 0`, so $`a_4 \mapsto u^{-4} a_4`, and when $`3` is also a
non-zero-divisor it is a pure scaling $`(x, y) \mapsto (u^2x, u^3y)` acting on $`(a_4, a_6)` by
$`(u^{-4}a_4, u^{-6}a_6)`.

*Split quadratic part.* If $`a_3 = a_4 = 0` and $`T^2 + a_1 T - a_2 = (T - \alpha) (T - \beta)`, the
equation factors as $`(y - \alpha x) (y - \beta x) = x^3 + a_6`. This identity holds over any
commutative ring, with arbitrary $`a_6`, and does not require the roots to be distinct.

*Elementary consequences.* Facts that follow from $`a_1 = a_3 = 0` alone, by unfolding
{name}`WeierstrassCurve.Affine.negY`, with no further machinery: in a characteristic-≠-2 normal form
over a field with $`2 \ne 0`, negation is $`(x, y) \mapsto (x, -y)`, so an affine point is killed by
$`2` if and only if $`y = 0` ({forward}`WeierstrassCurve.Affine.Point.two_nsmul_some_eq_zero_iff`).

## Main results

* {forward}`WeierstrassCurve.isCharNeTwoNF_map` and
  {forward}`WeierstrassCurve.isCharNeTwoNF_baseChange`: $`a_1 = a_3 = 0` is preserved by a ring hom
  and by base change.
* {forward}`WeierstrassCurve.isShortNF_map` and {forward}`WeierstrassCurve.isShortNF_baseChange`:
  the same two instances for short normal form.
* {forward}`WeierstrassCurve.toCharNeTwoNF_a₂`, {forward}`WeierstrassCurve.toCharNeTwoNF_a₄`, and
  {forward}`WeierstrassCurve.toCharNeTwoNF_a₆`: the coefficients after completing the square over
  any commutative ring with {lean}`Invertible 2`.
* {forward}`WeierstrassCurve.VariableChange.s_eq_zero_of_isCharNeTwoNF` and
  {forward}`WeierstrassCurve.VariableChange.t_eq_zero_of_isCharNeTwoNF`: a change of variables
  between characteristic-≠-2 normal forms has $`s = t = 0`.
* {forward}`WeierstrassCurve.VariableChange.three_mul_r_eq_zero_of_isShortNF`,
  {forward}`WeierstrassCurve.VariableChange.r_eq_zero_of_isShortNF`, and
  {forward}`WeierstrassCurve.VariableChange.eq_mk_u_of_isShortNF`: a change of variables between
  short normal forms is a scaling when $`2` and $`3` are non-zero-divisors.
* {forward}`WeierstrassCurve.variableChange_a₄_of_isShortNF` and
  {forward}`WeierstrassCurve.variableChange_a₆_of_isShortNF`: it acts on the coefficients by
  $`(a_4, a_6) \mapsto (u^{-4}a_4, u^{-6}a_6)`.
* {forward}`WeierstrassCurve.Affine.equation_iff_mul`: factor the equation when the quadratic part
  splits and $`a_3 = a_4 = 0`.
* {forward}`WeierstrassCurve.Affine.Point.two_nsmul_some_eq_zero_iff`: in a characteristic-≠-2
  normal form over a field with $`2 \ne 0`, an affine point is killed by $`2` iff $`y = 0`.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-! ### Transport under ring homomorphisms and base change -/

section Transport

variable {S : Type*} [CommRing S]

/-- *Characteristic-≠-2 normal form is preserved by a ring hom.* {lean}`(W.map f).a₁` is
{lean}`f W.a₁`, and a hom sends $`0` to $`0`, so the vanishing survives.

As an {attr}`instance`, this is what lets typeclass search carry {name}`IsCharNeTwoNF` across
{lean}`W.map f`: a caller who has the hypothesis on {lean}`W` and a statement about {lean}`W.map f`
needs no bridging term. -/
instance isCharNeTwoNF_map (f : R →+* S) [W.IsCharNeTwoNF] : (W.map f).IsCharNeTwoNF :=
  ⟨by simp, by simp⟩

/-- *Characteristic-≠-2 normal form is preserved by a base change.* This is
{name}`isCharNeTwoNF_map` at {lean}`algebraMap R S`, stated separately because {name}`baseChange` is
the spelling a caller holds and instance search does not unfold it. -/
instance isCharNeTwoNF_baseChange [Algebra R S] [W.IsCharNeTwoNF] :
    (W.baseChange S).IsCharNeTwoNF :=
  W.isCharNeTwoNF_map (algebraMap R S)

/-- *Short normal form is preserved by a ring hom.* {lean}`(W.map f).a₂` is {lean}`f W.a₂`, and a
hom sends $`0` to $`0`, so the vanishing survives; likewise for {name}`a₁` and {name}`a₃`. As an
instance, it carries {name}`IsShortNF` across {lean}`W.map f` in typeclass search. -/
instance isShortNF_map (f : R →+* S) [W.IsShortNF] : (W.map f).IsShortNF :=
  ⟨by simp, by simp, by simp⟩

/-- *Short normal form is preserved by a base change.* This is {name}`isShortNF_map` at
{lean}`algebraMap R S`, stated separately because {name}`baseChange` is the spelling a caller holds
and instance search does not unfold it. -/
instance isShortNF_baseChange [Algebra R S] [W.IsShortNF] : (W.baseChange S).IsShortNF :=
  W.isShortNF_map (algebraMap R S)

end Transport

/-! ### Coefficients after completing the square -/

section ToCharNeTwoNF

variable [Invertible (2 : R)]

/-- The quadratic coefficient after completing the square. -/
@[simp]
theorem toCharNeTwoNF_a₂ :
    (W.toCharNeTwoNF • W).a₂ = W.a₂ + (⅟2 * W.a₁) ^ 2 := by
  simp only [variableChange_a₂, toCharNeTwoNF, inv_one, Units.val_one, one_pow, one_mul]
  linear_combination -(W.a₁ ^ 2 * ⅟(2 : R)) * mul_invOf_self (2 : R)

/-- The linear coefficient after completing the square. -/
@[simp]
theorem toCharNeTwoNF_a₄ :
    (W.toCharNeTwoNF • W).a₄ = W.a₄ + ⅟2 * W.a₁ * W.a₃ := by
  simp only [variableChange_a₄, toCharNeTwoNF, inv_one, Units.val_one, one_pow, one_mul]
  linear_combination -(W.a₁ * W.a₃ * ⅟(2 : R)) * mul_invOf_self (2 : R)

/-- The constant coefficient after completing the square. -/
@[simp]
theorem toCharNeTwoNF_a₆ :
    (W.toCharNeTwoNF • W).a₆ = W.a₆ + (⅟2 * W.a₃) ^ 2 := by
  simp only [variableChange_a₆, toCharNeTwoNF, inv_one, Units.val_one, one_pow, one_mul]
  linear_combination -(W.a₃ ^ 2 * ⅟(2 : R)) * mul_invOf_self (2 : R)

end ToCharNeTwoNF

/-! ### Changes of variables between normal forms

The coefficients {name}`a₁` and {name}`a₃` of $`C \cdot W` are $`u^{-1} \cdot 2s` and
$`u^{-3} \cdot 2t` when $`W` is in characteristic-≠-2 normal form, so if $`C \cdot W` is as well and
$`2` is a non-zero-divisor then $`s = t = 0`. When both $`W` and $`C \cdot W` are short, {name}`a₂`
is $`u^{-2} \cdot 3r`, so $`3r = 0` and $`a_4 \mapsto u^{-4} a_4`; if $`3` is also a
non-zero-divisor then $`r = 0` and $`C` is the scaling $`(x, y) \mapsto (u^2x, u^3y)`. -/

section CharNeTwoNF

variable (C : VariableChange R) [W.IsCharNeTwoNF] [(C • W).IsCharNeTwoNF]
include W

/-- A change of variables between characteristic-≠-2 normal forms has $`s = 0`, when $`2` is a
non-zero-divisor. -/
lemma VariableChange.s_eq_zero_of_isCharNeTwoNF (h2 : IsRegular (2 : R)) : C.s = 0 := by
  have h := (C • W).a₁_of_isCharNeTwoNF
  rw [variableChange_a₁, W.a₁_of_isCharNeTwoNF, C.u⁻¹.isUnit.mul_right_eq_zero] at h
  exact h2.left (by simp only [mul_zero]; linear_combination h)

/-- A change of variables between characteristic-≠-2 normal forms has $`t = 0`, when $`2` is a
non-zero-divisor. -/
lemma VariableChange.t_eq_zero_of_isCharNeTwoNF (h2 : IsRegular (2 : R)) : C.t = 0 := by
  have h := (C • W).a₃_of_isCharNeTwoNF
  rw [variableChange_a₃, W.a₁_of_isCharNeTwoNF, W.a₃_of_isCharNeTwoNF,
    (C.u⁻¹.isUnit.pow 3).mul_right_eq_zero] at h
  exact h2.left (by simp only [mul_zero]; linear_combination h)

end CharNeTwoNF

section ShortNF

variable (C : VariableChange R) [W.IsShortNF] [(C • W).IsShortNF]
include W

/-- A change of variables between short normal forms has $`3 \cdot r = 0`, when $`2` is a
non-zero-divisor. -/
lemma VariableChange.three_mul_r_eq_zero_of_isShortNF (h2 : IsRegular (2 : R)) :
    3 * C.r = 0 := by
  have h := (C • W).a₂_of_isShortNF
  rw [variableChange_a₂, W.a₁_of_isShortNF, W.a₂_of_isShortNF,
    C.s_eq_zero_of_isCharNeTwoNF W h2, (C.u⁻¹.isUnit.pow 2).mul_right_eq_zero] at h
  simpa using h

/-- A change of variables between short normal forms has $`r = 0`, when $`2` and $`3` are
non-zero-divisors. -/
lemma VariableChange.r_eq_zero_of_isShortNF (h2 : IsRegular (2 : R)) (h3 : IsRegular (3 : R)) :
    C.r = 0 :=
  h3.left (by simpa using C.three_mul_r_eq_zero_of_isShortNF W h2)

/-- *A change of variables between short normal forms is a scaling* $`(x, y) \mapsto (u^2x, u^3y)`,
when $`2` and $`3` are non-zero-divisors. -/
lemma VariableChange.eq_mk_u_of_isShortNF (h2 : IsRegular (2 : R)) (h3 : IsRegular (3 : R)) :
    C = ⟨C.u, 0, 0, 0⟩ := by
  ext
  · rfl
  · exact C.r_eq_zero_of_isShortNF W h2 h3
  · exact C.s_eq_zero_of_isCharNeTwoNF W h2
  · exact C.t_eq_zero_of_isCharNeTwoNF W h2

/-- Between short normal forms, a change of variables scales {name}`a₄` by $`u^{-4}`, when $`2` is a
non-zero-divisor. -/
@[simp]
lemma variableChange_a₄_of_isShortNF (h2 : IsRegular (2 : R)) :
    (C • W).a₄ = C.u⁻¹ ^ 4 * W.a₄ := by
  rw [variableChange_a₄, C.s_eq_zero_of_isCharNeTwoNF W h2, C.t_eq_zero_of_isCharNeTwoNF W h2,
    W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF]
  linear_combination (C.u⁻¹ ^ 4 * C.r : R) * C.three_mul_r_eq_zero_of_isShortNF W h2

/-- Between short normal forms, a change of variables scales {name}`a₆` by $`u^{-6}`, when $`2` and
$`3` are non-zero-divisors. -/
@[simp]
lemma variableChange_a₆_of_isShortNF (h2 : IsRegular (2 : R)) (h3 : IsRegular (3 : R)) :
    (C • W).a₆ = C.u⁻¹ ^ 6 * W.a₆ := by
  rw [variableChange_a₆, C.r_eq_zero_of_isShortNF W h2 h3, C.t_eq_zero_of_isCharNeTwoNF W h2,
    W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF]
  ring

end ShortNF

/-- With $`a_3 = a_4 = 0` and $`T^2 + a_1 T - a_2 = (T - \alpha) (T - \beta)`, the Weierstrass
equation reads $`(y - \alpha x) (y - \beta x) = x^3 + a_6`. The constant coefficient is arbitrary
and the roots may coincide. -/
theorem Affine.equation_iff_mul (W : Affine R) {α β : R} (h₁ : W.a₁ = -(α + β))
    (h₂ : W.a₂ = -(α * β)) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (x y : R) :
    W.Equation x y ↔ (y - α * x) * (y - β * x) = x ^ 3 + W.a₆ := by
  rw [equation_iff, h₁, h₂, h₃, h₄]
  constructor <;> intro h <;> linear_combination h

/-- *In characteristic-≠-2 normal form, an affine point is killed by $`2` iff $`y = 0`.* Negation is
$`(x, y) \mapsto (x, -y)`, so $`2 \cdot (x, y) = 0` reads $`y = -y`, i.e. $`2y = 0`; when
$`2 \ne 0`, this is equivalent to $`y = 0`. -/
theorem Affine.Point.two_nsmul_some_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {W : Affine F} [W.IsCharNeTwoNF] (h2 : (2 : F) ≠ 0)
    {x y : F} (hns : W.Nonsingular x y) :
    2 • Point.some x y hns = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  simp only [true_and, Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]
  rw [← add_eq_zero_iff_eq_neg, ← two_mul, mul_eq_zero, or_iff_right h2]

end WeierstrassCurve
