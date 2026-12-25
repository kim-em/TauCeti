/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import TauCeti.Algebra.QuadraticDiscriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduced binary quadratic forms

An integral binary quadratic form $`a x^2 + b x y + c y^2` is *reduced* when $`|b| \le a \le c`, and
$`0 \le b` whenever $`|b| = a` or $`a = c` (Cohen, Definition 5.3.2). Every positive-definite form
is $`\operatorname{SL}_2(\mathbb{Z})`-equivalent to exactly one reduced form, the boundary
conditions being what removes the double count on the edges of the fundamental domain. This file
defines the predicate and, for $`D \ne 0`, the finite set of reduced forms of discriminant $`-D`: a
reduced form of discriminant $`-D < 0` has $`|b| \le a \le \sqrt{D / 3}` and $`c \le D / 3`, so the
set is a filter of an explicit box and is decidable. Weighted, it counts the Hurwitz class number
{name (scope := "TauCeti.NumberTheory.HurwitzClassNumber")}`TauCeti.hurwitzClassNumber`.

## Main definitions

* {forward_lean}`TauCeti.IsReducedForm f`: the form $`f = a x^2 + b x y + c y^2` is reduced.
* {forward_lean}`TauCeti.reducedForms D`: for $`D \ne 0`, the finite set of reduced forms of
  discriminant $`-D`.

## Main results

* {forward}`TauCeti.mem_reducedForms`: for $`D \ne 0`,
  {forward_lean (ns := TauCeti.IsReducedForm)}`f ∈ reducedForms D` exactly when
  $`\operatorname{disc}(f) = -D` and $`f` is reduced, so the box the definition searches is no
  restriction.
* {forward}`TauCeti.a_pos_of_mem_reducedForms`, {forward}`TauCeti.mk_neg_mem_reducedForms`: a
  reduced form of discriminant $`-D` has $`0 < a`, and $`\langle a, -b, c\rangle` is reduced along
  with $`\langle a, b, c\rangle` when $`|b| < a < c`.
* {forward}`TauCeti.reducedForms_eq_empty_of_mod_four_eq_one_or_two`: there are no reduced forms of
  discriminant $`-D` when $`D \equiv 1, 2 (\operatorname{mod}(4))`, since a discriminant
  $`b^2 - 4 a c` is $`0` or $`1` modulo $`4` ({name}`Int.discrim_emod_four`).
* {forward}`TauCeti.IsReducedForm.c_le_eval`: a reduced form takes no value below $`c` at $`(x, y)`
  with $`y \ne 0`.
* {forward}`TauCeti.IsReducedForm.three_mul_a_sq_le_neg_discrim` and
  {forward}`TauCeti.IsReducedForm.neg_discrim_le_four_mul_c_sq`: the coefficients of a reduced form
  of discriminant $`-D` satisfy $`3 a^2 \le D \le 4 c^2`.
* {forward}`TauCeti.IsReducedForm.sqrt_div_two_le_c`: the real form $`\sqrt{D} / 2 \le c` of the
  last bound.

## Implementation notes

The definitions are exposed, so that the kernel can evaluate
{forward_lean (ns := TauCeti.IsReducedForm)}`reducedForms D`, as {name}`decide` does for the values
of {name (scope := "TauCeti.NumberTheory.HurwitzClassNumber")}`TauCeti.hurwitzClassNumber`.

## References

* H. Cohen, _A Course in Computational Algebraic Number Theory_, GTM 138, §5.3.
-/

@[expose] public section

open Finset

namespace TauCeti

/-- The integral binary quadratic form $`f = a x^2 + b x y + c y^2` is *reduced*:
$`|b| \le a \le c`, and $`0 \le b` whenever $`|b| = a` or $`a = c` (Cohen, Definition 5.3.2).

For a positive-definite form this picks exactly one representative of each
$`\operatorname{SL}_2(\mathbb{Z})`-class: the inequalities place the root
$`\tau = (-b + i \sqrt{4 a c - b^2}) / (2 a)` of $`a \tau^2 + b \tau + c` in
{name (scope := "Mathlib.NumberTheory.Modular")}`ModularGroup.fd`, and the sign condition chooses
one of each pair of boundary points that $`\operatorname{SL}_2(\mathbb{Z})` identifies. Definiteness
is not part of the predicate ({lean}`IsReducedForm ⟨0, 0, 1⟩` holds), but a reduced form with
{lean}`f.discrim < 0` has {lean}`0 < f.a` ({name}`pos_of_nonneg_of_discrim_lt_zero`). -/
def IsReducedForm (f : BinaryQuadraticForm ℤ) : Prop :=
  |f.b| ≤ f.a ∧ f.a ≤ f.c ∧ (|f.b| = f.a ∨ f.a = f.c → 0 ≤ f.b)
deriving Decidable

/-- The form $`f = a x^2 + b x y + c y^2` is reduced exactly when $`|b| \le a \le c`, and $`0 \le b`
whenever $`|b| = a` or $`a = c`. -/
theorem isReducedForm_iff {f : BinaryQuadraticForm ℤ} :
    IsReducedForm f ↔ |f.b| ≤ f.a ∧ f.a ≤ f.c ∧ (|f.b| = f.a ∨ f.a = f.c → 0 ≤ f.b) :=
  Iff.rfl

/-- Scaling by a positive integer preserves and reflects reducedness: $`r \cdot f` is reduced
exactly when {lean}`f` is. -/
@[simp] theorem isReducedForm_smul_iff {r : ℤ} (hr : 0 < r) {f : BinaryQuadraticForm ℤ} :
    IsReducedForm (r • f) ↔ IsReducedForm f := by
  simp only [isReducedForm_iff, BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b',
    BinaryQuadraticForm.smul_c', smul_eq_mul, abs_mul, abs_of_pos hr, mul_le_mul_iff_right₀ hr,
    mul_right_inj' hr.ne', mul_nonneg_iff_of_pos_left hr]

/-- The reduced forms $`a x^2 + b x y + c y^2` of discriminant $`b^2 - 4 a c = -D`.

The definition searches the box $`1 \le a \le \sqrt{D / 3}`, $`|b| \le \sqrt{D / 3}`,
$`1 \le c \le D / 3` (with {name}`Nat.sqrt`), which makes it a finite, decidable set;
{forward}`mem_reducedForms` shows that for $`D \ne 0` this box loses nothing. For $`D = 0` the box
is empty, so {lean}`reducedForms 0 = ∅`, although every $`c y^2` with $`0 \le c` is a reduced form
of discriminant $`0`. -/
def reducedForms (D : ℕ) : Finset (BinaryQuadraticForm ℤ) :=
  {f ∈ (Icc 1 ((D / 3).sqrt : ℤ) ×ˢ Icc (-(D / 3).sqrt : ℤ) (D / 3).sqrt ×ˢ Icc 1 (D / 3 : ℤ)).map
    BinaryQuadraticForm.equivProd.symm.toEmbedding | f.discrim = -D ∧ IsReducedForm f}

/-- *The reduced forms of discriminant $`-D`*: for $`D \ne 0`, {lean}`f ∈ reducedForms D` exactly
when {lean}`f.discrim = -D` and {lean}`f` is reduced, so the box that {name}`reducedForms` searches
loses nothing. -/
@[simp] theorem mem_reducedForms {D : ℕ} (hD : D ≠ 0) {f : BinaryQuadraticForm ℤ} :
    f ∈ reducedForms D ↔ f.discrim = -D ∧ IsReducedForm f := by
  refine mem_filter.trans <| and_iff_right_of_imp fun h ↦ mem_map_equiv.2 ?_
  obtain ⟨a, b, c⟩ := f
  simp only [BinaryQuadraticForm.discrim_def, isReducedForm_iff, abs_le, Equiv.symm_symm,
    BinaryQuadraticForm.equivProd_apply, mem_product, mem_Icc] at h ⊢
  obtain ⟨hd, ⟨hb₁, hb₂⟩, hac, -⟩ := h
  have ha := pos_of_nonneg_of_discrim_lt_zero (by lia) (hd.trans_lt <| by lia)
  rw [discrim] at hd
  -- `3 a² ≤ 3 a c ≤ 4 a c - b² = D`, as `b² ≤ a² ≤ a c`; so `|b| ≤ a ≤ √(D / 3)` and `c ≤ D / 3`
  have hbb := sq_le_sq' hb₁ hb₂
  have hac' := mul_le_mul_of_nonneg_left hac ha.le
  have hc := le_mul_of_one_le_left (ha.le.trans hac) ha
  lift a to ℕ using ha.le
  have hn : a ≤ (D / 3).sqrt := Nat.le_sqrt.2 <| by lia
  lia

/-- The search box of {lean}`reducedForms 0` is empty. -/
@[simp] theorem reducedForms_zero : reducedForms 0 = ∅ := rfl

/-- A reduced form of discriminant $`-D` has positive first coefficient. -/
theorem a_pos_of_mem_reducedForms {D : ℕ} {f : BinaryQuadraticForm ℤ} (hf : f ∈ reducedForms D) :
    0 < f.a := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp at hf
  obtain ⟨hd, hr⟩ := (mem_reducedForms hD).mp hf
  refine pos_of_nonneg_of_discrim_lt_zero (b := f.b) (c := f.c) ((abs_nonneg _).trans hr.1) ?_
  rw [← BinaryQuadraticForm.discrim_def, hd]
  lia

/-- Changing the sign of the middle coefficient of a reduced form $`\langle a, b, c\rangle` with
$`|b| < a < c` gives a reduced form $`\langle a, -b, c\rangle` of the same discriminant. -/
theorem mk_neg_mem_reducedForms {D : ℕ} {f : BinaryQuadraticForm ℤ} (hf : f ∈ reducedForms D)
    (hba : |f.b| < f.a) (hac : f.a < f.c) : ⟨f.a, -f.b, f.c⟩ ∈ reducedForms D := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp at hf
  obtain ⟨hd, -⟩ := (mem_reducedForms hD).mp hf
  refine (mem_reducedForms hD).mpr ⟨?_, ?_⟩
  · rw [← hd]
    simp [BinaryQuadraticForm.discrim_def, discrim]
  · simp only [isReducedForm_iff, abs_neg]
    exact ⟨hba.le, hac.le, fun h ↦ by lia⟩

/-- There are no reduced forms of discriminant $`-D` when $`D \equiv 1, 2 (\operatorname{mod}(4))`:
a discriminant $`b^2 - 4 a c` is $`0` or $`1` modulo $`4` ({name}`Int.discrim_emod_four`). -/
@[simp]
theorem reducedForms_eq_empty_of_mod_four_eq_one_or_two {D : ℕ} (hD : D % 4 = 1 ∨ D % 4 = 2) :
    reducedForms D = ∅ :=
  filter_eq_empty_iff.mpr fun f _ ⟨_, _⟩ ↦ by
    have := f.discrim_def ▸ Int.discrim_emod_four f.a f.b f.c
    lia

/-- The first coefficient of a reduced form is nonnegative: $`0 \le |b| \le a`. -/
theorem IsReducedForm.a_nonneg {f : BinaryQuadraticForm ℤ} (hf : IsReducedForm f) : 0 ≤ f.a :=
  (abs_nonneg f.b).trans hf.1

/-- The last coefficient of a reduced form is nonnegative: $`0 \le a \le c`. -/
theorem IsReducedForm.c_nonneg {f : BinaryQuadraticForm ℤ} (hf : IsReducedForm f) : 0 ≤ f.c :=
  hf.a_nonneg.trans hf.2.1

/-- *A reduced form takes no value below $`c` off the axis $`y = 0`*: if
$`f = a x^2 + b x y + c y^2` is reduced and $`y \ne 0`, then $`c \le f(x, y)`. -/
theorem IsReducedForm.c_le_eval {f : BinaryQuadraticForm ℤ} (hf : IsReducedForm f) (x : ℤ)
    {y : ℤ} (hy : y ≠ 0) : f.c ≤ f.eval x y := by
  have ha := hf.a_nonneg
  have hc := hf.c_nonneg
  obtain ⟨hba, hac, -⟩ := hf
  have hb : -(|f.b| * (|x| * |y|)) ≤ f.b * x * y := by
    rw [← abs_mul, ← abs_mul, ← mul_assoc]
    exact neg_abs_le _
  have hy1 : 1 ≤ |y| := Int.one_le_abs hy
  have hx0 := abs_nonneg x
  rw [BinaryQuadraticForm.eval_def, ← sq_abs x, ← sq_abs y]
  have hcY : f.c * 1 ≤ f.c * |y| ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc
  rcases lt_trichotomy |x| |y| with h | h | h
  · have h1 : |f.b| * (|x| * |y|) ≤ f.c * (|x| * |y|) :=
      mul_le_mul_of_nonneg_right (hba.trans hac) (mul_nonneg hx0 (by lia))
    have h2 : f.c * 1 ≤ f.c * (|y| * (|y| - |x|)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc
    nlinarith [mul_nonneg ha (sq_nonneg |x|)]
  · rw [h] at hb ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hba) (sq_nonneg |y|)]
  · have h1 : |f.b| * (|x| * |y|) ≤ f.a * (|x| * |y|) :=
      mul_le_mul_of_nonneg_right hba (mul_nonneg hx0 (by lia))
    nlinarith [mul_nonneg (mul_nonneg ha hx0) (sub_nonneg.2 h.le)]

/-- The first coefficient of a reduced form $`f = a x^2 + b x y + c y^2` satisfies
$`3 a^2 \le -\operatorname{disc}(f)`; for discriminant $`-d < 0` this says $`a \le \sqrt{d / 3}`. -/
theorem IsReducedForm.three_mul_a_sq_le_neg_discrim {f : BinaryQuadraticForm ℤ}
    (hf : IsReducedForm f) : 3 * f.a ^ 2 ≤ -f.discrim := by
  obtain ⟨hba, hac, -⟩ := hf
  rw [BinaryQuadraticForm.discrim_def, discrim]
  nlinarith [sq_le_sq' (abs_le.1 hba).1 (abs_le.1 hba).2, abs_nonneg f.b]

/-- *The last coefficient of a reduced form*: if $`f = a x^2 + b x y + c y^2` is reduced, then
$`-\operatorname{disc}(f) \le 4 c^2`; for discriminant $`-d < 0` this says $`c \ge \sqrt{d} / 2`
({forward}`IsReducedForm.sqrt_div_two_le_c`). Equality needs $`b = 0` and $`a = c`; see
{name (scope := "TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced")}`TauCeti.IsReducedForm.neg_discrim_lt_four_mul_c_sq`
for the strict bound of a primitive form. -/
theorem IsReducedForm.neg_discrim_le_four_mul_c_sq {f : BinaryQuadraticForm ℤ}
    (hf : IsReducedForm f) : -f.discrim ≤ 4 * f.c ^ 2 := by
  obtain ⟨hba, hac, -⟩ := hf
  rw [BinaryQuadraticForm.discrim_def, discrim]
  nlinarith [abs_nonneg f.b, sq_nonneg f.b]

/-- For a reduced form {lean}`f` of discriminant $`-d`, $`\sqrt{d} / 2 \le c`: the real form of
{name}`IsReducedForm.neg_discrim_le_four_mul_c_sq`. -/
theorem IsReducedForm.sqrt_div_two_le_c {f : BinaryQuadraticForm ℤ} (hf : IsReducedForm f)
    {d : ℕ} (hd : f.discrim = -d) : √d / 2 ≤ f.c := by
  have h := hf.neg_discrim_le_four_mul_c_sq
  rw [hd, neg_neg] at h
  have hc : (0 : ℝ) ≤ f.c := by exact_mod_cast hf.c_nonneg
  have h' : (d : ℝ) ≤ (2 * f.c) ^ 2 := by
    rw [mul_pow]
    exact_mod_cast (by lia : (d : ℤ) ≤ 2 ^ 2 * f.c ^ 2)
  have := Real.sqrt_le_sqrt h'
  rw [Real.sqrt_sq (by positivity)] at this
  linarith

end TauCeti
