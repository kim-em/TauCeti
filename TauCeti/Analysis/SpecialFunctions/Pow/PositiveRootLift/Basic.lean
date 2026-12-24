/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The positive root lift of a real tuple

For $`d : \mathbb{N}` and a real tuple $`x : \iota \to \mathbb{R}`, the _positive root lift_
{forward_lean}`TauCeti.positiveRootLift d x` is the tuple of real powers $`x i^{1 / d}`. For
$`d \ne 0` and $`0 \le x i` its coordinate is the unique nonnegative $`d`-th root of $`x i`, and it
is positive when $`x i` is; for $`d = 0` it is the junk value $`1`. The lifts for $`d` and
$`e \cdot d` are coherent: for $`e \ne 0` and $`0 \le x i`, the $`e`-th power of the coordinate of
the lift for $`e \cdot d` is the coordinate of the lift for $`d`. Such coherent choices of roots
turn equations with rational exponents in positive reals into equations with integer exponents, as
for the Nahm equations of a rational matrix.

## Main definitions

* {forward_lean}`TauCeti.positiveRootLift d x`: the tuple of real powers $`x i^{1 / d}`.

## Main results

* {forward}`TauCeti.positiveRootLift_pow`, {forward}`TauCeti.eq_positiveRootLift_iff`: for
  $`d \ne 0` the lift of a nonnegative coordinate is its unique nonnegative $`d`-th root.
* {forward}`TauCeti.positiveRootLift_mul_pow`: for $`e \ne 0` and $`0 \le x i`, the $`e`-th power of
  the coordinate of the lift for $`e \cdot d` is the coordinate of the lift for $`d`.
* {forward}`TauCeti.positiveRootLift_comp`: the lift commutes with reindexing the tuple.
-/

public section

namespace TauCeti

variable {ι κ : Type*}

/-- The _positive root lift_ of a real tuple {lean}`x` with respect to $`d : \mathbb{N}`: the tuple
of real powers {lean}`x i ^ (1 / d)`. For $`d \ne 0` and {lean}`0 ≤ x i` its coordinate is the
unique nonnegative {lean}`d`-th root of {lean}`x i` ({forward}`TauCeti.eq_positiveRootLift_iff`),
positive when {lean}`x i` is; for $`d = 0` it is the junk value $`1`. -/
noncomputable def positiveRootLift (d : ℕ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i ^ (d⁻¹ : ℝ)

theorem positiveRootLift_apply (d : ℕ) (x : ι → ℝ) (i : ι) :
    positiveRootLift d x i = x i ^ (d⁻¹ : ℝ) :=
  (rfl)

variable {d e : ℕ} {x : ι → ℝ} {i : ι}

theorem positiveRootLift_nonneg (hx : 0 ≤ x i) : 0 ≤ positiveRootLift d x i :=
  Real.rpow_nonneg hx _

theorem positiveRootLift_pos (hx : 0 < x i) : 0 < positiveRootLift d x i :=
  Real.rpow_pos_of_pos hx _

/-- For $`d \ne 0`, the {lean}`d`-th power of the positive root lift of a nonnegative coordinate is
that coordinate. -/
@[simp]
theorem positiveRootLift_pow (hd : d ≠ 0) (hx : 0 ≤ x i) : positiveRootLift d x i ^ d = x i :=
  Real.rpow_inv_natCast_pow hx hd

/-- *Uniqueness of the positive root lift.* For $`d \ne 0`, the positive root lift of a nonnegative
coordinate is its only nonnegative {lean}`d`-th root. -/
theorem eq_positiveRootLift_iff (hd : d ≠ 0) (hx : 0 ≤ x i) {y : ℝ} (hy : 0 ≤ y) :
    y = positiveRootLift d x i ↔ y ^ d = x i := by
  rw [positiveRootLift_apply, Real.eq_rpow_inv hy hx (Nat.cast_ne_zero.2 hd), Real.rpow_natCast]

@[simp]
theorem positiveRootLift_zero_left (x : ι → ℝ) : positiveRootLift 0 x = 1 := by
  ext i
  simp [positiveRootLift_apply]

@[simp]
theorem positiveRootLift_one_left (x : ι → ℝ) : positiveRootLift 1 x = x := by
  ext i
  simp [positiveRootLift_apply]

/-- For $`d \ne 0` the positive root lift of the zero tuple is zero. -/
@[simp]
theorem positiveRootLift_zero_right (hd : d ≠ 0) : positiveRootLift d (0 : ι → ℝ) = 0 := by
  ext i
  simp [positiveRootLift_apply, hd]

/-- The positive root lift commutes with reindexing the tuple. -/
@[simp]
theorem positiveRootLift_comp (d : ℕ) (x : ι → ℝ) (f : κ → ι) :
    positiveRootLift d (x ∘ f) = positiveRootLift d x ∘ f :=
  (rfl)

/-- *Compatibility with multiplying the denominator.* For $`e \ne 0`, the {lean}`e`-th power of the
positive root lift for $`e \cdot d` of a nonnegative coordinate is its positive root lift for
{lean}`d`. So the positive root lifts for {lean}`d` and $`e \cdot d` are coherent choices of roots.
-/
@[simp]
theorem positiveRootLift_mul_pow (he : e ≠ 0) (hx : 0 ≤ x i) :
    positiveRootLift (e * d) x i ^ e = positiveRootLift d x i := by
  rw [positiveRootLift_apply, positiveRootLift_apply, ← Real.rpow_mul_natCast hx]
  congr 1
  simp [he]

end TauCeti
