/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Real points avoid non-real complex numbers

A complex number with nonzero imaginary part differs from every real number, and hence avoids the
image in $`\mathbb{C}` of any subset of $`\mathbb{R}`. In the forms $`(t : \mathbb{C}) - z \ne 0`
and {forward_lean}`z ∉ ((↑) : ℝ → ℂ) '' s` these give the nonvanishing of kernels such as
$`(t - z)^{-1}` and the off-support condition for Cauchy and resolvent (Stieltjes) transforms on the
real line.

The squared distance from a real point $`x` to $`z` is
$`(x - \operatorname{Re} z)^2 + (\operatorname{Im} z)^2` ({forward}`Complex.normSq_ofReal_sub`), the
denominator of the Poisson kernel of the upper half-plane.
-/

public section

namespace Complex

/-- For non-real {lean}`z`, the point $`t - z` is nonzero for every real {lean}`t`. -/
theorem ofReal_sub_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) - z ≠ 0 :=
  fun h ↦ hz (by simpa using congrArg im h)

/-- A complex number with nonzero imaginary part does not belong to the image of any real set in
$`\mathbb{C}`. -/
theorem notMem_image_ofReal_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) {s : Set ℝ} :
    z ∉ ((↑) : ℝ → ℂ) '' s := by
  rintro ⟨t, -, rfl⟩
  exact hz (ofReal_im t)

/-- The squared distance from a real point {lean}`x` to {lean}`z` is
$`(x - \operatorname{Re} z)^2 + (\operatorname{Im} z)^2`. -/
theorem normSq_ofReal_sub (z : ℂ) (x : ℝ) :
    normSq ((x : ℂ) - z) = (x - z.re) ^ 2 + z.im ^ 2 := by
  simp only [normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]
  ring

end Complex
