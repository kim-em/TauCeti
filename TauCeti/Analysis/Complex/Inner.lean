/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Real inner products with a unit complex number

Scalar multiplication by $`\zeta` scales the real inner product by $`\|\zeta\|^2`
({name}`TauCeti.real_inner_smul_smul`). In particular multiplication by a unit complex number
$`\zeta` is a rotation of the plane, so the real inner product of $`\zeta` with $`\zeta \cdot w` is
the real inner product of $`1` with $`w`, namely the real part of $`w`. This lets the level sets
$`\langle \zeta, z \rangle_{\mathbb{R}} = t` be read in the rotated coordinate
$`w = \operatorname{conj}(\zeta) \cdot z`.

## Main declarations

* {forward}`Complex.inner_mul_mul_of_norm_eq_one` --
  $`\langle \zeta \cdot a, \zeta \cdot b \rangle_{\mathbb{R}} = \langle a, b \rangle_{\mathbb{R}}`
  for a unit $`\zeta`.
* {forward}`Complex.inner_mul_left_of_norm_eq_one` --
  $`\langle \zeta, \zeta \cdot w \rangle_{\mathbb{R}} = \operatorname{Re}(w)` for a unit $`\zeta`.
* {forward}`Complex.real_inner_I_right` --
  $`\langle z, i \rangle_{\mathbb{R}} = \operatorname{Im}(z)`: the height of $`z` in the direction
  of $`i`.
* {forward}`Complex.real_inner_I_left`, {forward}`Complex.real_inner_one_left` --
  $`\langle i, z \rangle_{\mathbb{R}} = \operatorname{Im}(z)` and
  $`\langle 1, z \rangle_{\mathbb{R}} = \operatorname{Re}(z)`: the imaginary and real parts are
  height functions.
* {forward}`Complex.inner_one_smul_I_sub_inner_I_smul_one` -- the infinitesimal rotation
  $`z \mapsto \langle z, 1 \rangle_{\mathbb{R}} \, i - \langle z, i \rangle_{\mathbb{R}}` of the
  plane is multiplication by $`i`.
* {forward}`Complex.I_mul_I_mul` -- $`i (i z) = -z`.
* {forward}`Complex.real_inner_I_mul_left` -- multiplication by $`i` is skew-adjoint:
  $`\langle i x, y \rangle_{\mathbb{R}} = -\langle x, i y \rangle_{\mathbb{R}}`.
* {forward}`Complex.real_inner_mul_self_left`, {forward}`Complex.real_inner_mul_self_right` --
  $`\langle z u, u \rangle_{\mathbb{R}} = \langle u, z u \rangle_{\mathbb{R}} = \operatorname{Re}(z) \|u\|^2`.
* {forward}`Real.inner_ofReal_I_mul_ofReal` -- $`\langle x, i y \rangle_{\mathbb{R}} = 0` for real
  $`x`, $`y`: the real line is orthogonal to its rotation by $`i`.
-/

public section

namespace Complex

variable {ζ : ℂ}

/-- Multiplication by a unit complex number {lean}`ζ` preserves the real inner product. -/
theorem inner_mul_mul_of_norm_eq_one (hζ : ‖ζ‖ = 1) (a b : ℂ) :
    inner ℝ (ζ * a) (ζ * b) = inner ℝ a b :=
  TauCeti.real_inner_smul_smul_of_norm_eq_one hζ a b

/-- The real inner product of a unit complex number {lean}`ζ` with $`\zeta \cdot w` is the real part
of {lean}`w`. -/
theorem inner_mul_left_of_norm_eq_one (hζ : ‖ζ‖ = 1) (w : ℂ) : inner ℝ ζ (ζ * w) = w.re := by
  simpa [Complex.inner] using inner_mul_mul_of_norm_eq_one hζ 1 w

/-- The real inner product of {lean}`z` with $`i` is the imaginary part of {lean}`z`. -/
theorem real_inner_I_right (z : ℂ) : inner ℝ z I = z.im := by
  simp [Complex.inner]

/-- The real inner product of $`i` with {lean}`z` is the imaginary part of {lean}`z`. -/
theorem real_inner_I_left (z : ℂ) : inner ℝ I z = z.im := by
  simp [Complex.inner]

/-- The real inner product of $`1` with {lean}`z` is the real part of {lean}`z`. -/
theorem real_inner_one_left (z : ℂ) : inner ℝ 1 z = z.re := by
  simp [Complex.inner]

/-- The infinitesimal rotation $`z \mapsto \langle z, 1 \rangle \, i - \langle z, i \rangle` of the
plane $`\mathbb{C}` is multiplication by $`i`. -/
theorem inner_one_smul_I_sub_inner_I_smul_one (z : ℂ) :
    inner ℝ z 1 • I - inner ℝ z I • (1 : ℂ) = I * z := by
  apply Complex.ext <;> simp [Complex.inner]

/-- Multiplying twice by $`i` negates. -/
@[simp]
theorem I_mul_I_mul (z : ℂ) : I * (I * z) = -z := by
  rw [← mul_assoc, I_mul_I, neg_one_mul]

/-- Multiplication by $`i` is skew-adjoint for the real inner product of $`\mathbb{C}`. -/
theorem real_inner_I_mul_left (x y : ℂ) : inner ℝ (I * x) y = -inner ℝ x (I * y) := by
  simp only [Complex.inner, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  ring

/-- The squared norm is the sum of squared real inner products with a unit complex number
and its rotation by $`i`. -/
theorem norm_sq_eq_real_inner_sq_add_real_inner_mul_I_sq (v w : ℂ) (hw : ‖w‖ = 1) :
    ‖v‖ ^ 2 = inner ℝ v w ^ 2 + inner ℝ v (w * I) ^ 2 := by
  have h : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hw, one_pow]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.inner, Complex.mul_re]
  linear_combination -(v.re ^ 2 + v.im ^ 2) * h

/-- The real inner product of $`z \cdot u` with {lean}`u` is $`\operatorname{Re} z \cdot \|u\|^2`.
-/
theorem real_inner_mul_self_left (z u : ℂ) : inner ℝ (z * u) u = z.re * ‖u‖ ^ 2 := by
  simp [Complex.inner, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The real inner product of {lean}`u` with $`z \cdot u` is $`\operatorname{Re} z \cdot \|u\|^2`.
-/
theorem real_inner_mul_self_right (z u : ℂ) : inner ℝ u (z * u) = z.re * ‖u‖ ^ 2 := by
  rw [real_inner_comm, real_inner_mul_self_left]

end Complex

/-- The real line is orthogonal to its rotation by $`i`: $`\langle x, i y \rangle_{\mathbb{R}} = 0`
for real {lean}`x`, {lean}`y`. That is, $`F = \mathbb{R} \subseteq \mathbb{C}` satisfies the
orthogonality $`\langle F, J F \rangle = 0` for $`J = i`. -/
theorem Real.inner_ofReal_I_mul_ofReal (x y : ℝ) : inner ℝ (x : ℂ) (Complex.I * y) = 0 := by
  simp [Complex.inner]
