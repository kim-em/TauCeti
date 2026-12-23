/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Bochner.Gaussian.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Gaussian, Laplace and inverse multiquadric kernels

On $`\mathbb{R}^d`, written {forward_lean}`EuclideanSpace ℝ (Fin d)`, this file defines three
translation-invariant kernels of kernel methods in statistics and machine learning:

* the Gaussian kernel
  $`\operatorname{gaussianKernel}(\sigma, x, y) = \exp(-\|x - y\|^2 / (2\sigma^2))`;
* the Laplace kernel $`\operatorname{laplaceKernel}(\sigma, x, y) = \exp(-\|x - y\| / \sigma)`;
* the inverse multiquadric kernel
  $`\operatorname{imqKernel}(c, \beta, x, y) = (c^2 + \|x - y\|^2)^{-\beta}`.

In the parameter ranges of the literature, $`\sigma \ne 0` for the Gaussian kernel, $`\sigma > 0`
for the Laplace kernel, and $`c \ne 0` and $`\beta > 0` for the inverse multiquadric kernel, all
three are scale mixtures $`\int \exp(-t \|x - y\|^2) \, d\rho(t)` of Gaussians, which is how one
proves that they are positive semidefinite and characteristic (Wendland, Theorems 7.13–7.15). This
file does not prove these facts in general. It proves the positive semidefiniteness of the Gaussian
kernel, for every $`\sigma`, as the real part of the complex Gaussian kernel of
{name}`TauCeti.posSemidef_cexp_neg_mul_sq_norm`, its strict positive definiteness for
$`\sigma \ne 0`, from {name}`TauCeti.posDef_exp_neg_mul_sq_norm`, and records the elementary
properties of all three kernels.

The definitions accept every parameter value, and outside these ranges they are other kernels. For
$`\sigma = 0`, $`x / 0 = 0` makes the Gaussian and Laplace kernels the constant kernel $`1`. For
$`\beta = 0` the inverse multiquadric kernel is the constant kernel $`1`. For $`d \ge 1` the
following are not positive semidefinite: the Laplace kernel $`\exp (\|x - y\| / |\sigma|)` for
$`\sigma < 0`; the multiquadric kernel $`(c^2 + \|x - y\|^2)^{|\beta|}`, which is
{forward_lean (ns := TauCeti)}`imqKernel c β` for $`\beta < 0`; and
{forward_lean (ns := TauCeti)}`imqKernel 0 β` for $`\beta > 0`, which vanishes on the diagonal.

## Main definitions

* {forward}`TauCeti.gaussianKernel`, {forward}`TauCeti.laplaceKernel`, {forward}`TauCeti.imqKernel`:
  the three kernels.

## Main results

* {forward}`TauCeti.posSemidef_gaussianKernel`: the Gaussian kernel is positive semidefinite.
* {forward}`TauCeti.posDef_gaussianKernel`: for $`\sigma \ne 0` the Gaussian kernel is strictly
  positive definite.
* {forward}`TauCeti.gaussianKernel_self`, {forward}`TauCeti.laplaceKernel_self`,
  {forward}`TauCeti.imqKernel_self`: the values on the diagonal.
* {forward}`TauCeti.gaussianKernel_comm`, {forward}`TauCeti.laplaceKernel_comm`,
  {forward}`TauCeti.imqKernel_comm`: the kernels are symmetric.
* {forward}`TauCeti.gaussianKernel_pos`, {forward}`TauCeti.gaussianKernel_le_one`,
  {forward}`TauCeti.laplaceKernel_pos`, {forward}`TauCeti.laplaceKernel_le_one`,
  {forward}`TauCeti.imqKernel_pos`: bounds on the values.
* {forward}`TauCeti.continuous_gaussianKernel`, {forward}`TauCeti.continuous_laplaceKernel`,
  {forward}`TauCeti.continuous_imqKernel`: the kernels are jointly continuous.

## References

* H. Wendland, _Scattered Data Approximation_, Cambridge University Press (2005), Theorem 6.10,
  p. 74, and Theorems 7.13–7.15, pp. 93–95.
-/

public section

namespace TauCeti

variable {d : ℕ}

/-! ### The Gaussian kernel -/

/-- The Gaussian kernel $`\exp(-\|x - y\|^2 / (2\sigma^2))` on $`\mathbb{R}^d` with bandwidth
{lean}`σ`. -/
noncomputable def gaussianKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- The defining formula of {name}`gaussianKernel`. -/
theorem gaussianKernel_def (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := (rfl)

/-- The Gaussian kernel is $`\exp(-t \|x - y\|^2)` at the scale $`t = (2\sigma^2)^{-1}`. -/
theorem gaussianKernel_eq_exp_neg_mul (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = Real.exp (-((2 * σ ^ 2)⁻¹ * ‖x - y‖ ^ 2)) := by
  rw [gaussianKernel_def, neg_div, div_eq_inv_mul]

/-- The Gaussian kernel is $`1` on the diagonal. -/
@[simp]
theorem gaussianKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : gaussianKernel σ x x = 1 := by
  simp [gaussianKernel_def]

/-- The Gaussian kernel is symmetric. -/
theorem gaussianKernel_comm (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y = gaussianKernel σ y x := by
  rw [gaussianKernel_def, gaussianKernel_def, norm_sub_rev]

/-- The Gaussian kernel is positive. -/
theorem gaussianKernel_pos (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : 0 < gaussianKernel σ x y :=
  Real.exp_pos _

/-- The Gaussian kernel is at most $`1`. -/
theorem gaussianKernel_le_one (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ x y ≤ 1 := by
  rw [gaussianKernel_eq_exp_neg_mul, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- The Gaussian kernel is jointly continuous. -/
theorem continuous_gaussianKernel (σ : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ p.1 p.2 := by
  simp only [gaussianKernel_def]
  fun_prop

/-- *The Gaussian kernel is positive semidefinite* (Wendland, Theorem 6.10). For $`\sigma = 0` it is
the constant kernel $`1`. -/
theorem posSemidef_gaussianKernel (σ : ℝ) : Matrix.PosSemidef (gaussianKernel (d := d) σ) := by
  have h := posSemidef_exp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
    (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2))
  refine (congrArg Matrix.PosSemidef ?_).mp h
  ext x y
  exact (gaussianKernel_eq_exp_neg_mul σ x y).symm

/-- *The Gaussian kernel is strictly positive definite* for $`\sigma \ne 0` (Wendland, Theorem
6.10). For $`\sigma = 0` it is the constant kernel $`1`, which is not strictly positive definite for
$`d \ge 1`. -/
theorem posDef_gaussianKernel {σ : ℝ} (hσ : σ ≠ 0) : Matrix.PosDef (gaussianKernel (d := d) σ) := by
  simpa only [← gaussianKernel_eq_exp_neg_mul] using posDef_exp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) (inv_pos.2 (by positivity : (0 : ℝ) < 2 * σ ^ 2))

/-! ### The Laplace kernel -/

/-- The Laplace kernel $`\exp (-\|x - y\| / \sigma)` on $`\mathbb{R}^d` with bandwidth {lean}`σ`. It
is the Laplace kernel of the literature for $`\sigma > 0`; for $`\sigma = 0` it is the constant
$`1`. -/
noncomputable def laplaceKernel (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ / σ)

/-- The defining formula of {name}`laplaceKernel`. -/
theorem laplaceKernel_def (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y = Real.exp (-‖x - y‖ / σ) := (rfl)

/-- The Laplace kernel is $`1` on the diagonal. -/
@[simp]
theorem laplaceKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : laplaceKernel σ x x = 1 := by
  simp [laplaceKernel_def]

/-- The Laplace kernel is symmetric. -/
theorem laplaceKernel_comm (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y = laplaceKernel σ y x := by
  rw [laplaceKernel_def, laplaceKernel_def, norm_sub_rev]

/-- The Laplace kernel is positive. -/
theorem laplaceKernel_pos (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : 0 < laplaceKernel σ x y :=
  Real.exp_pos _

/-- For a nonnegative bandwidth, the Laplace kernel is at most $`1`. -/
theorem laplaceKernel_le_one {σ : ℝ} (hσ : 0 ≤ σ) (x y : EuclideanSpace ℝ (Fin d)) :
    laplaceKernel σ x y ≤ 1 := by
  rw [laplaceKernel_def, Real.exp_le_one_iff, neg_div, neg_nonpos]
  positivity

/-- The Laplace kernel is jointly continuous. -/
theorem continuous_laplaceKernel (σ : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      laplaceKernel σ p.1 p.2 := by
  simp only [laplaceKernel_def]
  fun_prop

/-! ### The inverse multiquadric kernel -/

/-- The inverse multiquadric kernel $`(c^2 + \|x - y\|^2)^{-\beta}` on $`\mathbb{R}^d`. It is the
inverse multiquadric kernel of the literature for $`c \ne 0` and $`\beta > 0`; for $`\beta < 0` it
is the multiquadric kernel, and for $`\beta = 0` the constant $`1`. -/
noncomputable def imqKernel (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (c ^ 2 + ‖x - y‖ ^ 2) ^ (-β)

/-- The defining formula of {name}`imqKernel`. -/
theorem imqKernel_def (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x y = (c ^ 2 + ‖x - y‖ ^ 2) ^ (-β) := (rfl)

/-- The inverse multiquadric kernel is $`(c^2)^{-\beta}` on the diagonal. -/
@[simp]
theorem imqKernel_self (c β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x x = (c ^ 2) ^ (-β) := by
  simp [imqKernel_def]

/-- The inverse multiquadric kernel is symmetric. -/
theorem imqKernel_comm (c β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    imqKernel c β x y = imqKernel c β y x := by
  rw [imqKernel_def, imqKernel_def, norm_sub_rev]

/-- For $`c \ne 0`, the inverse multiquadric kernel is positive. -/
theorem imqKernel_pos {c : ℝ} (hc : c ≠ 0) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < imqKernel c β x y :=
  Real.rpow_pos_of_pos (by positivity) _

/-- For $`c \ne 0`, the inverse multiquadric kernel is jointly continuous. -/
theorem continuous_imqKernel {c : ℝ} (hc : c ≠ 0) (β : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      imqKernel c β p.1 p.2 := by
  simp only [imqKernel_def]
  exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)

end TauCeti
