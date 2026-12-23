/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Covariance of the upper half-plane Poisson integral

The Poisson kernel $`P(z, x) = \operatorname{Im} z / (\pi |x - z|^2)` of the upper half-plane is
covariant under the affine maps of the real line. Translating the boundary point by
$`u \in \mathbb{R}` is translating the pole by $`-u`, and rescaling the boundary point by $`c^{-1}`
is rescaling the pole by $`c`, up to the factor $`c`:

$`P(z, x + u) = P(z - u, x)`,   $`P(z, x / c) = c P(c z, x)`   ($`c \ne 0`).

For the Poisson integral $`P[\nu](z) = \int P(z, x) \, d\nu(x)` this says that the translate
$`\nu_u` of $`\nu` by $`u` and the image $`\nu^c` of $`\nu` under $`x \mapsto x / c` satisfy

$`P[\nu_u](z) = P[\nu](z - u)`,   $`P[\nu^c](z) = c P[\nu](c z)`.

## Main results

* {forward}`TauCeti.upperHalfPlanePoissonKernel_add`,
  {forward}`TauCeti.upperHalfPlanePoissonKernel_div`,
  {forward}`TauCeti.upperHalfPlanePoissonKernel_add_mul`: covariance of the Poisson kernel.
* {forward}`TauCeti.upperHalfPlanePoissonIntegral_map_add`,
  {forward}`TauCeti.upperHalfPlanePoissonIntegral_map_div`: translation and dilation covariance of
  the Poisson integral.
-/

public section

noncomputable section

namespace TauCeti

open Complex MeasureTheory

/-- Translating the boundary point of the Poisson kernel by {lean}`u` is translating the pole by
$`-u`. -/
theorem upperHalfPlanePoissonKernel_add (z : ℂ) (u x : ℝ) :
    upperHalfPlanePoissonKernel z (x + u) = upperHalfPlanePoissonKernel (z - u) x := by
  rw [upperHalfPlanePoissonKernel_eq, upperHalfPlanePoissonKernel_eq, sub_im, ofReal_im, sub_zero]
  push_cast
  ring_nf

/-- Rescaling the boundary point of the Poisson kernel by $`c^{-1}` is rescaling the pole by
{lean}`c`, up to the factor {lean}`c`: $`P(z, x / c) = c P(c z, x)` for $`c \ne 0`. -/
theorem upperHalfPlanePoissonKernel_div (z : ℂ) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    upperHalfPlanePoissonKernel z (x / c) = c * upperHalfPlanePoissonKernel (c * z) x := by
  rw [upperHalfPlanePoissonKernel_eq, upperHalfPlanePoissonKernel_eq]
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  have h : ((x / c : ℝ) : ℂ) - z = (c : ℂ)⁻¹ * ((x : ℂ) - c * z) := by
    push_cast
    field_simp
  rw [h, normSq_mul, normSq_inv, normSq_ofReal]
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  field_simp

/-- *Affine covariance of the Poisson kernel.* For $`b \ne 0`, the affine map $`w \mapsto a + b w`
moves the pole and the boundary point together at the cost of the factor $`b^{-1}`:
$`P(a + b w, a + b x) = b^{-1} P(w, x)`. -/
theorem upperHalfPlanePoissonKernel_add_mul (a : ℝ) {b : ℝ} (hb : b ≠ 0) (w : ℂ) (x : ℝ) :
    upperHalfPlanePoissonKernel ((a : ℂ) + b * w) (a + b * x) =
      b⁻¹ * upperHalfPlanePoissonKernel w x := by
  rw [upperHalfPlanePoissonKernel_eq, upperHalfPlanePoissonKernel_eq]
  have h : ((a + b * x : ℝ) : ℂ) - ((a : ℂ) + b * w) = (b : ℂ) * ((x : ℂ) - w) := by
    push_cast
    ring
  rw [h, normSq_mul, normSq_ofReal]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_add, zero_mul, add_zero]
  field_simp

/-- *Translation covariance of the Poisson integral.* For the translate of {lean}`ν` by
$`u \in \mathbb{R}`, $`P[\nu_u](z) = P[\nu](z - u)`. -/
theorem upperHalfPlanePoissonIntegral_map_add (ν : Measure ℝ) (u : ℝ) (z : ℂ) :
    upperHalfPlanePoissonIntegral (ν.map (· + u)) z = upperHalfPlanePoissonIntegral ν (z - u) := by
  rw [upperHalfPlanePoissonIntegral_def, upperHalfPlanePoissonIntegral_def,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [upperHalfPlanePoissonKernel_add]

/-- *Dilation covariance of the Poisson integral.* For $`c \ne 0` and the image $`\nu^c` of
{lean}`ν` under $`x \mapsto x / c`, $`P[\nu^c](z) = c P[\nu](c z)`. -/
theorem upperHalfPlanePoissonIntegral_map_div (ν : Measure ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    upperHalfPlanePoissonIntegral (ν.map (· / c)) z =
      c * upperHalfPlanePoissonIntegral ν (c * z) := by
  rw [upperHalfPlanePoissonIntegral_def, upperHalfPlanePoissonIntegral_def,
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp_rw [upperHalfPlanePoissonKernel_div z hc]

end TauCeti
