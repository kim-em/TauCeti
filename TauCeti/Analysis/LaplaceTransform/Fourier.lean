/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.LaplaceTransform.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplace transforms on vertical lines as Fourier integrals

On the vertical line through $`s`, the one-sided Laplace transform is a Fourier integral: the value
at $`s + i y` is the angular-frequency Fourier integral at $`y` of the damped function
$`t \mapsto \exp(-s t) \cdot f(t)`,

$`\int \exp(-(s + i y) t) \cdot f(t) \, d\mu(t) = \int \exp(-i y t) \cdot (\exp(-s t) \cdot f(t)) \, d\mu(t)`.

In Mathlib's vector Fourier integral this is the character {name}`Real.probChar`,
$`x \mapsto \exp(i x)`, paired by multiplication {lean}`LinearMap.mul ℝ ℝ`. This identification lets
Laplace transforms be handled with Mathlib's Fourier API, for instance its Fubini identity
{name}`VectorFourier.integral_fourierIntegral_smul_eq_flip` and its continuity theorem
{name}`VectorFourier.fourierIntegral_continuous`.

## Main results

* {forward}`TauCeti.HasLaplace.fourierIntegral_probChar_eq`: if $`f` has Laplace transform $`z` at
  $`s + i y`, then the Fourier integral of $`t \mapsto \exp(-s t) \cdot f(t)` at $`y` is $`z`.
-/

public section

open Complex MeasureTheory

namespace TauCeti

/-- *A Laplace transform on a vertical line is a Fourier integral.* If {lean}`f` has Laplace
transform {lean}`z` at $`s + i y` with respect to {lean}`μ`, then the Fourier integral of the damped
function $`t \mapsto \exp(-s t) \cdot f(t)` at frequency {lean}`y`, for the character
{name}`Real.probChar` and the pairing {lean}`LinearMap.mul ℝ ℝ`, that is
$`\int \exp(-i y t) \cdot (\exp(-s t) \cdot f(t)) \, d\mu(t)`, is {lean}`z`. -/
theorem HasLaplace.fourierIntegral_probChar_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {s : ℂ} {z : E} {y : ℝ} {μ : Measure ℝ}
    (hf : HasLaplace f (s + y * I) z μ) :
    VectorFourier.fourierIntegral Real.probChar μ (LinearMap.mul ℝ ℝ)
      (fun t ↦ cexp (-s * t) • f t) y = z := by
  have h : HasLaplace (fun t : ℝ ↦ cexp (-s * t) • f t) (y * I) z μ :=
    HasLaplace.cexp_mul_smul (by rwa [sub_neg_eq_add, add_comm])
  rw [VectorFourier.fourierIntegral_probChar, ← h.integral_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [LinearMap.mul_apply']
  congr 2
  push_cast
  ring

end TauCeti
