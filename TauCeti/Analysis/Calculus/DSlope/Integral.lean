/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import scripts.DocRoles

set_option doc.verso true

/-!
# {name}`dslope` as a parameter integral

For $`f : \mathbb{k} \to E` continuously differentiable on an open set containing the segment
$`[c, w]` (over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`), the divided slope
$`\operatorname{dslope}(f, c, w)` is a fundamental-theorem-of-calculus average of the derivative of
$`f` along that segment:

  {lean}`∀ {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (c w : 𝕜), dslope f c w = ∫ t in (0:ℝ)..1, deriv f (c + t • (w - c))`.

The representation unifies the two branches of {name}`dslope` ($`\operatorname{deriv}(f, c)` at
$`c = w`, the slope $`(w - c)^{-1} \cdot (f w - f c)` otherwise) into a single integral.

## Main results

* {forward}`TauCeti.dslope_eq_integral_deriv` — the integral representation.

## Provenance

Adapted from the file DslopeIntegral.lean in the AINTLIB LeanModularForms development.
-/

public section

namespace TauCeti

open Set intervalIntegral

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {f : 𝕜 → E}

/-- *The {name}`dslope` integral representation.* When {lean}`f` is continuously differentiable on
an open set {lean}`U` containing the segment $`[c, w]`, {lean}`dslope f c w` equals the integral of
the derivative of {lean}`f` along the segment. -/
theorem dslope_eq_integral_deriv {U : Set 𝕜} (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U) {c w : 𝕜}
    (hcw : segment ℝ c w ⊆ U) :
    dslope f c w = ∫ t in (0 : ℝ)..1, deriv f (c + t • (w - c)) := by
  have h_seg : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (w - c) ∈ U := fun t ht ↦
    hcw (segment_eq_image' ℝ c w ▸ mem_image_of_mem _ ht)
  have h_int := integral_unitInterval_deriv_eq_sub
    ((hf.continuousOn_deriv_of_isOpen hU le_rfl).comp (by fun_prop) h_seg) fun t ht ↦
      ((hf.contDiffAt (hU.mem_nhds (h_seg t ht))).differentiableAt one_ne_zero).hasDerivAt
  rw [add_sub_cancel] at h_int
  rcases eq_or_ne w c with rfl | hwc
  · simp
  · rw [dslope_of_ne f hwc, slope_def_module, ← h_int, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.2 hwc), one_smul]

end TauCeti
