/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplying an $`L^p` function by an essentially bounded factor

Let $`\beta` be an a.e.-strongly measurable scalar function with $`\|\beta\| \le B` almost
everywhere and let $`h \in L^p(\mu)`. Then $`x \mapsto \beta x \cdot h x` is the representative of
an element of $`L^p(\mu)` whose norm is at most $`B` times the $`L^p` seminorm of $`h`
({forward}`MeasureTheory.MemLp.exists_Lp_ae_eq_smul_and_norm_le`). The factor is a function, not a
class in $`L^\infty`, so this is the form used to bound products of $`L^p` functions with bounded
coefficients known pointwise.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MemLp

variable {α 𝕜 E : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- A function essentially bounded by {lean}`B`, times a function $`h \in L^p`, is the
representative of an element of $`L^p` of norm at most {lean}`B` times the $`L^p` seminorm of
{lean}`h`. -/
theorem exists_Lp_ae_eq_smul_and_norm_le {β : α → 𝕜} {h : α → E} {B : ℝ}
    (hβ : AEStronglyMeasurable β μ) (hB : ∀ᵐ x ∂μ, ‖β x‖ ≤ B) (hh : MemLp h p μ) :
    ∃ P : Lp E p μ, ⇑P =ᵐ[μ] (fun x => β x • h x) ∧ ‖P‖ ≤ B * (eLpNorm h p μ).toReal := by
  have hle : ∀ᵐ x ∂μ, ‖β x • h x‖ ≤ B * ‖h x‖ := by
    filter_upwards [hB] with x hx
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hm : MemLp (fun x => β x • h x) p μ := hh.of_le_mul (hβ.smul hh.aestronglyMeasurable) hle
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [← Lp.norm_toLp h hh]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hm.coeFn_toLp, hh.coeFn_toLp, hle] with x h₁ h₂ h₃
  rwa [h₁, h₂]

end MeasureTheory.MemLp
