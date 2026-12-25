/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Covector fields of square-integrable functions

An element $`h` of $`L^2(\mu, E)`, for an inner product space $`E`, gives the covector field
$`z \mapsto \langle h(z), \cdot \rangle`. Since {name}`innerSL` is an isometry, a field $`\eta`
almost everywhere equal to it is square integrable, with $`\int \|\eta\|^2 = \|h\|^2`
({forward}`MeasureTheory.Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq`). This is how an
element of $`L^2` orthogonal to the range of an operator is compared with a regular covector field
representing it.

Conversely, a covector field $`\eta` gives the vector field
$`\eta^\sharp = (\operatorname{toDual}(\Bbbk, E))^{-1} \circ \eta`. It is in $`L^p` when $`\eta` is
continuous with compact support ({forward}`Continuous.memLp_toDual_symm_of_hasCompactSupport`), and
the covector field of the class of $`\eta^\sharp` in $`L^p` is $`\eta` almost everywhere
({forward}`MeasureTheory.MemLp.innerSL_toLp_toDual_symm_ae_eq`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A covector field almost everywhere equal to $`\langle h, \cdot \rangle` for $`h \in L^2(\mu, E)`
is square integrable, and the integral of its squared norm is the squared norm of {lean}`h`. -/
theorem integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq {h : Lp E 2 μ}
    {η : α → E →L[𝕜] 𝕜} (hae : (fun z ↦ innerSL 𝕜 (h z)) =ᵐ[μ] η) :
    ∫ z, ‖η z‖ ^ 2 ∂μ = ‖h‖ ^ 2 ∧ Integrable (fun z ↦ ‖η z‖ ^ 2) μ := by
  have hn : (fun z ↦ ‖η z‖ ^ 2) =ᵐ[μ] fun z ↦ ‖h z‖ ^ 2 :=
    hae.mono fun z hz ↦ by
      simp only at hz ⊢
      rw [← hz, innerSL_apply_norm]
  have hm : MemLp (⇑h) ((2 : ℕ) : ℝ≥0∞) μ := by simpa using Lp.memLp h
  exact ⟨by rw [integral_congr_ae hn, Lp.integral_norm_sq_eq_norm_sq],
    (hm.integrable_norm_pow two_ne_zero).congr hn.symm⟩

end MeasureTheory.Lp

/-- The vector field $`\eta^\sharp` dual to a continuous covector field {lean}`η` with compact
support is in $`L^p` for a measure that is finite on compact sets. -/
theorem Continuous.memLp_toDual_symm_of_hasCompactSupport {α 𝕜 E : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {η : α → E →L[𝕜] 𝕜} (hη : Continuous η)
    (hηc : HasCompactSupport η) {p : ℝ≥0∞} :
    MeasureTheory.MemLp (fun z ↦ (InnerProductSpace.toDual 𝕜 E).symm (η z)) p μ :=
  ((InnerProductSpace.toDual 𝕜 E).symm.continuous.comp hη).memLp_of_hasCompactSupport
    (hηc.comp_left (map_zero _))

namespace MeasureTheory.MemLp

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The covector field of the class in $`L^p` of the vector field $`\eta^\sharp` dual to a covector
field {lean}`η` is {lean}`η` almost everywhere. -/
theorem innerSL_toLp_toDual_symm_ae_eq {η : α → E →L[𝕜] 𝕜} {p : ℝ≥0∞}
    (h : MemLp (fun z ↦ (InnerProductSpace.toDual 𝕜 E).symm (η z)) p μ) :
    (fun z ↦ innerSL 𝕜 (h.toLp _ z)) =ᵐ[μ] η :=
  h.coeFn_toLp.mono fun z hz ↦ by simp only [hz, InnerProductSpace.innerSL_toDual_symm]

end MeasureTheory.MemLp
