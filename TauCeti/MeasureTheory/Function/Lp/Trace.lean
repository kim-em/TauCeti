/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace against a bounded coefficient field in $`L^p`

Let $`V` be a finite-dimensional inner product space. For an $`L^p` field $`G` of endomorphisms of
$`V` vanishing off a set $`K`, and an almost everywhere strongly measurable coefficient field $`A`
with $`\|A x\| \le \Lambda` on $`K`, the trace $`tr (A \circ G)` lies in $`L^p` with norm at most
$`\dim V \cdot \Lambda \cdot \|G\|_{L^p}` ({forward}`TauCeti.exists_lp_traceCLM_comp_le`). This
applies the pointwise bound $`\|tr T\| \le \dim V \cdot \|T\|`
({name}`ContinuousLinearMap.norm_traceCLM_le`).

This is how the lower-order terms produced by localizing a non-divergence-form equation
$`tr (A \circ D^2u) = f` with a cutoff are controlled in $`L^p`.

For a bounded measurable $`A`, the map $`G \mapsto tr (A \circ G)` is moreover a bounded operator
$`L^p(V \to L V) \to L^p` ({forward}`TauCeti.exists_continuousLinearMap_traceCLM_comp`), the
principal part of a non-divergence-form operator acting on the $`L^p` field of Hessians of
$`W^{2,p}` functions.
-/

public section

namespace TauCeti

open Module MeasureTheory
open scoped ENNReal

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- *The trace against a bounded coefficient field is bounded in $`L^p`.* Let {lean}`G` be an $`L^p`
field of endomorphisms of {lean}`V` vanishing off a set {lean}`K`, and let {lean}`A` be an almost
everywhere strongly measurable field of endomorphisms with $`\|A x\| \le \Lambda` almost everywhere
on {lean}`K`. Then $`tr (A \circ G)` lies in $`L^p`, with norm at most
$`\dim V \cdot \Lambda \cdot \|G\|`. -/
theorem exists_lp_traceCLM_comp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {K : Set α} {A : α → V →L[𝕜] V} {Λ : ℝ}
    (hA : AEStronglyMeasurable A μ) (hAΛ : ∀ᵐ x ∂μ, x ∈ K → ‖A x‖ ≤ Λ) (G : Lp (V →L[𝕜] V) p μ)
    (hG : ∀ᵐ x ∂μ, x ∉ K → G x = 0) :
    ∃ g : Lp 𝕜 p μ, (∀ᵐ x ∂μ, g x = traceCLM 𝕜 V (A x ∘L G x)) ∧
      ‖g‖ ≤ finrank 𝕜 V * Λ * ‖G‖ := by
  have hmeas : AEStronglyMeasurable (fun x => traceCLM 𝕜 V (A x ∘L G x)) μ :=
    Continuous.comp_aestronglyMeasurable₂ (g := fun B M : V →L[𝕜] V => traceCLM 𝕜 V (B ∘L M))
      ((traceCLM 𝕜 V).continuous.comp (continuous_fst.clm_comp continuous_snd)) hA
      (Lp.aestronglyMeasurable G)
  have hle : ∀ᵐ x ∂μ, ‖traceCLM 𝕜 V (A x ∘L G x)‖ ≤ finrank 𝕜 V * Λ * ‖G x‖ := by
    filter_upwards [hG, hAΛ] with x h1 h2
    by_cases hx : x ∈ K
    · calc ‖traceCLM 𝕜 V (A x ∘L G x)‖ ≤ finrank 𝕜 V * ‖A x ∘L G x‖ :=
            ContinuousLinearMap.norm_traceCLM_le _
        _ ≤ finrank 𝕜 V * (Λ * ‖G x‖) := by
            gcongr
            exact ((A x).opNorm_comp_le (G x)).trans (by gcongr; exact h2 hx)
        _ = finrank 𝕜 V * Λ * ‖G x‖ := by ring
    · rw [h1 hx, ContinuousLinearMap.comp_zero, map_zero, norm_zero, norm_zero, mul_zero]
  have hmem := (Lp.memLp G).of_le_mul hmeas hle
  exact ⟨hmem.toLp _, hmem.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul
    (by filter_upwards [hmem.coeFn_toLp, hle] with x h1 h2; rwa [h1])⟩

/-- *The trace against a bounded coefficient field is a bounded operator on $`L^p`.* For an almost
everywhere strongly measurable field {lean}`A` of endomorphisms of {lean}`V` with
$`\|A x\| \le \Lambda` almost everywhere, $`G \mapsto tr (A \circ G)` is a continuous linear map
from $`L^p` fields of endomorphisms of {lean}`V` to $`L^p`. -/
theorem exists_continuousLinearMap_traceCLM_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : α → V →L[𝕜] V} {Λ : ℝ}
    (hA : AEStronglyMeasurable A μ) (hAΛ : ∀ᵐ x ∂μ, ‖A x‖ ≤ Λ) :
    ∃ T : Lp (V →L[𝕜] V) p μ →L[𝕜] Lp 𝕜 p μ, ∀ G, ∀ᵐ x ∂μ, T G x = traceCLM 𝕜 V (A x ∘L G x) := by
  -- Pointwise application of the `L^∞` class of `A` through `(a, G) ↦ tr (a ∘ G)`.
  have hA' := memLp_top_of_bound hA Λ hAΛ
  let B := (ContinuousLinearMap.compL 𝕜 (V →L[𝕜] V) (V →L[𝕜] V) 𝕜 (traceCLM 𝕜 V)).comp
    (ContinuousLinearMap.compL 𝕜 V V V)
  refine ⟨B.holderL μ ∞ p p (hA'.toLp A), fun G => ?_⟩
  filter_upwards [B.coeFn_holder (r := p) (hA'.toLp A) G, hA'.coeFn_toLp] with x h1 h2
  simp [B, h1, h2]

end TauCeti
