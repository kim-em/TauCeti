/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Consistency of minimum contrast estimators

Let $`\Theta` be a compact set of parameters in a pseudometric space, $`\theta_0` the true parameter
and $`U n \alpha \omega` a contrast process on a measure space $`(\Omega, \mu)`, usually a
probability space, indexed by $`\alpha \in \Theta` and by $`n` in an index type along a filter $`l`,
usually $`n : \mathbb{N}` along {name}`Filter.atTop`. Suppose that some contrast function $`K`,
positive on $`\Theta` away from $`\theta_0`, asymptotically separates every $`\alpha \ne \theta_0`
from $`\theta_0`: for every $`\varepsilon > 0` the measure of
$`U n \alpha - U n \theta_0 \le K \alpha - \varepsilon` tends to $`0` along $`l` (the subergodicity
condition). Suppose also that the modulus of continuity of $`\alpha \mapsto U n \alpha` on $`\Theta`
is small outside events of measure tending to $`0`. Then every family of random parameters
$`\hat\theta_n` in $`\Theta` whose contrast is at most that at $`\theta_0` tends to $`\theta_0` in
measure along $`l`; when $`\theta_0 \in \Theta`, this includes every family of minimizers of the
contrast over $`\Theta`.

No measurability is asked of $`U` or $`\hat\theta`: the measures of the events are outer measures.
The contrast function $`K` need not be continuous, and the contrasts $`\alpha \mapsto U n \alpha`
need not be continuous either.

## Main results

* {forward}`TauCeti.tendstoInMeasure_of_isMinContrast`: minimum contrast estimators are consistent.

## References

* C. Gaetan and X. Guyon, _Spatial Statistics and Modeling_, Springer (2010), Appendix C,
  condition (C.1), p. 264, Theorem C.1, p. 269, and Corollary C.1, p. 270.
-/

public section

open MeasureTheory Filter Set Topology

namespace TauCeti

/-- *Consistency of minimum contrast estimators.* On a compact parameter set {lean}`Θ`, let the
contrast process {lean}`U` separate every $`\alpha \in \Theta` other than {lean}`θ₀` from {lean}`θ₀`
asymptotically by $`K \alpha > 0` (for every $`\varepsilon > 0` the measure of
$`U n \alpha - U n \theta_0 \le K \alpha - \varepsilon` tends to $`0`), and let its modulus of
continuity on {lean}`Θ` be small outside events whose measure tends to $`0`, all along a filter
{lean}`l` on the index type. Then every family {lean}`θhat` that lies almost everywhere in {lean}`Θ`
with contrast at most that at {lean}`θ₀` tends to {lean}`θ₀` in measure along {lean}`l`. When
$`\theta_0 \in \Theta`, this applies to every family of minimizers of the contrast over {lean}`Θ`;
the usual case is $`n : \mathbb{N}` along {name}`atTop`. -/
theorem tendstoInMeasure_of_isMinContrast {ι Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {l : Filter ι} {μ : Measure Ω} {Θ : Set E} (hΘ : IsCompact Θ) {θ₀ : E}
    (U : ι → E → Ω → ℝ) (K : E → ℝ) (hK : ∀ α ∈ Θ, α ≠ θ₀ → 0 < K α)
    (hsub : ∀ α ∈ Θ, α ≠ θ₀ → ∀ ε > 0,
      Tendsto (fun n ↦ μ {ω | U n α ω - U n θ₀ ω ≤ K α - ε}) l (𝓝 0))
    (hmod : ∀ δ > 0, ∃ ρ > 0, Tendsto (fun n ↦ μ {ω | ∃ α ∈ Θ, ∃ α' ∈ Θ,
      dist α α' < ρ ∧ δ ≤ |U n α ω - U n α' ω|}) l (𝓝 0))
    (θhat : ι → Ω → E) (hmin : ∀ n, ∀ᵐ ω ∂μ, θhat n ω ∈ Θ ∧ U n (θhat n ω) ω ≤ U n θ₀ ω) :
    TendstoInMeasure μ θhat l (fun _ ↦ θ₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  -- the parameters of `Θ` at distance at least `r` from `θ₀`
  set B := Θ ∩ {α | r ≤ dist α θ₀}
  have hB : IsCompact B := hΘ.inter_right (isClosed_le continuous_const (continuous_id.dist
    continuous_const))
  have hBne : ∀ α ∈ B, α ≠ θ₀ := fun α hα h ↦ by
    have := hα.2
    simp only [h, mem_ofPred_eq, dist_self] at this
    linarith
  have hBK : ∀ α ∈ B, 0 < K α := fun α hα ↦ hK α hα.1 (hBne α hα)
  have hρ : ∀ α ∈ B, ∃ ρ > 0, Tendsto (fun n ↦ μ {ω | ∃ α₁ ∈ Θ, ∃ α₂ ∈ Θ,
      dist α₁ α₂ < ρ ∧ K α / 2 ≤ |U n α₁ ω - U n α₂ ω|}) l (𝓝 0) :=
    fun α hα ↦ hmod _ (half_pos (hBK α hα))
  choose! ρ hρpos hρlim using hρ
  obtain ⟨t, htB, hcover⟩ := hB.elim_nhds_subcover (fun α ↦ Metric.ball α (ρ α))
    fun α hα ↦ Metric.ball_mem_nhds α (hρpos α hα)
  -- outside these events, no parameter of the ball around `α ∈ t` has contrast at most `θ₀`'s
  set A₁ : E → ι → Set Ω := fun α n ↦ {ω | U n α ω - U n θ₀ ω ≤ K α - K α / 2}
  set A₂ : E → ι → Set Ω := fun α n ↦
    {ω | ∃ α₁ ∈ Θ, ∃ α₂ ∈ Θ, dist α₁ α₂ < ρ α ∧ K α / 2 ≤ |U n α₁ ω - U n α₂ ω|}
  have hsub' : ∀ n, {ω | r ≤ dist (θhat n ω) θ₀} ≤ᵐ[μ] ⋃ α ∈ t, (A₁ α n ∪ A₂ α n) := by
    intro n
    filter_upwards [hmin n] with ω ⟨hmem, hle⟩ hω
    obtain ⟨α, hαt, hα⟩ := mem_iUnion₂.1 (hcover ⟨hmem, hω⟩)
    refine mem_iUnion₂.2 ⟨α, hαt, ?_⟩
    by_contra hA
    simp only [A₁, A₂, mem_union, mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hA
    have h := hA.2 α (htB α hαt).1 (θhat n ω) hmem (by rwa [dist_comm, ← Metric.mem_ball])
    have := le_abs_self (U n α ω - U n (θhat n ω) ω)
    linarith
  have hlim : Tendsto (fun n ↦ ∑ α ∈ t, (μ (A₁ α n) + μ (A₂ α n))) l (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun α n ↦ μ (A₁ α n) + μ (A₂ α n)) (a := fun _ ↦ 0) t
      fun α hαt ↦ by
        have hα : α ∈ B := htB α hαt
        have := (hsub α hα.1 (hBne α hα) _ (half_pos (hBK α hα))).add (hρlim α hα)
        rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ (measure_mono_ae (hsub' n)).trans ((measure_biUnion_finset_le t _).trans
      (Finset.sum_le_sum fun α _ ↦ measure_union_le _ _))

end TauCeti
