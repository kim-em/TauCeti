/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Sobolev.BesselPotential.CompactlySupported
import scripts.DocRoles

set_option doc.verso true

/-!
# Chart readings in $`H^{\sigma,p}` and the $`L^2` Sobolev space of a manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, and let $`\psi_i` be finitely many cutoffs in
charts $`e'_i` of the maximal atlas. A smooth function $`u` on $`M` is read in the $`i`-th chart as
the Schwartz function $`\psi_i \cdot (u \circ e'^{-1}_i)`
({name}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`). Its $`H^{\sigma,p}` norms
$`\sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{H^{\sigma,p}}`, for $`1 < p < \infty`, and its norm
in the $`L^2` Sobolev space $`H^{\sigma}` of the chart readings
({name}`TauCeti.toChartSobolevSpace`) control each other at a loss of orders.

The readings are supported in the fixed compact supports of the cutoffs, and for such Schwartz
functions the $`H^{\sigma,p}` norm controls the $`H^{\tau,q}` norm whenever $`\tau \le \sigma` and
$`\tau + n (1 / p - 1 / q) \le \sigma`
({name}`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset`).
Taking $`q = 2` or $`p = 2` compares the two scales, at a loss of $`n` orders whenever $`1 < p`
({forward}`TauCeti.natCast_mul_inv_sub_inv_le_natCast`).

## Main results

* {forward}`TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le`: in one
  chart, the $`H^{\sigma,p}` norm of the reading controls its $`H^{\tau,q}` norm.
* {forward}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace`: the
  $`L^2` Sobolev norm of order $`t` controls the $`H^{\tau,p}` norms of the readings when
  $`\tau + n (1 / 2 - 1 / p) \le t`.
* {forward}`TauCeti.exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`: the
  $`H^{\sigma,p}` norms of the readings control the $`L^2` Sobolev norm of order $`\tau` when
  $`\tau + n (1 / p - 1 / 2) \le \sigma`.

## References

* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.7.1 (embeddings of the spaces
  $`H^{s,p}`) and §3.3.2 (spaces of distributions with compact support on $`\mathbb{R}^n`).
-/

public section

noncomputable section

open OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-- In a chart, the $`H^{\sigma,p}` norm of the reading $`\psi \cdot (u \circ e^{-1})` controls its
$`H^{\tau,q}` norm, for $`\tau \le \sigma` and $`\tau + n (1 / p - 1 / q) \le \sigma`: the readings
are supported in the compact support of {lean}`ψ`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q)
    (hq_top : q ≠ ⊤) {σ τ : ℝ} (hτσ : τ ≤ σ) (hδ : τ + n * (p.toReal⁻¹ - q.toReal⁻¹) ≤ σ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM τ q (e.cutoffPushforwardSchwartz he ψ u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM σ p (e.cutoffPushforwardSchwartz he ψ u)‖ :=
  (SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset (F := ℂ)
    ψ.hasCompactSupport.isCompact hp hp_top hq hq_top hτσ
    (by rwa [finrank_euclideanSpace_fin])).imp fun _ hC u ↦
      hC _ (support_cutoffPushforwardSchwartz_subset he ψ u)

/-- The exponent conditions under which the comparisons below lose {lean}`n` orders:
$`n (1 / 2 - 1 / p) \le n` and $`n (1 / p - 1 / 2) \le n` for $`1 \le p`. -/
theorem natCast_mul_inv_sub_inv_le_natCast {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) ≤ n ∧
      (n : ℝ) * (p.toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hp1 : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
  rw [ENNReal.toReal_ofNat]
  constructor
  · nlinarith [mul_nonneg hn hp0]
  · nlinarith [mul_le_mul_of_nonneg_left hp1 hn]

variable {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))

/-- *From the $`L^2` Sobolev scale to $`H^{\tau,p}`.* For $`1 < p < \infty`, $`\tau \le t` and
$`\tau + n (1 / 2 - 1 / p) \le t`, the norm of $`u` in the $`L^2` Sobolev space $`H^t` of the chart
readings controls $`\sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{H^{\tau,p}}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {t τ : ℝ} (hτt : τ ≤ t)
    (hδ : τ + n * ((2 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) ≤ t) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM τ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ ≤
        C * ‖toChartSobolevSpace he' ψ t u‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he' i) (ψ i) ENNReal.one_lt_two ENNReal.ofNat_ne_top hp hp_top hτt hδ
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (hC i u).trans ?_
  rw [← chartReading_apply]
  exact mul_le_mul (le_abs_self _) (PiLp.norm_apply_le _ i) (norm_nonneg _) (abs_nonneg _)

/-- *From $`H^{\sigma,p}` to the $`L^2` Sobolev scale.* For $`1 < p < \infty`, $`\tau \le \sigma`
and $`\tau + n (1 / p - 1 / 2) \le \sigma`, the norm of $`u` in the $`L^2` Sobolev space $`H^{\tau}`
of the chart readings is controlled by
$`\sum_i \|\psi_i \cdot (u \circ e'^{-1}_i)\|_{H^{\sigma,p}}`. -/
theorem exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {σ τ : ℝ} (hτσ : τ ≤ σ)
    (hδ : τ + n * (p.toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) ≤ σ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖toChartSobolevSpace he' ψ τ u‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he' i) (ψ i) hp hp_top ENNReal.one_lt_two ENNReal.ofNat_ne_top hτσ hδ
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure]
  refine (PiLp.norm_le_sum_norm _).trans ?_
  simp only [chartReading_apply]
  calc _ ≤ ∑ i, (∑ j, |C j|) * ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ :=
        Finset.sum_le_sum fun i _ ↦ (hC i u).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j))
            (Finset.mem_univ i))) (norm_nonneg _))
    _ = _ := Finset.mul_sum ..|>.symm

end TauCeti
