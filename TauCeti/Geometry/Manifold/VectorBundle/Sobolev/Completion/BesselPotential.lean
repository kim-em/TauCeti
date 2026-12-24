/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Chart readings of sections in $`H^{\sigma,p}` and the $`L^2` Sobolev space of a bundle

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E` a smooth complex vector bundle over $`M`
with finite-dimensional model fibre $`V`. A smooth section $`u` of $`E` is read through finitely
many cutoffs $`\psi_i` in charts $`e_i`, trivializations $`t_i` with cutoffs $`\rho_i` and a basis
$`(b_k)` of $`V`, as the Schwartz functions
$`\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})` on $`\mathbb{R}^n`
({name}`Bundle.Trivialization.cutoffFrameCoeff`). Its $`H^{\sigma,p}` norms
$`\sum_i \sum_k \|\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})\|_{H^{\sigma,p}}`, for
$`1 < p < \infty`, and its norm in the $`L^2` Sobolev space $`H^\sigma(M; E)` of these readings
({name}`TauCeti.toSectionChartSobolevSpace`) control each other at a loss of orders.

The readings are supported in the fixed compact supports of the cutoffs $`\psi_i`, and for such
Schwartz functions the $`H^{\sigma,p}` norm controls the $`H^{\tau,q}` norm whenever
$`\tau \le \sigma` and $`\tau + n (1 / p - 1 / q) \le \sigma`
({name}`TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le`). Taking
$`q = 2` or $`p = 2` compares the two scales. This is the bundle form of
{name}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace` and
{name}`TauCeti.exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`, for
functions.

## Main results

* {forward}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace`:
  the $`L^2` Sobolev norm of order $`s` controls the $`H^{\tau,p}` norms of the readings when
  $`\tau + n (1 / 2 - 1 / p) \le s`.
* {forward}`TauCeti.exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`:
  the $`H^{\sigma,p}` norms of the readings control the $`L^2` Sobolev norm of order $`\tau` when
  $`\tau + n (1 / p - 1 / 2) \le \sigma`.

## References

* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.7.1 (embeddings of the spaces
  $`H^{s,p}`) and §3.3.2 (spaces of distributions with compact support on $`\mathbb{R}^n`).
-/

public section

noncomputable section

open Bundle OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-- *From the $`L^2` Sobolev scale of a bundle to $`H^{\tau,p}`.* For $`1 < p < \infty`,
$`\tau \le s` and $`\tau + n (1 / 2 - 1 / p) \le s`, the norm of a smooth section $`u` in the $`L^2`
Sobolev space $`H^s(M; E)` of the chart and frame readings controls
$`\sum_i \sum_k \|\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})\|_{H^{\tau,p}}`. -/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toSectionChartSobolevSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {s τ : ℝ} (hτs : τ ≤ s)
    (hδ : τ + n * ((2 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) ≤ s) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM τ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ ≤
        C * ‖toSectionChartSobolevSpace he ψ t ρ hρ b s u‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he i) (ψ i) ENNReal.one_lt_two ENNReal.ofNat_ne_top hp hp_top hτs hδ
  refine ⟨∑ i, ∑ _ : κ, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ (hC i _).trans ?_
  have hik := PiLp.norm_apply_le (sectionChartReading he ψ t ρ hρ b s u) (i, k)
  rw [sectionChartReading_apply] at hik
  exact mul_le_mul (le_abs_self _) hik (norm_nonneg _) (abs_nonneg _)

/-- *From $`H^{\sigma,p}` to the $`L^2` Sobolev scale of a bundle.* For $`1 < p < \infty`,
$`\tau \le \sigma` and $`\tau + n (1 / p - 1 / 2) \le \sigma`, the norm of a smooth section $`u` in
the $`L^2` Sobolev space $`H^\tau(M; E)` of the chart and frame readings is controlled by
$`\sum_i \sum_k \|\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})\|_{H^{\sigma,p}}`. -/
theorem exists_norm_toSectionChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {σ τ : ℝ} (hτσ : τ ≤ σ)
    (hδ : τ + n * (p.toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) ≤ σ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖toSectionChartSobolevSpace he ψ t ρ hρ b τ u‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he i) (ψ i) hp hp_top ENNReal.one_lt_two ENNReal.ofNat_ne_top hτσ hδ
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure]
  refine (PiLp.norm_le_sum_norm _).trans ?_
  simp only [sectionChartReading_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ (hC i _).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i))) (norm_nonneg _)

end TauCeti
