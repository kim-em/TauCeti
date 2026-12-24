/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Geometry.Manifold.Sobolev.Smooth
import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.MeasureTheory.Function.Lp.ContinuousFunctions
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev space $`H^0(M)` of a compact manifold is $`L^2(M, \mu)`

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n` and $`\psi_i` finitely many cutoffs in
charts $`e_i` whose readings $`\Psi_i = \psi_i \circ e_i` on $`M` add up to $`1`. The Sobolev space
$`H^s(M)` of this chart partition ({name}`TauCeti.chartSobolevSpace`) is the completion of the
smooth functions in the norm
$`\left(\sum_i \|\psi_i \cdot (u \circ e_i^{-1})\|_{H^s}^2\right)^{1/2}`. Let $`\mu` be a finite
measure on $`M` with a smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), such as a
Riemannian volume. This file shows that at order $`s = 0` the chart norm and the $`L^2(\mu)` norm
are equivalent on smooth functions:

$`c \|u\|_{L^2(\mu)} \le \left(\sum_i \|\psi_i \cdot (u \circ e_i^{-1})\|_{L^2}^2\right)^{1/2} \le C \|u\|_{L^2(\mu)}`

({forward}`TauCeti.exists_norm_chartReading_zero_le_norm_toLp` and
{forward}`TauCeti.exists_norm_toLp_le_norm_chartReading_zero`). Since the smooth functions are dense
in both spaces ({name}`ContMDiffMap.denseRange_toL2`), the identity of smooth functions extends to
an isomorphism of Banach spaces $`H^0(M) \simeq L^2(M, \mu)`
({forward}`TauCeti.chartSobolevSpaceZeroEquivLp`). It is not an isometry: the chart norm depends on
the partition, while the $`L^2(\mu)` norm depends on $`\mu`.

The $`L^2(\mu)` inner product $`\int \langle u, v \rangle \, d\mu` is the one in which formal
adjoints are taken, so this isomorphism lets the formal adjoint of an operator on smooth functions
act on the Hilbert space $`H^0(M)` of the chart partition, as needed to describe the cokernel of an
elliptic operator. For $`s \ge 0` the space $`H^s(M)` is a subspace of $`L^2(M, \mu)`
({forward}`TauCeti.chartSobolevToLp`, injective by {forward}`TauCeti.chartSobolevToLp_injective`).
These subspaces decrease as $`s` grows ({forward}`TauCeti.range_chartSobolevToLp_subset`), and the
classes of smooth functions are exactly the elements of all of them
({forward}`TauCeti.exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp`). If $`Q` is a formal
adjoint of $`P` for $`\mu`, then any extensions of $`P` and $`Q` to the Sobolev scale are adjoint
for the $`L^2` inner product
({forward}`TauCeti.inner_chartSobolevToLp_eq_of_forall_integral_inner_eq`).

The bounds are local, and hold in every $`L^p`
({forward}`TauCeti.exists_eLpNorm_cutoffPushforwardSchwartz_le`,
{forward}`TauCeti.exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le`). In a chart $`e` where $`\mu` is
$`\rho(y) dy`, the density $`\rho` is bounded above and below by positive constants on the compact
support $`K` of the cutoff $`\psi`, so $`dy` and $`\rho dy` dominate each other on $`K`. For the
upper bound, the reading $`\psi \cdot (u \circ e^{-1})` is supported in $`K`, where its $`L^p(dy)`
norm is controlled by its $`L^p(\rho dy)` norm, which is the $`L^p(\mu)` norm of
$`(\psi \circ e) u`, at most $`\sup |\psi|` times that of $`u`. The same argument bounds every
continuous function on $`\mathbb{R}^n` supported in $`K` and dominated on the chart source by a
function on $`M` ({forward}`TauCeti.exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le`). For the lower
bound, $`u = \sum_i \Psi_i u`, and the $`L^p(\mu)` norm of $`\Psi_i u` is the $`L^p(\rho dy)` norm
of the reading $`\psi_i \cdot (u \circ e_i^{-1})`, supported in $`K`, where it is controlled by its
$`L^p(dy)` norm.

## Main results

* {forward}`TauCeti.exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le`: a continuous function on a
  compact subset of a chart target, dominated on the chart source by a function $`g` on $`M`, is
  bounded in $`L^p` by $`g`.
* {forward}`TauCeti.exists_eLpNorm_cutoffPushforwardSchwartz_le`,
  {forward}`TauCeti.exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le`: reading a function in a chart
  through a cutoff is bounded in $`L^p`, in both directions.
* {forward}`TauCeti.exists_norm_chartReading_zero_le_norm_toLp`: the chart norm of order $`0` is
  bounded by the $`L^2(\mu)` norm.
* {forward}`TauCeti.exists_norm_toLp_le_norm_chartReading_zero`: for a chart partition, the
  $`L^2(\mu)` norm is bounded by the chart norm of order $`0`.
* {forward}`TauCeti.chartSobolevSpaceZeroEquivLp`: the isomorphism $`H^0(M) \simeq L^2(M, \mu)`
  extending the identity of smooth functions
  ({forward}`TauCeti.chartSobolevSpaceZeroEquivLp_toChartSobolevSpace`).
* {forward}`TauCeti.chartSobolevToLp`: the injection $`H^s(M) \to L^2(M, \mu)` for $`s \ge 0`, a
  compact operator for $`s > 0` ({forward}`TauCeti.isCompactOperator_chartSobolevToLp`).
* {forward}`TauCeti.range_chartSobolevToLp_subset`: the images of the $`H^s(M)` in $`L^2(M, \mu)`
  decrease.
* {forward}`TauCeti.exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp`: an element of
  $`L^2(M, \mu)` is smooth exactly when it lies in the image of every $`H^s(M)`, $`s \ge 0`.
* {forward}`TauCeti.inner_chartSobolevToLp_eq_of_forall_integral_inner_eq`: extensions of formally
  adjoint operators are adjoint in $`L^2(\mu)`.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds, defined through a partition of unity and charts).
-/

public section

noncomputable section

open Set MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal NNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-! ### Comparisons in one chart -/

section Chart

variable [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include hμ he in
/-- *Functions on a chart dominated by a function on {lean}`M` are bounded in $`L^p`.* For a measure
{lean}`μ` with smooth positive density, a compact subset {lean}`K` of the target of a chart
{lean}`e` and a constant {lean}`D`, there is a constant $`C` such that every continuous function
$`f` on $`\mathbb{R}^n` supported in {lean}`K` with $`\|f (e x)\| \le D \|g x\|` on the chart
source, for a function $`g` on {lean}`M`, satisfies $`\|f\|_{L^p} \le C \|g\|_{L^p(\mu)}`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKe : K ⊆ e.target)
    (D : ℝ) (p : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ (f : CoordinateSpace n → F) (g : M → G), Continuous f →
      Function.support f ⊆ K → (∀ x ∈ e.source, ‖f (e x)‖ ≤ D * ‖g x‖) →
        eLpNorm f p volume ≤ C * eLpNorm g p μ := by
  obtain ⟨a, -, ha, -, hle, -⟩ := hμ.exists_measure_le_smul he hK hKe
  have he' : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  refine ⟨(a ^ (1 / p).toReal).toNNReal * D.toNNReal, fun f g hf hfK hfg ↦ ?_⟩
  have hf' : AEStronglyMeasurable f ((μ.restrict e.source).map e) := hf.aestronglyMeasurable
  have hfe : ∀ᵐ x ∂μ.restrict e.source, ‖(f ∘ e) x‖ ≤ D * ‖g x‖ :=
    (ae_restrict_iff' e.open_source.measurableSet).2 (.of_forall hfg)
  calc eLpNorm f p volume = eLpNorm f p (volume.restrict K) :=
        (eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hfK).symm
    _ ≤ a ^ (1 / p).toReal • eLpNorm f p ((μ.restrict e.source).map e) :=
        eLpNorm_le_of_measure_le_smul hle
    _ = a ^ (1 / p).toReal • eLpNorm (f ∘ e) p (μ.restrict e.source) := by
        rw [eLpNorm_map_measure hf' he']
    _ ≤ a ^ (1 / p).toReal • (ENNReal.ofReal D * eLpNorm g p (μ.restrict e.source)) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf'.comp_aemeasurable he') hfe p
    _ ≤ a ^ (1 / p).toReal • (ENNReal.ofReal D * eLpNorm g p μ) := by
        grw [eLpNorm_restrict_le g p μ e.source]
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal
          (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ha), ENNReal.ofNNReal_toNNReal,
          smul_eq_mul, mul_assoc]

include hμ in
/-- *Reading a function in a chart is bounded in $`L^p`.* For a measure {lean}`μ` with smooth
positive density and a cutoff {lean}`ψ` in a chart {lean}`e`, the $`L^p` norm of the reading
$`\psi \cdot (u \circ e^{-1})` of a smooth function $`u` is bounded by a constant times the
$`L^p(\mu)` norm of $`u`. -/
theorem exists_eLpNorm_cutoffPushforwardSchwartz_le (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (p : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      eLpNorm (e.cutoffPushforwardSchwartz he ψ u) p volume ≤ C * eLpNorm u p μ := by
  obtain ⟨A, hA⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_of_norm_apply_le hμ he
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset A p (F := ℂ) (G := ℂ)
  refine ⟨C, fun u ↦ hC _ _ (e.cutoffPushforwardSchwartz he ψ u).continuous
    (support_cutoffPushforwardSchwartz_subset he ψ u) fun x hx ↦ ?_⟩
  -- On the chart source, `|F ∘ e| ≤ A |u|`.
  rw [cutoffPushforwardSchwartz_apply, e.left_inv hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)

include hμ in
/-- *A function is bounded in $`L^p` by its reading in a chart.* For a measure {lean}`μ` with smooth
positive density and a cutoff {lean}`ψ` in a chart {lean}`e`, the $`L^p(\mu)` norm of
$`(\psi \circ e) \cdot u`, for a smooth function $`u` on {lean}`M`, is bounded by a constant times
the $`L^p` norm of the reading $`\psi \cdot (u \circ e^{-1})`. -/
theorem exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (p : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      eLpNorm (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e.cutoffPullback he ψ 1)) u) p μ ≤
        C * eLpNorm (e.cutoffPushforwardSchwartz he ψ u) p volume := by
  obtain ⟨-, b, -, hb, -, hle⟩ :=
    hμ.exists_measure_le_smul he ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  have he' : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  refine ⟨(b ^ (1 / p).toReal).toNNReal, fun u ↦ ?_⟩
  set F := e.cutoffPushforwardSchwartz he ψ u
  set G := LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e.cutoffPullback he ψ 1)) u
  have hG (x : M) : G x = (e.cutoffPullback he ψ 1 x : ℂ) * u x := by
    simp [G]
  have hGsupp : Function.support G ⊆ e.source := fun x hx ↦ by
    by_contra h
    exact hx (by rw [hG, cutoffPullback_apply_of_notMem he _ _ h, Complex.ofReal_zero, zero_mul])
  calc eLpNorm G p μ = eLpNorm G p (μ.restrict e.source) :=
        (eLpNorm_restrict_eq_of_support_subset
          G.contMDiff.continuous.aestronglyMeasurable hGsupp).symm
    _ = eLpNorm (F ∘ e) p (μ.restrict e.source) := by
        refine eLpNorm_congr_ae ((ae_restrict_iff' e.open_source.measurableSet).2
          (.of_forall fun x hx ↦ ?_))
        rw [hG, Function.comp_apply, cutoffPushforwardSchwartz_apply_eq_of_mem he ψ u hx]
    _ = eLpNorm F p ((μ.restrict e.source).map e) :=
        (eLpNorm_map_measure F.continuous.aestronglyMeasurable he').symm
    _ = eLpNorm F p (((μ.restrict e.source).map e).restrict (tsupport ψ)) :=
        (eLpNorm_restrict_eq_of_support_subset F.continuous.aestronglyMeasurable
          (support_cutoffPushforwardSchwartz_subset he ψ u)).symm
    _ ≤ b ^ (1 / p).toReal • eLpNorm F p volume := eLpNorm_le_of_measure_le_smul hle
    _ = _ := by
        rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hb),
          smul_eq_mul]

end Chart

/-! ### Comparison of the norms on a compact manifold -/

variable [CompactSpace M] [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-- *The chart norm of order $`0` is bounded by the $`L^2(\mu)` norm.* For a measure {lean}`μ` with
a smooth positive density and finitely many cutoffs $`\psi_i` in charts $`e_i`, there is a constant
$`C` such that every smooth $`u` on {lean}`M` satisfies

$`\left(\sum_i \|\psi_i \cdot (u \circ e_i^{-1})\|_{L^2}^2\right)^{1/2} \le C \|u\|_{L^2(\mu)}`. -/
theorem exists_norm_chartReading_zero_le_norm_toLp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖chartReading he ψ 0 u‖ ≤ C * ‖ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)‖ := by
  choose C hC using fun i ↦ exists_eLpNorm_cutoffPushforwardSchwartz_le hμ (he i) (ψ i) 2
  refine ⟨∑ i, (C i : ℝ), fun u ↦ ?_⟩
  have hu := (ContinuousMap.memLp (p := 2) (μ := μ) ℂ (ContinuousMap.ofClass u)).eLpNorm_ne_top
  rw [ContinuousMap.norm_toLp, Finset.sum_mul]
  refine (PiLp.norm_le_sum_norm _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [chartReading_apply, SchwartzMap.norm_toBesselPotentialSpaceCLM_zero, ← ENNReal.coe_toReal,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hu) (hC i u)

/-- *The $`L^2(\mu)` norm is bounded by the chart norm of order $`0`.* For a measure {lean}`μ` with
a smooth positive density and cutoffs $`\psi_i` in charts $`e_i` whose readings on {lean}`M` add up
to $`1`, there is a constant $`C` such that every smooth $`u` on {lean}`M` satisfies

$`\|u\|_{L^2(\mu)} \le C \left(\sum_i \|\psi_i \cdot (u \circ e_i^{-1})\|_{L^2}^2\right)^{1/2}`. -/
theorem exists_norm_toLp_le_norm_chartReading_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)‖ ≤ C * ‖chartReading he ψ 0 u‖ := by
  choose C hC using fun i ↦ exists_eLpNorm_mulLeft_ofReal_cutoffPullback_le hμ (he i) (ψ i) 2
  refine ⟨∑ i, (C i : ℝ), fun u ↦ ?_⟩
  -- `u = ∑ᵢ Ψᵢ u` with `Ψᵢ = ψᵢ ∘ eᵢ`.
  have hsum : (u : M → ℂ) = ∑ i, fun x ↦ ((e i).cutoffPullback (he i) (ψ i) 1 x : ℂ) * u x := by
    ext x
    rw [Finset.sum_apply, ← Finset.sum_mul, ← Complex.ofReal_sum, hψ x, Complex.ofReal_one,
      one_mul]
  have hpiece (i : ι) : eLpNorm (fun x ↦ ((e i).cutoffPullback (he i) (ψ i) 1 x : ℂ) * u x) 2 μ =
      eLpNorm (LinearMap.mulLeft ℂ
        (ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)) u) 2 μ := by
    congr 1
    ext x
    simp
  have hw (i : ι) : eLpNorm ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u) 2 volume ≠ ⊤ :=
    ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u).memLp 2 two_ne_zero volume |>.eLpNorm_ne_top
  have hle : eLpNorm u 2 μ ≤
      ∑ i, C i * eLpNorm ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u) 2 volume := by
    calc eLpNorm u 2 μ
        = eLpNorm (∑ i, fun x ↦ ((e i).cutoffPullback (he i) (ψ i) 1 x : ℂ) * u x) 2 μ := by
          rw [← hsum]
      _ ≤ _ := (eLpNorm_sum_le one_le_two).trans
          (Finset.sum_le_sum fun i _ ↦ (hpiece i).trans_le (hC i u))
  rw [ContinuousMap.norm_toLp, Finset.sum_mul]
  refine (ENNReal.toReal_mono
    (ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hw i)) hle).trans ?_
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hw i)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← SchwartzMap.norm_toBesselPotentialSpaceCLM_zero,
    ← chartReading_apply]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i) (C i).coe_nonneg

/-! ### The isomorphism $`H^0(M) \simeq L^2(M, \mu)` -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

variable (μ) in
/-- *$`H^0(M)` is $`L^2(M, \mu)`.* For a chart partition of a compact manifold, whose cutoffs read
on {lean}`M` add up to $`1`, and a finite measure {lean}`μ` with a smooth positive density, the
Sobolev space $`H^0(M)` of the partition is isomorphic as a Banach space to $`L^2(M, \mu)`, through
the isomorphism that sends the chart readings of a smooth function to its class in $`L^2(M, \mu)`
({forward}`TauCeti.chartSobolevSpaceZeroEquivLp_toChartSobolevSpace`). -/
def chartSobolevSpaceZeroEquivLp (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) :
    chartSobolevSpace he ψ 0 ≃L[ℂ] Lp ℂ 2 μ :=
  (LinearEquiv.refl ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯).extend
    (toChartSobolevSpace he ψ 0) (ContMDiffMap.toL2 μ)
    (chartReading he ψ 0).denseRange_toRangeClosure
    (by simpa using exists_norm_toLp_le_norm_chartReading_zero he ψ hμ hψ)
    (ContMDiffMap.denseRange_toL2 μ)
    (by simpa using exists_norm_chartReading_zero_le_norm_toLp he ψ hμ)

@[simp]
theorem chartSobolevSpaceZeroEquivLp_toChartSobolevSpace
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ (toChartSobolevSpace he ψ 0 u) =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) := by
  rw [chartSobolevSpaceZeroEquivLp, LinearEquiv.extend_eq, LinearEquiv.refl_apply,
    ContMDiffMap.toL2_apply]

@[simp]
theorem chartSobolevSpaceZeroEquivLp_symm_toLp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ).symm (ContinuousMap.toLp 2 μ ℂ
        (ContinuousMap.ofClass u)) =
      toChartSobolevSpace he ψ 0 u := by
  rw [← chartSobolevSpaceZeroEquivLp_toChartSobolevSpace he ψ hμ hψ u,
    ContinuousLinearEquiv.symm_apply_apply]

/-! ### The Sobolev spaces of nonnegative order in $`L^2(M, \mu)` -/

section ToLp

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)

variable (μ) in
/-- For $`s \ge 0`, the Sobolev space $`H^s(M)` of a chart partition as a subspace of
$`L^2(M, \mu)`: the inclusion $`H^s(M) \subseteq H^0(M)` followed by the isomorphism
$`H^0(M) \simeq L^2(M, \mu)`. It is injective ({forward}`TauCeti.chartSobolevToLp_injective`) and
sends the chart readings of a smooth function to its class in $`L^2`
({forward}`TauCeti.chartSobolevToLp_toChartSobolevSpace`). -/
def chartSobolevToLp {s : ℝ} (hs : 0 ≤ s) : chartSobolevSpace he ψ s →L[ℂ] Lp ℂ 2 μ :=
  (chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ : chartSobolevSpace he ψ 0 →L[ℂ] Lp ℂ 2 μ) ∘L
    chartSobolevInclusion he ψ hs

/-- {name}`TauCeti.chartSobolevToLp` is the inclusion $`H^s(M) \subseteq H^0(M)` followed by
$`H^0(M) \simeq L^2(M, \mu)`. -/
theorem chartSobolevToLp_apply {s : ℝ} (hs : 0 ≤ s) (x : chartSobolevSpace he ψ s) :
    chartSobolevToLp μ he ψ hμ hψ hs x =
      chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ (chartSobolevInclusion he ψ hs x) :=
  (rfl)

/-- The isomorphism $`L^2(M, \mu) \simeq H^0(M)` sends the image in $`L^2(M, \mu)` of an element of
$`H^s(M)`, $`s \ge 0`, to its inclusion in $`H^0(M)`. -/
@[simp]
theorem chartSobolevSpaceZeroEquivLp_symm_chartSobolevToLp {s : ℝ} (hs : 0 ≤ s)
    (x : chartSobolevSpace he ψ s) :
    (chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ).symm (chartSobolevToLp μ he ψ hμ hψ hs x) =
      chartSobolevInclusion he ψ hs x := by
  rw [chartSobolevToLp_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- {name}`TauCeti.chartSobolevToLp` sends the chart readings of a smooth function to its class in
$`L^2`.
-/
@[simp]
theorem chartSobolevToLp_toChartSobolevSpace {s : ℝ} (hs : 0 ≤ s)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevToLp μ he ψ hμ hψ hs (toChartSobolevSpace he ψ s u) =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) := by
  simp [chartSobolevToLp]

/-- On $`H^0(M)`, {name}`TauCeti.chartSobolevToLp` is the isomorphism $`H^0(M) \simeq L^2(M, \mu)`.
-/
@[simp]
theorem chartSobolevToLp_zero :
    chartSobolevToLp μ he ψ hμ hψ (le_refl (0 : ℝ)) =
      (chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ : chartSobolevSpace he ψ 0 →L[ℂ] Lp ℂ 2 μ) := by
  rw [chartSobolevToLp, chartSobolevInclusion_self, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id]

/-- {name}`TauCeti.chartSobolevToLp` is compatible with the inclusions: for $`0 \le r \le s`, the
image in $`L^2(M, \mu)` of the inclusion in $`H^r(M)` of $`x \in H^s(M)` is the image of {lean}`x`.
-/
@[simp]
theorem chartSobolevToLp_chartSobolevInclusion {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s)
    (x : chartSobolevSpace he ψ s) :
    chartSobolevToLp μ he ψ hμ hψ hr (chartSobolevInclusion he ψ h x) =
      chartSobolevToLp μ he ψ hμ hψ (hr.trans h) x := by
  rw [chartSobolevToLp_apply, chartSobolevToLp_apply,
    chartSobolevInclusion_chartSobolevInclusion_apply]

/-- For $`s \ge 0`, an element of $`H^s(M)` is determined by its image in $`L^2(M, \mu)`. -/
theorem chartSobolevToLp_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (chartSobolevToLp μ he ψ hμ hψ hs) :=
  (chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ).injective.comp
    (chartSobolevInclusion_injective he ψ hs)

/-- For $`r \le 0 \le s`, the image in $`L^2(M, \mu)` of $`H^s(M)`, read in $`H^r(M)` through the
isomorphism $`L^2(M, \mu) \simeq H^0(M)` and the inclusion $`H^0(M) \subseteq H^r(M)`, is the
inclusion $`H^s(M) \subseteq H^r(M)`. -/
theorem chartSobolevInclusion_comp_chartSobolevSpaceZeroEquivLp_symm_comp_chartSobolevToLp
    {r s : ℝ} (hr : r ≤ 0) (hs : 0 ≤ s) :
    (chartSobolevInclusion he ψ hr ∘L
        ((chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ).symm :
          Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he ψ 0)) ∘L chartSobolevToLp μ he ψ hμ hψ hs =
      chartSobolevInclusion he ψ (hr.trans hs) :=
  ContinuousLinearMap.ext fun x ↦ by simp

/-- For $`r \le 0`, reading $`L^2(M, \mu)` in $`H^r(M)` through the isomorphism
$`L^2(M, \mu) \simeq H^0(M)` and the inclusion $`H^0(M) \subseteq H^r(M)` is injective. -/
theorem chartSobolevInclusion_comp_chartSobolevSpaceZeroEquivLp_symm_injective {r : ℝ}
    (hr : r ≤ 0) :
    Function.Injective (chartSobolevInclusion he ψ hr ∘L
      ((chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ).symm :
        Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he ψ 0)) :=
  (chartSobolevInclusion_injective he ψ hr).comp
    (chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ).symm.injective

/-- *The Sobolev spaces are nested in $`L^2`.* For $`0 \le s \le t`, the image of $`H^t(M)` in
$`L^2(M, \mu)` is contained in that of $`H^s(M)`. -/
theorem range_chartSobolevToLp_subset {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    range (chartSobolevToLp μ he ψ hμ hψ (hs.trans hst)) ⊆
      range (chartSobolevToLp μ he ψ hμ hψ hs) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨chartSobolevInclusion he ψ hst x, chartSobolevToLp_chartSobolevInclusion ..⟩

/-- Equal Sobolev orders have equal images in $`L^2(M, \mu)`, for orders that are equal but not
definitionally so, such as $`t + 0 \cdot m` and $`t`. -/
theorem range_chartSobolevToLp_congr {s s' : ℝ} (h : s = s') (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    range (chartSobolevToLp μ he ψ hμ hψ hs) = range (chartSobolevToLp μ he ψ hμ hψ hs') := by
  subst h
  rfl

/-- *Smooth functions are the elements of every Sobolev space.* An element of $`L^2(M, \mu)` is the
class of a smooth function exactly when it lies in the image of $`H^s(M)` for every $`s \ge 0`. -/
theorem exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp (f : Lp ℂ 2 μ) :
    (∃ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) = f) ↔
      ∀ s (hs : 0 ≤ s), f ∈ range (chartSobolevToLp μ he ψ hμ hψ hs) := by
  refine ⟨fun ⟨u, hu⟩ s hs ↦ ⟨toChartSobolevSpace he ψ s u, by
    rw [chartSobolevToLp_toChartSobolevSpace, hu]⟩, fun h ↦ ?_⟩
  -- The element `x` of `H⁰(M)` of `f` lies in the image of every `H^s(M)`, so it is smooth.
  set x := (chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ).symm f with hx
  obtain ⟨u, hu⟩ := (mem_range_toChartSobolevSpace_iff he ψ hψ x).2 fun s hs ↦ by
    obtain ⟨y, hy⟩ := h s hs
    refine ⟨y, (chartSobolevSpaceZeroEquivLp μ he ψ hμ hψ).injective ?_⟩
    rw [← chartSobolevToLp_apply, hy, hx, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨u, ?_⟩
  rw [← chartSobolevSpaceZeroEquivLp_toChartSobolevSpace he ψ hμ hψ, hu, hx,
    ContinuousLinearEquiv.apply_symm_apply]

/-- *The Rellich theorem in $`L^2`.* For $`s > 0`, the inclusion $`H^s(M) \subseteq L^2(M, \mu)` is
a compact operator. -/
theorem isCompactOperator_chartSobolevToLp {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (chartSobolevToLp μ he ψ hμ hψ hs.le) :=
  (isCompactOperator_chartSobolevInclusion he ψ hs).clm_comp _

/-- *Formal adjoints are adjoint in $`L^2`.* Let {lean}`Q` be a formal adjoint of {lean}`P` for
{lean}`μ`: $`\int \langle P(u), v \rangle \, d\mu = \int \langle u, Q(v) \rangle \, d\mu` for all
smooth $`u`, $`v`. If $`A : H^s(M) \to H^t(M)` and $`B : H^{s'}(M) \to H^{t'}(M)` are continuous
extensions of {lean}`P` and {lean}`Q`, all four orders being nonnegative, then
$`\langle A(x), y \rangle = \langle x, B(y) \rangle` in $`L^2(M, \mu)` for all $`x \in H^s(M)` and
$`y \in H^{s'}(M)`. For a formally self-adjoint operator {lean}`P` of order $`m \ge 0`, extended to
$`H^m(M) \to H^0(M)`, this says that its realization in $`L^2(M, \mu)` with domain $`H^m(M)` is
symmetric. -/
theorem inner_chartSobolevToLp_eq_of_forall_integral_inner_eq
    {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ)
    {s t s' t' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 0 ≤ s') (ht' : 0 ≤ t')
    {A : chartSobolevSpace he ψ s →L[ℂ] chartSobolevSpace he ψ t}
    (hA : ∀ u, A (toChartSobolevSpace he ψ s u) = toChartSobolevSpace he ψ t (P u))
    {B : chartSobolevSpace he ψ s' →L[ℂ] chartSobolevSpace he ψ t'}
    (hB : ∀ v, B (toChartSobolevSpace he ψ s' v) = toChartSobolevSpace he ψ t' (Q v))
    (x : chartSobolevSpace he ψ s) (y : chartSobolevSpace he ψ s') :
    inner ℂ (chartSobolevToLp μ he ψ hμ hψ ht (A x)) (chartSobolevToLp μ he ψ hμ hψ hs' y) =
      inner ℂ (chartSobolevToLp μ he ψ hμ hψ hs x) (chartSobolevToLp μ he ψ hμ hψ ht' (B y)) := by
  -- Both sides are continuous in `x` and `y`, and agree on smooth functions.
  refine (chartReading he ψ s).denseRange_toRangeClosure.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  refine (chartReading he ψ s').denseRange_toRangeClosure.induction_on y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp only [hA, hB, chartSobolevToLp_toChartSobolevSpace, ← ContMDiffMap.toL2_apply,
    ContMDiffMap.inner_toL2, hPQ]

end ToLp

end TauCeti
