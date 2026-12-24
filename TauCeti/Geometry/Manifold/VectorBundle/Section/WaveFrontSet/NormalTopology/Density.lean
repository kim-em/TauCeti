/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Distribution densities on a manifold with wave front set in a cone, and their normal topology

Let $`M` be a manifold without boundary modelled on a finite-dimensional real inner product space
$`E`, and let $`\Gamma` be a set of covectors of $`M`, typically a closed cone of nonzero covectors.
A _distribution density_ on $`M` is a continuous linear functional $`T` on the compactly supported
smooth functions, seen as the sections ({name}`TauCeti.BundleTest`) of the trivial bundle
{name}`Bundle.Trivial` with fibre $`\mathbb{R}`. These are the objects that are
pushed forward along smooth maps
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward")}`TauCeti.BundleTest.cutoffPushforwardCLM`,
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward")}`TauCeti.BundleTest.pushforward`)
and tensored
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.TensorProduct")}`TauCeti.BundleTest.tensorProduct`).
This file defines Hörmander's space $`\mathcal{D}'_{\Gamma}` of the distribution densities on $`M`
whose wave front set lies in $`\Gamma`
({forward_lean}`TauCeti.BundleTest.DensityWaveFrontSpace Γ`), with its _normal topology_.

As for scalar distributions ({name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace`), the topology
is read in charts, and both are instances of the space
{name}`TauCeti.BundleTest.ChartWaveFrontSpace` of functionals with wave front set in $`\Gamma` and
the normal topology defined by readings in the preferred charts. A distribution density $`T` is read
in the preferred chart $`c_{\alpha}` at each point $`\alpha` as the complex distribution
$`T_{\alpha} : \varphi \mapsto T (\varphi \circ c_{\alpha})` on the chart target
({forward}`TauCeti.BundleTest.densityReading`), and $`\Gamma` is read there as the set
$`\Gamma_{\alpha}` of the pairs $`(c_{\alpha} y, \xi \circ D(c_{\alpha}^{-1})(c_{\alpha} y))` for
the covectors $`\xi \in \Gamma` at points $`y` of the chart domain
({name}`TauCeti.BundleDistribution.chartCone`). The wave front set of $`T_{\alpha}` lies in
$`\Gamma_{\alpha}` when that of $`T` lies in $`\Gamma`
({forward}`TauCeti.BundleTest.waveFrontSet_densityReading_subset_chartCone`), and a distribution
density is determined by its readings
({forward}`TauCeti.BundleTest.eq_of_forall_densityReading_eq`). These readings
({forward}`TauCeti.BundleTest.densityChartReadings`) define the normal topology of
$`\mathcal{D}'_{\Gamma}`: the coarsest topology making all the readings continuous into the
Euclidean spaces $`\mathcal{D}'_{\Gamma_{\alpha}}(c_{\alpha}(\operatorname{dom}(c_{\alpha})))` with
their normal topologies ({name}`TauCeti.WaveFrontSpace`). Its API, for instance the locality of
continuity in the charts
({name}`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM`), is that of
{name}`TauCeti.BundleTest.ChartWaveFrontSpace`.

## Main declarations

* {forward}`TauCeti.BundleTest.densityReading`: the reading $`T_{\alpha}` of a distribution density
  in the preferred chart at $`\alpha`, with
  {forward}`TauCeti.BundleTest.waveFrontSet_densityReading_subset_chartCone`.
* {forward}`TauCeti.BundleTest.restrictCLM_densityReading_eq_zero`: a distribution density vanishing
  on a set has readings vanishing over it.
* {forward}`TauCeti.BundleTest.eq_of_forall_densityReading_eq`: a distribution density is determined
  by its readings.
* {forward}`TauCeti.BundleTest.densityChartReadings`: these readings, bundled.
* {forward}`TauCeti.BundleTest.DensityWaveFrontSpace`: the space $`\mathcal{D}'_{\Gamma}` of
  distribution densities with its normal topology.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition, Springer,
  1990, §8.2 (the space $`\mathcal{D}'_{\Gamma}`, Definition 8.2.2, and its definition on a manifold
  through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace InnerProductSpace
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

open BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-! ### Readings in the preferred charts -/

/-- The *reading of a distribution density in the preferred chart* $`c_{\alpha}` at {lean}`α`: the
complex distribution $`\varphi \mapsto T (\varphi \circ c_{\alpha})` on the target of $`c_{\alpha}`,
the test function $`\varphi` being extended by zero through the chart. It is the component along
$`1` of {lean}`T` in the chart $`c_{\alpha}` and the trivial frame
({name}`Bundle.Trivialization.chartComponent`). -/
def densityReading (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    𝓓'(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℂ) :=
  (trivializationAt ℝ (Trivial M ℝ) α).chartComponent (scalarDensityChart I α)
    (contMDiffOn_baseSetChart _ α) (by simp) T 1

theorem densityReading_def (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading T α = (trivializationAt ℝ (Trivial M ℝ) α).chartComponent
      (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (by simp) T 1 :=
  (rfl)

@[simp]
theorem densityReading_zero (α : M) :
    densityReading (0 : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) α = 0 :=
  Trivialization.chartComponent_zero _ _ _ _ _

@[simp]
theorem densityReading_add (S T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading (S + T) α = densityReading S α + densityReading T α :=
  Trivialization.chartComponent_add _ _ _ _ _ _ _

@[simp]
theorem densityReading_sub (S T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading (S - T) α = densityReading S α - densityReading T α :=
  Trivialization.chartComponent_sub _ _ _ _ _ _ _

@[simp]
theorem densityReading_smul (a : ℝ) (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading (a • T) α = (a : ℂ) • densityReading T α :=
  Trivialization.chartComponent_smul _ _ _ _ _ _ _

/-- If a distribution density {lean}`S` on {lean}`M` vanishes on a set {lean}`O`, its reading in the
preferred chart $`c_{\alpha}` vanishes on every open set {lean}`B` of the chart target which
$`c_{\alpha}` reads in {lean}`O`. -/
theorem restrictCLM_densityReading_eq_zero {S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ}
    {O : Set M} (hS : IsVanishingOn ⇑S O) (α : M) {B : Opens E}
    (hB : ∀ w ∈ B, w ∈ (scalarDensityChart I α).target ∧ (scalarDensityChart I α).symm w ∈ O) :
    (Distribution.restrictCLM (densityReading S α) : 𝓓'(B, ℂ)) = 0 := by
  have h := Trivialization.isVanishingOn_chartComponent
    (t := trivializationAt ℝ (Trivial M ℝ) α) (scalarDensityChart I α)
    (contMDiffOn_baseSetChart _ α) (by simp) hS 1
  ext φ
  rw [Distribution.restrictCLM_apply, densityReading_def]
  refine h _ fun w hw ↦ ?_
  rw [TestFunction.coe_monoCLM_of_le le_rfl fun w hw ↦ (hB w hw).1] at hw
  exact hB w (φ.tsupport_subset hw)

/-- *A distribution density is determined by its readings in the preferred charts*: two
distribution densities whose readings agree in every preferred chart are equal. -/
theorem eq_of_forall_densityReading_eq {S T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ}
    (h : ∀ α, densityReading S α = densityReading T α) : S = T := by
  refine sub_eq_zero.1 (DFunLike.coe_injective ((dsupport_eq_empty_iff _).1
    (eq_empty_of_forall_notMem fun α ↦ notMem_dsupport_iff.2 ⟨_,
      (scalarDensityChart I α).open_source, mem_baseSetChart_source _ α, ?_⟩)))
  -- The local representative of `S - T` in the preferred chart at `α` vanishes.
  have hloc : Distribution.IsVanishingOn ((trivializationAt ℝ (Trivial M ℝ) α).chartDistributionCLM
      (scalarDensityChart I α) (contMDiffOn_baseSetChart _ α) (by simp) (S - T))
      (scalarDensityChart I α).target := fun φ _ ↦ by
    refine ContinuousLinearMap.ext_ring ?_
    have hφ := congrArg (fun R ↦ R φ) (h α)
    simp only [densityReading_def, Trivialization.chartComponent_apply] at hφ
    simpa [Trivialization.chartDistributionCLM_apply_apply, sub_eq_zero] using
      Complex.ofReal_injective hφ
  exact (Trivialization.isVanishingOn_of_isVanishingOn_chartDistributionCLM _
    (contMDiffOn_baseSetChart _ α) (by simp) (contMDiffOn_baseSetChart_symm _ α)
    (scalarDensityChart I α).open_target hloc).mono fun x hx ↦
      ⟨hx, (scalarDensityChart I α).map_source hx⟩

/-- *The wave front set of a reading.* The wave front set of the reading of a distribution density
{lean}`T` in the preferred chart at {lean}`α` lies in the reading there of the wave front set of
{lean}`T`. -/
theorem waveFrontSet_densityReading_subset_chartCone
    (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    (densityReading T α).waveFrontSet ⊆ chartCone I (waveFrontSet I T) α := by
  rintro ⟨z, ζ⟩ hp
  obtain ⟨hz, hζ, -⟩ := Distribution.mem_waveFrontSet_iff.1 hp
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (scalarDensityChart I α).source, scalarDensityChart I α y = z :=
    ⟨_, (scalarDensityChart I α).map_target hz, (scalarDensityChart I α).right_inv hz⟩
  -- The covector `ξ = ⟪ζ, ·⟫ ∘ D c_α(y)` at `y` is read in `c_α` as `ζ`.
  set ξ : TangentSpace I y →L[ℝ] ℝ :=
    toDual ℝ E ζ ∘L mfderiv I 𝓘(ℝ, E) (scalarDensityChart I α) y
  have hread : (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I (scalarDensityChart I α).symm
      (scalarDensityChart I α y)) = ζ :=
    (scalarDensityChart I α).toDual_symm_comp_mfderiv_symm_toDual_comp_mfderiv
      (contMDiffOn_baseSetChart _ α) (contMDiffOn_baseSetChart_symm _ α) hy ζ
  have hmem : (scalarDensityChart I α y, (toDual ℝ E).symm (ξ ∘L mfderiv 𝓘(ℝ, E) I
      (scalarDensityChart I α).symm (scalarDensityChart I α y))) ∈
      (densityReading T α).waveFrontSet ∪
        Distribution.dsupport (densityReading T α) ×ˢ {0} := by
    rw [hread]
    exact Or.inl hp
  have h := mem_waveFrontSet_or_of_mem_chartComponent (T := T)
    (t := trivializationAt ℝ (Trivial M ℝ) α) (contMDiffOn_baseSetChart _ α)
    (contMDiffOn_baseSetChart_symm _ α) (by simp) hy hmem
  refine mem_chartCone_iff.2 ⟨TotalSpace.mk y ξ, h.resolve_right fun h0 ↦ hζ ?_, hy,
    Prod.ext rfl ((readCovector_def _ _ _).trans hread)⟩
  rw [← hread, h0.1]
  exact (toDual ℝ E).symm.map_eq_zero_iff.2 (ContinuousLinearMap.zero_comp _)

/-! ### The space $`\mathcal{D}'_{\Gamma}` -/

variable (I) in
/-- The *readings of distribution densities in the preferred charts*
({name}`TauCeti.BundleTest.densityReading`), which define the normal topology of
{forward}`TauCeti.BundleTest.DensityWaveFrontSpace`. -/
def densityChartReadings : ChartReadings I ℝ (Trivial M ℝ) where
  read α :=
    { toFun T := densityReading T α
      map_add' S T := densityReading_add S T α
      map_smul' a T := by
        ext φ
        simp [Complex.real_smul] }
  waveFrontSet_read_subset := waveFrontSet_densityReading_subset_chartCone
  eq_of_forall_read_eq := eq_of_forall_densityReading_eq

@[simp]
theorem densityChartReadings_read (α : M) (T : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) :
    (densityChartReadings I).read α T = densityReading T α :=
  (rfl)

@[simp]
theorem densityReading_sum {ι : Type*} (s : Finset ι)
    (T : ι → BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) (α : M) :
    densityReading (∑ i ∈ s, T i) α = ∑ i ∈ s, densityReading (T i) α :=
  map_sum ((densityChartReadings I).read α) T s

/-- *Hörmander's space $`\mathcal{D}'_{\Gamma}`* of the distribution densities on {lean}`M` whose
wave front set lies in {lean}`Γ`, with the _normal topology_: the coarsest topology for which the
readings in the preferred charts ({name}`TauCeti.BundleTest.densityReading`) are continuous into the
Euclidean spaces $`\mathcal{D}'_{\Gamma_{\alpha}}` of the chart targets
({name}`TauCeti.BundleTest.ChartWaveFrontSpace.readingCLM`). -/
abbrev DensityWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  ChartWaveFrontSpace (densityChartReadings I) Γ

end TauCeti.BundleTest
