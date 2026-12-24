/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the pushforward of distribution densities in the normal topology

Let $`f : X \to Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, let $`\chi` be a compactly supported smooth function on $`X`, and let
$`\Gamma` be a cone of nonzero covectors of $`X`, closed in the complement of the zero section. A
distribution density $`T` on $`X` is pushed forward along $`f` with the cutoff $`\chi` as
$`f_*(\chi T) : s \mapsto T(\chi (s \circ f))` ({name}`TauCeti.BundleTest.cutoffPushforwardCLM`). If
the wave front set of $`T` lies in $`\Gamma`, that of $`f_*(\chi T)` lies in the fixed cone

$`f_*(\Gamma, \operatorname{supp} \chi) = \{(f(x), \eta) \mid x \in \operatorname{supp} \chi, (x, \eta \circ D f(x)) \in \Gamma, \text{ or } \eta \neq 0 \text{ and } \eta \circ D f(x) = 0\}`

({name}`ContMDiffMap.covectorPushforward`,
{name}`TauCeti.BundleTest.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward`, from
{module}`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward`), which depends on
$`\Gamma` and $`\operatorname{supp}(\chi)` but not on $`T`. The covectors $`\eta \ne 0` with
$`\eta \circ D f(x) = 0` lie over critical points of $`f` and cannot be omitted. This file proves
that the pushforward is continuous for the normal topologies of Hörmander's spaces of distribution
densities on the manifolds
({forward}`TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM`):

$`f_*(\chi \cdot)`, a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_{\Gamma}(X)` to
$`\mathcal{D}'_{f_*(\Gamma, \operatorname{supp} \chi)}(Y)`.

This is the manifold version of the continuity of the pushforward in the normal topology (Brouder,
Dang and Hélein, §6; {name}`TauCeti.WaveFrontSpace.cutoffPushforwardCLM` on open subsets of
Euclidean spaces).

## The argument

Continuity into $`\mathcal{D}'_{f_*(\Gamma, \operatorname{supp} \chi)}(Y)` is checked near each
point $`z` of each preferred chart target $`c'(\operatorname{dom}(c'))`
({name}`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM`). Let
$`y = c'^{-1} z`. The points of $`\operatorname{supp}(\chi)` over $`y` form a compact set, which a
finite smooth partition of unity $`\rho` splits among preferred charts $`c_i` of $`X` whose sources
$`f` maps into the source of $`c'`. The remaining piece $`(1 - \sum \rho) \chi` of the cutoff
vanishes near these points, so $`f` maps its support to a compact set missing $`y`, and the
pushforward with that cutoff vanishes on a neighbourhood $`B` of $`z` read in $`c'`, whatever $`T`
is. On $`B` the reading of $`f_*(\chi T)` is thus the sum of the readings of the pushforwards
$`f_*(\rho_i \chi T)`, and each of them is the Euclidean pushforward of the reading of $`T` in
$`c_i` along $`c' \circ f \circ c_i^{-1}`, with the cutoff $`(\rho_i \chi) \circ c_i^{-1}`
({name}`TauCeti.BundleTest.chartComponent_cutoffPushforwardCLM_eq`). The Euclidean pushforward is
continuous for the normal topologies ({name}`TauCeti.WaveFrontSpace.cutoffPushforwardCLM`) and lands
in the reading of $`f_*(\Gamma, \operatorname{supp} \chi)` by the chain rule
({forward}`TauCeti.BundleTest.covectorPushforward_chartCone_subset_chartCone_covectorPushforward`).

## Main declarations

* {forward}`TauCeti.BundleTest.covectorPushforward_chartCone_subset_chartCone_covectorPushforward`:
  the pushed-forward cone, read in charts.
* {forward}`TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM`: the pushforward
  $`f_*(\chi \cdot)` as a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_{\Gamma}(X)` to
  $`\mathcal{D}'_{f_*(\Gamma, \operatorname{supp} \chi)}(Y)`, with
  {forward}`TauCeti.BundleTest.DensityWaveFrontSpace.toFunctional_cutoffPushforwardCLM`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward) and §8.2 (the wave front set
  on a manifold, after Theorem 8.2.4).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and §6 (continuity of the operations).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace InnerProductSpace
open scoped Manifold ContDiff Distributions Topology CompactConvergenceCLM

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]

namespace TauCeti.BundleTest

open BundleDistribution

variable {f : C^∞⟮I, X; J, Y⟯}

omit [T2Space X] [T2Space Y] in
/-- *The pushed-forward cone in charts.* Let {lean}`A` be a set of points of the domain of the
coordinate expression $`\Phi = c_{\alpha} \circ f \circ c_{\beta}^{-1}` of {lean}`f` in the
preferred charts $`c_{\beta}` of {lean}`X` and $`c_{\alpha}` of {lean}`Y`, read by $`c_{\beta}^{-1}`
in a set {lean}`K`. Then the Euclidean pushforward over {lean}`A` along $`\Phi` of the reading of
{lean}`Γ` in $`c_{\beta}` lies in the reading of $`f_*(\Gamma, K)` in $`c_{\alpha}`. -/
theorem covectorPushforward_chartCone_subset_chartCone_covectorPushforward
    {Γ : Set (CotangentBundle I X)} {K : Set X} (β : X) (α : Y) {A : Set E}
    (hA : ∀ z ∈ A, z ∈ f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) ∧
      (scalarDensityChart I β).symm z ∈ K) :
    covectorPushforward A (scalarDensityChart J α ∘ f ∘ (scalarDensityChart I β).symm)
        (chartCone I Γ β) ⊆ chartCone J (f.covectorPushforward K Γ) α := by
  rintro ⟨w, ζ⟩ hq
  obtain ⟨z, hzA, hzw, h⟩ := mem_covectorPushforward.1 hq
  obtain ⟨hzW, hzK⟩ := hA z hzA
  obtain ⟨hzc, hfz⟩ := f.mem_chartPreimage.1 hzW
  -- Write `z = c_β x`, and `ζ` as the reading of a covector `η` at `f x`.
  simp only [Function.comp_apply] at hzw
  set x := (scalarDensityChart I β).symm z
  have hx : x ∈ (scalarDensityChart I β).source := (scalarDensityChart I β).map_target hzc
  have hcx : scalarDensityChart I β x = z := (scalarDensityChart I β).right_inv hzc
  obtain ⟨η, hη⟩ := readCovector_surjective hfz ζ
  -- By the chain rule, `DΦ(z)ᵀ ζ` is the reading of `η ∘ D f(x)` in `c_β`.
  have hadj := adjoint_fderiv_readCovector hx hfz f.contMDiff.continuous.continuousAt η
  rw [hη, hcx] at hadj
  refine mem_chartCone_iff.2 ⟨TotalSpace.mk (f x) η, ContMDiffMap.mem_covectorPushforward.2
    ⟨x, hzK, rfl, ?_⟩, hfz,
    Prod.ext (by simpa using hzw) hη⟩
  rcases h with hΓ | ⟨hζ0, h0⟩
  · -- A covector of `Γ` read as `(c_β x, DΦ(z)ᵀ ζ)` is `η ∘ D f(x)` at `x`.
    left
    rw [hadj, ← hcx] at hΓ
    exact (readCovector_mem_chartCone_iff hx).mp hΓ
  · -- A nonzero `ζ` with `DΦ(z)ᵀ ζ = 0` is the reading of a nonzero `η` with `η ∘ D f(x) = 0`.
    right
    refine ⟨fun hη0 ↦ hζ0 ?_, ?_⟩
    · have hη0' : η = 0 := hη0
      exact hη.symm.trans ((readCovector_eq_zero_iff hfz).2 hη0')
    · rw [h0] at hadj
      exact (readCovector_eq_zero_iff hx).1 hadj.symm

/-! ### Continuity of the pushforward -/

namespace DensityWaveFrontSpace

omit [I.Boundaryless] [T2Space X] [J.Boundaryless] [T2Space Y] in
/-- Splitting the cutoff {lean}`χ` as $`\sum \rho(i) \chi + (1 - \sum \rho(i)) \chi` splits the
pushforward $`f_*(\chi T)` accordingly. -/
private theorem cutoffPushforwardCLM_eq_sum_add {ι : Type*} [Fintype ι] (ρ : ι → C^∞⟮I, X; ℝ⟯)
    {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ) (T : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] ℝ) :
    cutoffPushforwardCLM χ hχ f T = ∑ i, cutoffPushforwardCLM (ρ i * χ) hχ.mul_left f T +
      cutoffPushforwardCLM ((1 - ∑ i, ρ i) * χ) hχ.mul_left f T := by
  rw [← cutoffPushforwardCLM_sum_mul _ _ hχ, ← cutoffPushforwardCLM_add_mul _ _ hχ]
  simp only [add_sub_cancel, one_mul]

omit [I.Boundaryless] in
/-- If {lean}`f` maps the support of {lean}`ψ` away from the points read in {lean}`B` by the
preferred chart $`c_{\alpha}`, then the reading of $`f_*(\psi T)` in $`c_{\alpha}` vanishes on
{lean}`B`, for every {lean}`T`. -/
private theorem restrictCLM_densityReading_cutoffPushforwardCLM_eq_zero {ψ : C^∞⟮I, X; ℝ⟯}
    (hψ : HasCompactSupport ψ) (α : Y) {B : Opens E'}
    (hB : ∀ w ∈ B, w ∈ (scalarDensityChart J α).target ∧
      (scalarDensityChart J α).symm w ∉ f '' tsupport ψ)
    (T : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] ℝ) :
    (Distribution.restrictCLM (densityReading (cutoffPushforwardCLM ψ hψ f T) α) :
      𝓓'(B, ℂ)) = 0 :=
  restrictCLM_densityReading_eq_zero ((isVanishingOn_compl_dsupport _).mono
    (compl_subset_compl.2 ((dsupport_cutoffPushforwardCLM_subset hψ).trans
      (image_mono inter_subset_left)))) α hB

variable {Γ : Set (CotangentBundle I X)}
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hΓ hcone hΓ0 in
/-- *One piece of the pushforward, in charts.* For a cutoff {lean}`ψ` supported in the source of the
preferred chart $`c_{\beta}` of {lean}`X`, over the source of the preferred chart $`c_{\alpha}` of
{lean}`Y`, and in the support of {lean}`χ`, the restriction to {lean}`B` of the reading in
$`c_{\alpha}` of $`f_*(\psi u)` depends continuously on $`u \in \mathcal{D}'_{\Gamma}(X)`, with
values in the reading of $`f_*(\Gamma, \operatorname{supp} \chi)`. It is the Euclidean pushforward
of the reading of $`u` in $`c_{\beta}`. -/
private theorem exists_restrictCLM_densityReading_cutoffPushforwardCLM {χ ψ : C^∞⟮I, X; ℝ⟯}
    (hψ : HasCompactSupport ψ) (hψχ : tsupport ψ ⊆ tsupport χ) (β : X) (α : Y)
    (hψc : tsupport ψ ⊆ (scalarDensityChart I β).source ∩ f ⁻¹' (scalarDensityChart J α).source)
    (B : Opens E') :
    ∃ P : DensityWaveFrontSpace Γ →L[ℝ] TauCeti.WaveFrontSpace B
        (chartCone J (f.covectorPushforward (tsupport χ) Γ) α ∩ (B : Set E') ×ˢ univ),
      ∀ u, (P u).toDistribution =
        Distribution.restrictCLM
          (densityReading (cutoffPushforwardCLM ψ hψ f u.toFunctional) α) := by
  obtain ⟨ψ', hψ', hψ'L⟩ :=
    f.exists_testFunction_eq_comp_symm (contMDiffOn_baseSetChart_symm _ β) hψ hψc
  have hWc : (f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) : Set E) ⊆
      (scalarDensityChart I β).target := fun z hz ↦ (f.mem_chartPreimage.1 hz).1
  -- The reading of `Γ` in `c_β` is a closed cone over the domain `W` of `c_α ∘ f ∘ c_β⁻¹`.
  have hΓW : IsOpen (((f.chartPreimage (scalarDensityChart I β) (scalarDensityChart J α) :
      Set E) ×ˢ {0}ᶜ) \ chartCone I Γ β) := by
    rw [← inter_eq_left.2 (prod_mono hWc subset_rfl), inter_sdiff_assoc]
    exact ((Opens.isOpen _).prod isOpen_compl_singleton).inter (isOpen_diff_chartCone hΓ β)
  -- The Euclidean pushforward lands in the reading of `f_* (Γ, supp χ)`.
  have hcov : covectorPushforward (tsupport ψ') (scalarDensityChart J α ∘ f ∘
      (scalarDensityChart I β).symm) (chartCone I Γ β) ∩ (B : Set E') ×ˢ univ ⊆
      chartCone J (f.covectorPushforward (tsupport χ) Γ) α ∩ (B : Set E') ×ˢ univ := by
    refine inter_subset_inter_left _
      (covectorPushforward_chartCone_subset_chartCone_covectorPushforward β α fun z hz ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := hψ'L hz
    refine ⟨ψ'.tsupport_subset hz, ?_⟩
    rw [(scalarDensityChart I β).left_inv (hψc hx).1]
    exact hψχ hx
  refine ⟨(TauCeti.WaveFrontSpace.restrictCLM hcov).restrictScalars ℝ ∘L
    (TauCeti.WaveFrontSpace.cutoffPushforwardCLM
      (Ω' := ⟨(scalarDensityChart J α).target, (scalarDensityChart J α).open_target⟩) ψ'
      (scalarDensityChart J α ∘ f ∘ (scalarDensityChart I β).symm)
      (f.contDiffOn_chartPreimage (contMDiffOn_baseSetChart_symm _ β)
        (contMDiffOn_baseSetChart _ α)) hΓW
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ0 hp)).restrictScalars ℝ ∘L
    (TauCeti.WaveFrontSpace.restrictCLM inter_subset_left).restrictScalars ℝ ∘L
    ChartWaveFrontSpace.readingCLM β, fun u ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    TauCeti.WaveFrontSpace.toDistribution_restrictCLM]
  refine (congrArg Distribution.restrictCLM
    (TauCeti.WaveFrontSpace.toDistribution_cutoffPushforwardCLM _ _ _ _ _ _)).trans ?_
  rw [TauCeti.WaveFrontSpace.toDistribution_restrictCLM,
    ChartWaveFrontSpace.toDistribution_readingCLM, densityChartReadings_read, densityReading_def,
    densityReading_def, chartComponent_cutoffPushforwardCLM_eq
    (t := trivializationAt ℝ (Trivial X ℝ) β) (t' := trivializationAt ℝ (Trivial Y ℝ) α)
    (contMDiffOn_baseSetChart _ β) (contMDiffOn_baseSetChart_symm _ β)
    (contMDiffOn_baseSetChart _ α) f (by simp) (by simp) hψ hψc hψ' u.toFunctional 1]

include hΓ hcone hΓ0 in
/-- *The pushforward, near a point of a chart.* Near each point {lean}`z` of the target of the
preferred chart $`c_{\alpha}` of {lean}`Y`, the restriction of the reading in $`c_{\alpha}` of
$`f_*(\chi u)` depends continuously on $`u \in \mathcal{D}'_{\Gamma}(X)`: on a neighbourhood of
{lean}`z` it is a finite sum of Euclidean pushforwards of readings of $`u` in preferred charts of
{lean}`X`. -/
private theorem exists_continuous_restrictCLM_densityReading_cutoffPushforwardCLM
    {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ) (α : Y) {z : E'}
    (hz : z ∈ (scalarDensityChart J α).target) :
    ∃ B : Opens E', z ∈ B ∧ (B : Set E') ⊆ (scalarDensityChart J α).target ∧
      ∃ P : DensityWaveFrontSpace Γ →L[ℝ] TauCeti.WaveFrontSpace B
        (chartCone J (f.covectorPushforward (tsupport χ) Γ) α ∩ (B : Set E') ×ˢ univ),
        ∀ u, (P u).toDistribution = Distribution.restrictCLM
          (densityReading (cutoffPushforwardCLM χ hχ f u.toFunctional) α) := by
  have hfO : IsOpen (f ⁻¹' (scalarDensityChart J α).source) :=
    (scalarDensityChart J α).open_source.preimage f.contMDiff.continuous
  -- Split `χ` by finitely many functions `ρ i` supported in preferred charts of `X`, with a
  -- remainder `(1 - ∑ ρ) χ` whose support `f` maps away from `y = c_α⁻¹ z`, to a closed set.
  obtain ⟨n, c, ρ, hρ, hyZ⟩ := hχ.exists_tsupport_subset_notMem_image_tsupport_one_sub_sum_mul
    f.contMDiff.continuous (scalarDensityChart J α).open_source
    ((scalarDensityChart J α).map_target hz)
    (U := fun x ↦ (scalarDensityChart I x).source ∩ f ⁻¹' (scalarDensityChart J α).source)
    fun x hx ↦ inter_mem ((scalarDensityChart I x).open_source.mem_nhds
      (mem_baseSetChart_source _ x)) (hfO.mem_nhds hx)
  set σ : C^∞⟮I, X; ℝ⟯ := ∑ i, ρ i
  have hZ : IsClosed (f '' tsupport ⇑((1 - σ) * χ)) :=
    (hχ.mul_left.isCompact.image f.contMDiff.continuous).isClosed
  let B : Opens E' := ⟨(scalarDensityChart J α).target ∩
      (scalarDensityChart J α).symm ⁻¹' (f '' tsupport ⇑((1 - σ) * χ))ᶜ,
    (scalarDensityChart J α).isOpen_inter_preimage_symm hZ.isOpen_compl⟩
  refine ⟨B, ⟨hz, hyZ⟩, inter_subset_left, ?_⟩
  -- The pieces `ρ i χ` of the cutoff.
  have hpiece (i : Fin n) := exists_restrictCLM_densityReading_cutoffPushforwardCLM hΓ hcone hΓ0
    (f := f) (χ := χ) (ψ := ρ i * χ) hχ.mul_left
    (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_right) (c i) α
    (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_left.trans (hρ i).2) B
  choose P hP using hpiece
  refine ⟨∑ i, P i, fun u ↦ ?_⟩
  -- Split `f_* (χ u)` along `χ = ∑ ρ i χ + (1 - σ) χ`.
  rw [cutoffPushforwardCLM_eq_sum_add ρ hχ, densityReading_add, map_add,
    restrictCLM_densityReading_cutoffPushforwardCLM_eq_zero hχ.mul_left α (fun w hw ↦ hw)
      u.toFunctional, add_zero, densityReading_sum, map_sum]
  simp [hP]

include hΓ hcone hΓ0 in
/-- *Continuity of the pushforward in the normal topology.* Let {lean}`χ` be a compactly supported
smooth function on {lean}`X` and {lean}`Γ` a cone of nonzero covectors of {lean}`X`, closed in the
complement of the zero section. Then the pushforward $`T \mapsto f_*(\chi T)`
({name}`TauCeti.BundleTest.cutoffPushforwardCLM`) is a continuous linear map from
$`\mathcal{D}'_{\Gamma}(X)` to $`\mathcal{D}'_{f_*(\Gamma, \operatorname{supp} \chi)}(Y)`, for the
normal topologies, where $`f_*(\Gamma, \operatorname{supp} \chi)` is the fixed cone
{name}`ContMDiffMap.covectorPushforward`, which contains the wave front set of every such
pushforward by Hörmander's bound (Hörmander, Theorem 8.2.13). -/
def cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯) :
    DensityWaveFrontSpace Γ →L[ℝ] DensityWaveFrontSpace (f.covectorPushforward (tsupport χ) Γ) :=
  let A : DensityWaveFrontSpace Γ →ₗ[ℝ]
      DensityWaveFrontSpace (f.covectorPushforward (tsupport χ) Γ) :=
    { toFun u := ChartWaveFrontSpace.mk (BundleTest.cutoffPushforwardCLM χ hχ f u.toFunctional)
        (waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward hχ
          u.waveFrontSet_toFunctional_subset)
      map_add' u v := ChartWaveFrontSpace.ext (by simp)
      map_smul' a u := ChartWaveFrontSpace.ext (by simp) }
  ⟨A, ChartWaveFrontSpace.continuous_of_forall_exists_restrictCLM fun α z hz ↦ by
    obtain ⟨B, hzB, hB, P, hP⟩ :=
      exists_continuous_restrictCLM_densityReading_cutoffPushforwardCLM hΓ hcone hΓ0 (f := f)
        hχ α hz
    exact ⟨B, hzB, hB, P.continuous.congr fun u ↦ TauCeti.WaveFrontSpace.ext (by simp [A, hP])⟩⟩

include hΓ hcone hΓ0 in
@[simp]
theorem toFunctional_cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (u : DensityWaveFrontSpace Γ) :
    (cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f u).toFunctional =
      BundleTest.cutoffPushforwardCLM χ hχ f u.toFunctional :=
  (rfl)

end DensityWaveFrontSpace

end TauCeti.BundleTest
