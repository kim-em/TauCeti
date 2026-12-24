/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Manifold.ExtChartAt.ClosedBall
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Convergence of Floer energy densities

In coordinates the Floer energy density is the two-form applied to the two perturbed derivatives.
Consequently, local uniform convergence of the maps through an embedding of their compact image
set, together with local uniform convergence of their derivatives in charts, gives local uniform
convergence of their energy densities. The maps themselves need only be differentiable, and the
limit is assumed to be $`C^1`.

{forward}`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`
allows the Hamiltonian perturbations to vary along a convergent sequence of parameters. The
fixed-data version specializes to a one-point parameter space. On a compact manifold,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt`
applies to jointly $`C^1` Hamiltonians.
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [MetricSpace F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ} {e : M → F}
  {U : Set (ℝ × ℝ)} {K : Set M}

/-- *The energy density is a continuous function of the parameter and the jet in a chart.* Let
$`K_{s,p}` and $`K_{t,p}` be perturbations depending on a parameter $`p`, whose Hamiltonian vector
fields read in the chart at {lean}`α` are continuous on {lean}`W × (extChartAt I α).target`. There
is a function $`G`, continuous at every $`((p, z), y, L)` at which
{lean}`W × (extChartAt I α).target` is a neighbourhood of $`((p, z), y)`, such that the Floer energy
density for $`K_p` of every map $`w` differentiable at $`z`, with $`w(z)` in the chart source, is
$`G((p, z), \chi(w(z)), d(\chi \circ w)(z))` for $`\chi = \operatorname{extChartAt}(I, \alpha)`. -/
private theorem exists_forall_continuousAt_and_floerEnergyDensity_eq {P : Type*}
    [TopologicalSpace P] {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} {α : M}
    (hXs : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target)) :
    ∃ G : (P × (ℝ × ℝ)) × E × (ℝ × ℝ →L[ℝ] E) → ℝ,
      (∀ q, W ×ˢ (extChartAt I α).target ∈ 𝓝 (q.1, q.2.1) → ContinuousAt G q) ∧
      ∀ ⦃p : P⦄ ⦃w : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I w z →
        w z ∈ (extChartAt I α).source → ω.floerEnergyDensity (Ks p) (Kt p) w z =
          G ((p, z), extChartAt I α (w z), fderiv ℝ (extChartAt I α ∘ w) z) := by
  set Xs := ω.hamiltonianVectorFieldInChartAt α (uncurry Ks)
  set Xt := ω.hamiltonianVectorFieldInChartAt α (uncurry Kt)
  refine ⟨fun q ↦ ContinuousAlternatingMap.flatL ℝ E ℝ
      (RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α q.2.1)
      (q.2.2 stdComplexLineReal - Xs (q.1, q.2.1)) (q.2.2 stdComplexLineImag - Xt (q.1, q.2.1)),
    fun q hqn ↦ ?_, fun p w z hw hwz ↦ ?_⟩
  · have hq : Continuous fun q : (P × (ℝ × ℝ)) × E × (ℝ × ℝ →L[ℝ] E) ↦ (q.1, q.2.1) :=
      continuous_fst.prodMk continuous_snd.fst
    -- The two perturbed derivatives in the chart are continuous at `q`.
    have hX {X : (P × (ℝ × ℝ)) × E → E} (hX : ContinuousOn X (W ×ˢ (extChartAt I α).target))
        (v : ℝ × ℝ) :
        ContinuousAt (fun q : (P × (ℝ × ℝ)) × E × (ℝ × ℝ →L[ℝ] E) ↦ q.2.2 v - X (q.1, q.2.1))
          q :=
      (continuous_snd.snd.clm_apply continuous_const).continuousAt.sub
        (ContinuousAt.comp (g := X)
          (f := fun q : (P × (ℝ × ℝ)) × E × (ℝ × ℝ →L[ℝ] E) ↦ (q.1, q.2.1))
          (hX.continuousAt hqn) hq.continuousAt)
    have hω : ContinuousAt (fun q : (P × (ℝ × ℝ)) × E × (ℝ × ℝ →L[ℝ] E) ↦
        ContinuousAlternatingMap.flatL ℝ E ℝ
          (RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α q.2.1)) q :=
      (ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.continuousAt.comp
        (ContinuousAt.comp (f := fun q : (P × (ℝ × ℝ)) × E × (ℝ × ℝ →L[ℝ] E) ↦ q.2.1)
          ((ω.isSmoothForm.continuousOn_inChartAt α).continuousAt
            ((isOpen_extChartAt_target α).mem_nhds (mem_of_mem_nhds hqn).2))
          continuous_snd.fst.continuousAt)
    exact (hω.clm_apply (hX hXs _)).clm_apply (hX hXt _)
  · rw [ω.floerEnergyDensity_eq_inChartAt_sub hw hwz]
    simp only [Xs, Xt, ω.hamiltonianVectorFieldInChartAt_uncurry]
    exact (ContinuousAlternatingMap.flatL_apply_apply _ _ _).symm

/-- *The energy densities converge where maps converge in $`C^1`, over converging parameters.* Let
$`K_{s,p}` and $`K_{t,p}` be perturbations depending on a parameter {lean}`p` in a topological
space, whose Hamiltonian vector fields read in the chart at every point of a compact set
$`K \subseteq M` are continuous on {lean}`W` times the target of $`\operatorname{extChartAt}(I, x)`,
and let $`e : M \to F` be continuous and injective on {lean}`K`. Let $`p_n \to p_0`, with {lean}`W`
a neighbourhood of $`(p_0, z)` for every $`z` in an open set {lean}`S`. Let $`u_n` be differentiable
and {lean}`v` be $`C^1` on {lean}`S`, with values in {lean}`K`, such that $`u_n \to v` on {lean}`S`
locally uniformly through {lean}`e`, and such that for every $`\alpha \in K` the derivatives of the
coordinate expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_n` converge to that of
$`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly where {lean}`v` lies in the chart
source. Then the Floer energy densities of the $`u_n` for $`K_{p_n}` converge to that of {lean}`v`
for $`K_{p_0}` locally uniformly on {lean}`S`. No Floer equation is assumed. -/
theorem tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric {P : Type*}
    [TopologicalSpace P] {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hK : IsCompact K)
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀)) (hSW : ∀ z ∈ S, W ∈ 𝓝 (p₀, z))
    {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) S) (huK : ∀ n, MapsTo (u n) S K)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S) (hvK : MapsTo v S K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
      (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) atTop S := by
  refine hS.tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun y hy ↦ ?_
  set χ := extChartAt I (v y)
  obtain ⟨r, hr, N, hBS, hsrc, hjet, hc, hd⟩ :=
    hK.exists_closedBall_tendstoUniformlyOn_extChartAt_comp he he_inj hS hu huK hv hvK hconv hy
      (hdconv (v y) (hvK hy))
  -- In the chart at `v y` the energy density is a continuous function `G` of the parameter and
  -- the jet.
  obtain ⟨G, hGc, hG⟩ := exists_forall_continuousAt_and_floerEnergyDensity_eq (ω := ω)
    (hXs (v y) (hvK hy)) (hXt (v y) (hvK hy))
  -- Let the index tend to infinity and the evaluation point tend to `y` jointly.
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 y
  have hB := closedBall_mem_nhds y hr
  have hvjet := ((hjet.continuousAt hB).snd.tendsto).comp
    (tendsto_snd : Tendsto Prod.snd l (𝓝 y))
  have hujet := hvjet.congr_uniformity <| (tendstoUniformlyOn_iff_tendsto.1
    (hc.prodMk_same hd)).mono_left (prod_mono_right _ (le_principal_iff.2 hB))
  have hGc' := (hGc ((p₀, y), (χ ∘ v) y, fderiv ℝ (χ ∘ v) y)
    (prod_mem_nhds (hSW y hy) ((isOpen_extChartAt_target (v y)).mem_nhds
      (χ.map_source (mem_extChartAt_source (I := I) (v y)))))).tendsto
  have hp' := (hp.comp (tendsto_add_atTop_nat N)).comp
    (tendsto_fst : Tendsto Prod.fst l atTop)
  have hGv := hGc'.comp ((tendsto_const_nhds.prodMk_nhds tendsto_snd).prodMk_nhds hvjet)
  have hGu := hGc'.comp ((hp'.prodMk_nhds tendsto_snd).prodMk_nhds hujet)
  have hlim := (hGv.prodMk_nhds hGu).mono_right (nhds_le_uniformity _)
  rw [← map_add_atTop_eq_nat N, prod_map_left, tendsto_map'_iff]
  apply hlim.congr'
  filter_upwards [(tendsto_snd : Tendsto Prod.snd l (𝓝 y)).eventually hB] with q hq
  exact Prod.ext (hG ((hv.mdifferentiableOn (by norm_num)).mdifferentiableAt
    (hS.mem_nhds (hBS hq))) (hsrc _ hq).1).symm
    (hG ((hu (q.1 + N)).mdifferentiableAt (hS.mem_nhds (hBS hq))) ((hsrc _ hq).2 q.1)).symm

/-- *The energy densities converge where maps converge in $`C^1`.* Let the Hamiltonian vector fields
of $`K_s` and $`K_t`, read in the chart at every point of a compact set $`K \subseteq M`, be
continuous on {lean}`U` times the target of $`\operatorname{extChartAt}(I, x)`, and let
$`e : M \to F` be continuous and injective on {lean}`K`. Let $`u_n` be differentiable and {lean}`v`
be $`C^1` on an open set $`S \subseteq U`, with values in {lean}`K`, such that $`u_n \to v` on
{lean}`S` locally uniformly through {lean}`e`, and such that for every $`\alpha \in K` the
derivatives of the coordinate expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_n` converge
to that of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly where {lean}`v` lies in
the chart source. Then the Floer energy densities $`\rho(u_n)` converge to $`\rho(v)` locally
uniformly on {lean}`S`. No Floer equation is assumed. This is the case of a one-point parameter
space of {name}`tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`. -/
theorem tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo (hK : IsCompact K)
    (hXs : ∀ x ∈ K,
      ContinuousOn (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K,
      ContinuousOn (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hSU : S ⊆ U)
    {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) S) (huK : ∀ n, MapsTo (u n) S K)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S) (hvK : MapsTo v S K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity Ks Kt (u n))
      (ω.floerEnergyDensity Ks Kt v) atTop S := by
  -- The constant family over the one-point space, with the vector fields read through the
  -- projection `((p, z), y) ↦ (z, y)`.
  have hT (x : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I x).target) (U ×ˢ (extChartAt I x).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  exact tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric
    (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) hK
    (fun x hx ↦ continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs x hx) (hT x))
    (fun x hx ↦ continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt x hx) (hT x))
    he he_inj hS (p := fun _ ↦ ())
    tendsto_const_nhds (fun z hz ↦ prod_mem_nhds univ_mem (mem_of_superset (hS.mem_nhds hz) hSU))
    hu huK hv hvK hconv hdconv

namespace IsNondegenerate

variable [FiniteDimensional ℝ E]

/-- *The energy densities converge where maps into a closed manifold converge in $`C^1`.* For a
nondegenerate two-form {lean}`ω` on a compact manifold {lean}`M` and perturbation components $`K_s`,
$`K_t` which are $`C^1` jointly at every point of $`U \times M`, let $`e : M \to F` be continuous
and injective. Let $`u_n` be differentiable and {lean}`v` be $`C^1` on an open set $`S \subseteq U`,
such that $`u_n \to v` on {lean}`S` locally uniformly through {lean}`e`, and such that for every
$`\alpha \in M` the derivatives of the coordinate expressions
$`\operatorname{extChartAt}(I, \alpha) \circ u_n` converge to that of
$`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly where {lean}`v` lies in the chart
source. Then the Floer energy densities $`\rho(u_n)` converge to $`\rho(v)` locally uniformly on
{lean}`S`. This is {name}`tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo` for $`K = M`, with
the Hamiltonian vector fields continuous in every chart. -/
theorem tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt [CompactSpace M]
    (hω : ω.IsNondegenerate)
    (hKs : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (z, x))
    (he : Continuous e) (he_inj : Injective e) {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hSU : S ⊆ U) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) S) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity Ks Kt (u n))
      (ω.floerEnergyDensity Ks Kt v) atTop S :=
  tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo isCompact_univ
    (fun α _ ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (fun z hz x ↦
      (hKs z hz x).of_le (by norm_num)) α).continuousOn)
    (fun α _ ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (fun z hz x ↦
      (hKt z hz x).of_le (by norm_num)) α).continuousOn)
    he.continuousOn he_inj.injOn hS hSU hu
    (fun _ ↦ mapsTo_univ _ _) hv (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α

end IsNondegenerate

end TauCeti.SmoothTwoForm
