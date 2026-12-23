/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.LatticeSeries
public import TauCeti.Analysis.Distribution.WaveFrontSet.Submersion
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Normed.Module.Cone
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the pullback along a surjective linear map in the normal topology

Let $`A : E \to E'` be a surjective linear map of finite-dimensional real inner product spaces,
mapping an open set $`\Omega` of $`E` into an open set $`\Omega'` of $`E'`. Every complex
distribution $`T` on $`\Omega'` pulls back along $`A` by integration over the fibres
({name}`Distribution.compCLMOfSubmersion`), and the wave front set pulls back with the transpose
$`A^T` ({name}`Distribution.waveFrontSet_compCLMOfSubmersion_linear_subset`): if the wave front set
of $`T` lies in a cone $`\Gamma`, that of $`A^* T` lies in

$`A^T \Gamma = \{(x, A^T \eta) \mid (A(x), \eta) \in \Gamma\}` ({name}`TauCeti.pullbackLinearCone`).

This file proves that the pullback is continuous for the normal topologies of Hörmander's spaces
({forward}`TauCeti.WaveFrontSpace.pullbackLinearCLM`):

$`A^* : \mathcal{D}'_{\Gamma}(\Omega') \to \mathcal{D}'_{A^T \Gamma}(\Omega)`, a continuous
$`\mathbb{C}`-linear map,

for every cone $`\Gamma` of nonzero covectors over $`\Omega'`, closed in
$`\Omega' \times (E' \setminus \{0\})`. Since $`A^T` is injective, no conormal condition on
$`\Gamma` is needed, unlike for the restriction
{name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.Pullback")}`TauCeti.WaveFrontSpace.pullbackInlCLM`
(Brouder, Dang and Hélein, Theorem 6.3, for a linear submersion). Projections of products are the
typical example: along $`(x, y) \mapsto y` the pullback is $`T \mapsto 1 \otimes T`.

## The estimates

The localized Fourier transform of $`A^* T` with a cutoff $`\varphi` is the lattice series

$`A^* T(\varphi e_\xi) = \sum_m (\operatorname{covolume} L)^{-1} \mathcal{F}\varphi(\xi + A^T m) \, T(\chi e_{-m})`

({name}`Distribution.localFourier_compCLMOfSubmersion_linear_eq_tsum`), for a cutoff $`\chi` equal
to one on $`A '' \operatorname{supp}(\varphi)` and a lattice $`L` of $`E'` none of whose nonzero
vectors translates $`\operatorname{supp}(\chi)` into a set meeting it. This is the Fourier series of
the fibre integral $`A_\sharp(\varphi e_\xi)` in the modulations of $`\chi`: by the defining
identity of fibre integration, its Fourier coefficients are $`\mathcal{F}\varphi(\xi + A^T m)`. For
a seminorm $`\|A^* T\|_{\varphi,V,N}` of the target, the cutoff $`\chi` is chosen so that no point
of $`\Gamma` lies over its support in a direction $`\eta` with
$`\operatorname{dist} (A^T \eta, V) \le \varepsilon \|\eta\|`
({name}`TauCeti.WaveFrontSpace.exists_cutoff_eqOn_one_forall_notMem`), and the lattice series is
bounded by a continuous seminorm of $`\mathcal{D}'_{\Gamma}(\Omega')`
({name}`TauCeti.WaveFrontSpace.exists_continuous_seminorm_one_add_norm_pow_mul_norm_tsum_le`). For
the topology of $`\mathcal{D}'(\Omega)`, the same holds at $`\xi = 0` for the cutoffs in a compact
set ({name}`TauCeti.WaveFrontSpace.exists_continuous_seminorm_norm_tsum_le`).

## Main declarations

* {forward}`TauCeti.WaveFrontSpace.pullbackLinearCLM`: the pullback
  $`A^* : \mathcal{D}'_{\Gamma}(\Omega') \to \mathcal{D}'_{A^T \Gamma}(\Omega)`, a continuous
  $`\mathbb{C}`-linear map.
* {forward}`TauCeti.WaveFrontSpace.toDistribution_pullbackLinearCLM`: it is
  {name}`Distribution.compCLMOfSubmersion`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition, Springer,
  1990, Theorem 8.2.4 (the pullback and its sequential continuity on $`\mathcal{D}'_{\Gamma}`).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 6.3 (continuity of the pullback in the normal topology).
-/

public section

noncomputable section

open Complex Filter Function Metric Set TopologicalSpace TestFunction MeasureTheory
open scoped Distributions Topology FourierTransform ContDiff RealInnerProductSpace InnerProduct

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

namespace TauCeti

namespace WaveFrontSpace

open Distribution ContinuousLinearMap

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  {A : E →L[ℝ] E'} {Ω : Opens E} {Ω' : Opens E'} {Γ : Set (E' × E')}

/-- *The seminorms of the pullback.* For the data $`(\varphi, V, N)` of a seminorm of
$`\mathcal{D}'_{A^T \Gamma}(\Omega)`, the decay estimate
$`(1 + \|\xi\|)^N \|A^* T(\varphi e_\xi)\| \le p(T)` on $`V` holds for a continuous seminorm $`p` of
$`\mathcal{D}'_{\Gamma}(\Omega')`. -/
private theorem exists_seminorm_localFourier_le (hAΩ : MapsTo A Ω Ω')
    (hA : Function.Surjective A) (hΓ : IsOpen (((Ω' : Set E') ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (j : WaveFrontSeminormIndex Ω (pullbackLinearCone A Γ)) :
    ∃ p : Seminorm ℂ (WaveFrontSpace Ω' Γ), Continuous p ∧ ∀ u : WaveFrontSpace Ω' Γ,
      ∀ ξ ∈ j.cone, (1 + ‖ξ‖) ^ j.order * ‖(compCLMOfSubmersion volume volume A
        A.contDiff.contDiffOn hAΩ (fun x _ ↦ surjective_fderiv_of_surjective hA x)
          u.toDistribution).localFourier j.cutoff ξ‖ ≤ p u := by
  rcases j.cone.eq_empty_or_nonempty with hV | ⟨ξ₀, hξ₀⟩
  · exact ⟨0, continuous_const, fun u ξ hξ ↦ by simp [hV] at hξ⟩
  have hV0 := j.isClosed_cone.zero_mem_of_smul_mem j.smul_mem_cone hξ₀
  -- No covector of `Γ` over `A '' supp φ` is sent by `Aᵀ` into `V`.
  have hKV : ∀ y ∈ A '' tsupport j.cutoff, ∀ η, (y, η) ∈ Γ → (A†) η ∉ j.cone := by
    rintro _ ⟨x, hx, rfl⟩ η hη hηV
    exact disjoint_left.1 j.disjoint (mk_mem_prod hx hηV) (mem_pullbackLinearCone.2 ⟨η, hη, rfl⟩)
  obtain ⟨ε, hε, χ, hχ1, hχΓ⟩ := exists_cutoff_eqOn_one_forall_notMem (A†) hΓ hcone hΓ0
    (j.cutoff.hasCompactSupport.isCompact.image A.continuous)
    (image_subset_iff.2 fun x hx ↦ hAΩ (j.cutoff.tsupport_subset hx)) j.isClosed_cone hV0
    j.smul_mem_cone hKV
  obtain ⟨L, _, _, hL⟩ :=
    ZLattice.exists_forall_add_mem_eq_zero_of_isBounded χ.hasCompactSupport.isCompact.isBounded
  obtain ⟨p, hp, hpV⟩ := exists_continuous_seminorm_one_add_norm_pow_mul_norm_tsum_le (A†)
    j.isClosed_cone j.smul_mem_cone hε hχΓ L j.cutoff j.order
  refine ⟨p, hp, fun u ξ hξ ↦ ?_⟩
  rw [localFourier_compCLMOfSubmersion_linear_eq_tsum hAΩ _ hχ1 L hL ξ]
  exact hpV u ξ hξ

/-- *The pullback on a compact set of test functions.* For a compact set {lean}`Q` of complex test
functions supported in a common compact subset {lean}`K` of {lean}`Ω`, the values $`A^* T(\varphi)`,
$`\varphi \in Q`, are bounded by a continuous seminorm of $`\mathcal{D}'_{\Gamma}(\Omega')`. -/
private theorem exists_seminorm_localFourier_zero_le (hAΩ : MapsTo A Ω Ω')
    (hA : Function.Surjective A) (hΓ : IsOpen (((Ω' : Set E') ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    {K : Compacts E} (hKΩ : (K : Set E) ⊆ Ω) {Q : Set 𝓓(Ω, ℂ)} (hQ : IsCompact Q)
    (hQK : ∀ φ ∈ Q, tsupport φ ⊆ K) :
    ∃ p : Seminorm ℂ (WaveFrontSpace Ω' Γ), Continuous p ∧ ∀ u : WaveFrontSpace Ω' Γ, ∀ φ ∈ Q,
      ‖(compCLMOfSubmersion volume volume A A.contDiff.contDiffOn hAΩ
        (fun x _ ↦ surjective_fderiv_of_surjective hA x) u.toDistribution).localFourier φ 0‖ ≤
          p u := by
  -- Since `Aᵀ` is injective, no covector of `Γ` is sent to `0`.
  have hinj : Function.Injective (A†) :=
    ContinuousLinearMap.adjoint_injective_iff_denseRange.2 hA.denseRange
  obtain ⟨ε, hε, χ, hχ1, hχΓ⟩ := exists_cutoff_eqOn_one_forall_notMem (A†) hΓ hcone hΓ0
    (K.isCompact.image A.continuous) (image_subset_iff.2 fun x hx ↦ hAΩ (hKΩ hx))
    isClosed_singleton (mem_singleton 0) forall_smul_mem_singleton_zero fun y _ η hη h0 ↦
      hΓ0 _ hη ((map_eq_zero_iff _ hinj).1 (mem_singleton_iff.1 h0))
  obtain ⟨L, _, _, hL⟩ :=
    ZLattice.exists_forall_add_mem_eq_zero_of_isBounded χ.hasCompactSupport.isCompact.isBounded
  obtain ⟨p, hp, hpQ⟩ := exists_continuous_seminorm_norm_tsum_le (A†) hε
    (fun p hp η hη ↦ hχΓ p hp η (by simpa using hη)) L hQ
  refine ⟨p, hp, fun u φ hφ ↦ ?_⟩
  rw [localFourier_compCLMOfSubmersion_linear_eq_tsum hAΩ _
    (hχ1.mono (image_mono (hQK φ hφ))) L hL 0]
  simp only [zero_add]
  exact hpQ u φ hφ

/-- The pullback $`A^* : \mathcal{D}'_{\Gamma}(\Omega') \to \mathcal{D}'_{A^T \Gamma}(\Omega)` as a
linear map, before its continuity is proved. -/
private def pullbackLinearₗ (hAΩ : MapsTo A Ω Ω') (hA : Function.Surjective A) :
    WaveFrontSpace Ω' Γ →ₗ[ℂ] WaveFrontSpace Ω (pullbackLinearCone A Γ) where
  toFun u := mk (compCLMOfSubmersion volume volume A A.contDiff.contDiffOn hAΩ
      (fun x _ ↦ surjective_fderiv_of_surjective hA x) u.toDistribution)
    (waveFrontSet_compCLMOfSubmersion_linear_subset volume volume hAΩ
      u.waveFrontSet_toDistribution_subset)
  map_add' u v := ext <| by simp only [toDistribution_mk, map_add]
  map_smul' c u := ext <| by
    simp only [toDistribution_mk, map_smul, RingHom.id_apply]
    ext φ
    simp [compCLMOfSubmersion_apply]

private theorem toDistribution_pullbackLinearₗ (hAΩ : MapsTo A Ω Ω')
    (hA : Function.Surjective A) (u : WaveFrontSpace Ω' Γ) :
    (pullbackLinearₗ hAΩ hA u).toDistribution = compCLMOfSubmersion volume volume A
      A.contDiff.contDiffOn hAΩ (fun x _ ↦ surjective_fderiv_of_surjective hA x)
        u.toDistribution :=
  toDistribution_mk _ _

/-- *Continuity of the pullback along a surjective linear map in the normal topology.* Let
{lean}`A : E →L[ℝ] E'` be surjective, mapping {lean}`Ω` into {lean}`Ω'`, and let {lean}`Γ` be a cone
of nonzero covectors over {lean}`Ω'`, closed in $`\Omega' \times (E' \setminus \{0\})`. Then the
pullback $`A^* T` by integration over the fibres of {lean}`A`
({name}`Distribution.compCLMOfSubmersion`) is a continuous linear map from
$`\mathcal{D}'_{\Gamma}(\Omega')` to $`\mathcal{D}'_{A^T \Gamma}(\Omega)`, where
$`A^T \Gamma = \{(x, A^T \eta) \mid (A(x), \eta) \in \Gamma\}` (Brouder, Dang and Hélein, Theorem
6.3, for a linear submersion). -/
def pullbackLinearCLM (A : E →L[ℝ] E') (hAΩ : MapsTo A Ω Ω') (hA : Function.Surjective A)
    (hΓ : IsOpen (((Ω' : Set E') ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0) :
    WaveFrontSpace Ω' Γ →L[ℂ] WaveFrontSpace Ω (pullbackLinearCone A Γ) :=
  ⟨pullbackLinearₗ hAΩ hA, continuous_linearMap_of_forall_isCompact_le _
    (fun _ hKΩ _ hQ hQK ↦ by
      simpa only [toDistribution_pullbackLinearₗ] using
        exists_seminorm_localFourier_zero_le hAΩ hA hΓ hcone hΓ0 hKΩ hQ hQK)
    fun j ↦ by
      simpa only [toDistribution_pullbackLinearₗ] using
        exists_seminorm_localFourier_le hAΩ hA hΓ hcone hΓ0 j⟩

@[simp]
theorem toDistribution_pullbackLinearCLM (hAΩ : MapsTo A Ω Ω') (hA : Function.Surjective A)
    (hΓ : IsOpen (((Ω' : Set E') ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (u : WaveFrontSpace Ω' Γ) :
    (pullbackLinearCLM A hAΩ hA hΓ hcone hΓ0 u).toDistribution =
      compCLMOfSubmersion volume volume A A.contDiff.contDiffOn hAΩ
        (fun x _ ↦ surjective_fderiv_of_surjective hA x) u.toDistribution :=
  toDistribution_pullbackLinearₗ hAΩ hA u

end WaveFrontSpace

end TauCeti
