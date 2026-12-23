/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology
import TauCeti.Analysis.InnerProductSpace.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport along linear isometries in the normal topology

Let $`L : E' \to E`, a linear isometric equivalence over $`\mathbb{R}`, be a linear isometry of
finite-dimensional real inner product spaces identifying an open set $`\Omega'` of $`E'` with an
open set $`\Omega` of $`E`, and let $`\Gamma` be a subset of $`E \times E`. The transport
$`L^* T = \varphi \mapsto T(\varphi \circ L^{-1})` of distributions
({name}`Distribution.transportCLM`) moves wave front sets by $`L^{-1}` in positions and covectors
({name}`Distribution.waveFrontSet_transportCLM`, as the transpose inverse of $`L` is $`L`), so it
maps $`\mathcal{D}'_{\Gamma}(\Omega)` to $`\mathcal{D}'_{L^* \Gamma}(\Omega')`, where
$`L^* \Gamma = \{(x, \xi) \mid (L(x), L(\xi)) \in \Gamma\}`. This file proves that it is continuous
for the normal topologies ({forward}`TauCeti.WaveFrontSpace.transportCLM`): each seminorm of
$`L^* T` is a seminorm of $`T` with transported data,
$`\|L^* T\|_{\varphi, V, N} = \|T\|_{\varphi \circ L^{-1}, L V, N}`
({forward}`TauCeti.WaveFrontSpace.seminorm_transportCLM`), since the localized Fourier transform of
$`L^* T` at $`\eta` is that of $`T` at $`L \eta` and $`\|L \eta\| = \|\eta\|`
({name}`Distribution.localFourier_transportCLM`).

This moves spaces of distributions with prescribed wave front set between different Euclidean
spaces, for instance between the Euclidean products {forward_lean}`WithLp 2 (E × D)` and
{forward_lean}`WithLp 2 (D × E)`.

## Main declarations

* {forward}`TauCeti.WaveFrontSeminormIndex.transport`: the data $`(\varphi \circ L^{-1}, L V, N)` of
  a seminorm of $`\mathcal{D}'_{\Gamma}(\Omega)` from the data $`(\varphi, V, N)` of a seminorm of
  $`\mathcal{D}'_{L^* \Gamma}(\Omega')`.
* {forward}`TauCeti.WaveFrontSpace.transportCLM`: the transport
  $`L^* : \mathcal{D}'_{\Gamma}(\Omega) \to \mathcal{D}'_{L^* \Gamma}(\Omega')`, a continuous
  $`\mathbb{C}`-linear map.
* {forward}`TauCeti.WaveFrontSpace.seminorm_transportCLM`:
  $`\|L^* T\|_{\varphi, V, N} = \|T\|_{\varphi \circ L^{-1}, L V, N}`.

## References

* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology and its seminorms).
-/

public section

noncomputable section

open Set TopologicalSpace TestFunction
open scoped Distributions

namespace TauCeti

open Distribution

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {Ω : Opens E} {Ω' : Opens E'}
  {Γ : Set (E × E)}

namespace WaveFrontSeminormIndex

/-- The data $`(\varphi \circ L^{-1}, L V, N)` of a seminorm of $`\mathcal{D}'_{\Gamma}(\Omega)`
transported along the linear isometry {lean}`L` from the data $`i = (\varphi, V, N)` of a seminorm
of $`\mathcal{D}'_{L^* \Gamma}(\Omega')`, where
$`L^* \Gamma = \{(x, \xi) \mid (L(x), L(\xi)) \in \Gamma\}`. -/
def transport (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (i : WaveFrontSeminormIndex Ω' (Prod.map L L ⁻¹' Γ)) : WaveFrontSeminormIndex Ω Γ where
  cutoff := L.toContinuousLinearEquiv.transportTestFunction ℝ h i.cutoff
  cone := L.symm ⁻¹' i.cone
  order := i.order
  isClosed_cone := i.isClosed_cone.preimage L.symm.continuous
  smul_mem_cone t ht η hη := by
    simpa only [mem_preimage, map_smul] using i.smul_mem_cone t ht _ hη
  disjoint := by
    refine disjoint_left.2 fun p hp hpΓ ↦ ?_
    -- The point `(L⁻¹ p.1, L⁻¹ p.2)` lies over the support of `φ` in a direction of `V`, and in
    -- `L^* Γ`.
    have hcoe : ⇑(L.toContinuousLinearEquiv.transportTestFunction ℝ h i.cutoff) =
        i.cutoff ∘ L.symm := by
      ext
      simp
    have h₁ : L.symm p.1 ∈ tsupport i.cutoff :=
      tsupport_comp_subset_preimage _ L.symm.continuous (hcoe ▸ hp.1)
    exact disjoint_left.1 i.disjoint (mk_mem_prod h₁ hp.2) (by simpa using hpΓ)

@[simp]
theorem transport_cutoff (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (i : WaveFrontSeminormIndex Ω' (Prod.map L L ⁻¹' Γ)) :
    (i.transport L h).cutoff = L.toContinuousLinearEquiv.transportTestFunction ℝ h i.cutoff :=
  (rfl)

@[simp]
theorem transport_cone (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (i : WaveFrontSeminormIndex Ω' (Prod.map L L ⁻¹' Γ)) :
    (i.transport L h).cone = L.symm ⁻¹' i.cone :=
  (rfl)

@[simp]
theorem transport_order (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (i : WaveFrontSeminormIndex Ω' (Prod.map L L ⁻¹' Γ)) : (i.transport L h).order = i.order :=
  (rfl)

end WaveFrontSeminormIndex

namespace WaveFrontSpace

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The transport $`L^* : \mathcal{D}'_{\Gamma}(\Omega) \to \mathcal{D}'_{L^* \Gamma}(\Omega')` as a
linear map, before its continuity is proved. -/
private def transportₗ (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (h' : MapsTo L.toContinuousLinearEquiv.symm Ω Ω') :
    WaveFrontSpace Ω Γ →ₗ[ℂ] WaveFrontSpace Ω' (Prod.map L L ⁻¹' Γ) where
  toFun u := mk (Distribution.transportCLM L.toContinuousLinearEquiv h u.toDistribution) <| by
    rw [waveFrontSet_transportCLM _ h h', LinearIsometryEquiv.adjoint_toContinuousLinearEquiv_symm,
      LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact preimage_mono u.waveFrontSet_toDistribution_subset
  map_add' u v := ext (by simp)
  map_smul' c u := ext (by ext φ; simp)

private theorem toDistribution_transportₗ (L : E' ≃ₗᵢ[ℝ] E)
    (h : MapsTo L.toContinuousLinearEquiv Ω' Ω) (h' : MapsTo L.toContinuousLinearEquiv.symm Ω Ω')
    (u : WaveFrontSpace Ω Γ) :
    (transportₗ L h h' u).toDistribution =
      Distribution.transportCLM L.toContinuousLinearEquiv h u.toDistribution :=
  toDistribution_mk _ _

private theorem seminorm_transportₗ (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (h' : MapsTo L.toContinuousLinearEquiv.symm Ω Ω')
    (i : WaveFrontSeminormIndex Ω' (Prod.map L L ⁻¹' Γ)) (u : WaveFrontSpace Ω Γ) :
    WaveFrontSpace.seminorm i (transportₗ L h h' u) =
      WaveFrontSpace.seminorm (i.transport L h) u := by
  -- The localized Fourier transform of `L^* u` at `η` is that of `u` at `L η`, and `L` maps `V`
  -- onto `L V` preserving norms.
  refine le_antisymm (seminorm_le_bound i _ (apply_nonneg _ _) fun η hη ↦ ?_)
    (seminorm_le_bound _ u (apply_nonneg _ _) fun ζ hζ ↦ ?_)
  · have hle := le_seminorm (i.transport L h) u (η := L η) (by simpa using hη)
    rw [toDistribution_transportₗ, Distribution.localFourier_transportCLM,
      LinearIsometryEquiv.adjoint_toContinuousLinearEquiv_symm, LinearIsometryEquiv.coe_coe'']
    rwa [WaveFrontSeminormIndex.transport_order, WaveFrontSeminormIndex.transport_cutoff,
      LinearIsometryEquiv.norm_map] at hle
  · have hle := le_seminorm i (transportₗ L h h' u) (η := L.symm ζ) hζ
    rwa [toDistribution_transportₗ, Distribution.localFourier_transportCLM,
      LinearIsometryEquiv.adjoint_toContinuousLinearEquiv_symm, LinearIsometryEquiv.coe_coe'',
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at hle

/-- *Transport along a linear isometry in the normal topology.* Let {lean}`L : E' ≃ₗᵢ[ℝ] E` identify
{lean}`Ω'` with {lean}`Ω`. The transport $`L^* T = \varphi \mapsto T(\varphi \circ L^{-1})`
({name}`Distribution.transportCLM`) is a continuous linear map from $`\mathcal{D}'_{\Gamma}(\Omega)`
to $`\mathcal{D}'_{L^* \Gamma}(\Omega')`, where
$`L^* \Gamma = \{(x, \xi) \mid (L(x), L(\xi)) \in \Gamma\}`. -/
def transportCLM (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (h' : MapsTo L.toContinuousLinearEquiv.symm Ω Ω') :
    WaveFrontSpace Ω Γ →L[ℂ] WaveFrontSpace Ω' (Prod.map L L ⁻¹' Γ) :=
  ⟨transportₗ L h h', by
    refine continuous_linearMap_of_le _ ?_ fun i ↦ ⟨WaveFrontSpace.seminorm (i.transport L h),
      continuous_seminorm _, fun u ↦ (seminorm_transportₗ L h h' i u).le⟩
    have hcomp : ⇑(toDistribution ∘ₗ transportₗ (Γ := Γ) L h h') =
        Distribution.transportCLM L.toContinuousLinearEquiv h ∘ toDistribution :=
      funext (toDistribution_transportₗ L h h')
    rw [hcomp]
    exact (Distribution.transportCLM L.toContinuousLinearEquiv h).continuous.comp
      continuous_toDistribution⟩

@[simp]
theorem toDistribution_transportCLM (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (h' : MapsTo L.toContinuousLinearEquiv.symm Ω Ω') (u : WaveFrontSpace Ω Γ) :
    (transportCLM L h h' u).toDistribution =
      Distribution.transportCLM L.toContinuousLinearEquiv h u.toDistribution :=
  toDistribution_transportₗ L h h' u

/-- The seminorm $`\|L^* T\|_{\varphi, V, N}` is the seminorm
$`\|T\|_{\varphi \circ L^{-1}, L V, N}`. -/
@[simp]
theorem seminorm_transportCLM (L : E' ≃ₗᵢ[ℝ] E) (h : MapsTo L.toContinuousLinearEquiv Ω' Ω)
    (h' : MapsTo L.toContinuousLinearEquiv.symm Ω Ω')
    (i : WaveFrontSeminormIndex Ω' (Prod.map L L ⁻¹' Γ)) (u : WaveFrontSpace Ω Γ) :
    WaveFrontSpace.seminorm i (transportCLM L h h' u) =
      WaveFrontSpace.seminorm (i.transport L h) u :=
  seminorm_transportₗ L h h' i u

end WaveFrontSpace

end TauCeti
