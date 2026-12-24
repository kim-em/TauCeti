/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Transplantation
import TauCeti.Geometry.Manifold.Riemannian.Covering.Deck
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Invariants.H2
import scripts.DocRoles

set_option doc.verso true

/-!
# Transplantation of the $`H^2` realization of the Laplacian along finite coverings

Let a finite group $`G` act on a closed manifold $`M` modelled on $`\mathbb{R}^n`, $`n \ne 0`, and
let $`q : M \to N` be a quotient covering map for this action ({name}`IsQuotientCoveringMap` for
$`q` and $`G`) which is a local Riemannian isometry onto a closed Riemannian manifold $`N`, both
metrics being smooth. This is the situation of the projection $`X \to X / H` onto the quotient by a
finite group of isometries acting freely. The normalized pullback $`J = |G|^{-1/2} q^*` is a linear
isometry from the complex $`L^2(N)` to the complex $`L^2(M)`
({name}`IsQuotientCoveringMap.normalizedPullbackLp`), onto the deck-invariant elements
({name}`IsQuotientCoveringMap.mem_range_normalizedPullbackLp_iff`).

Write $`\Delta_M` and $`\Delta_N` for the $`H^2` realizations of the complexified operators
$`-\Delta` of $`M` and $`N` ({name}`TauCeti.chartSobolevRealization`), whose domains are the Sobolev
spaces $`H^2(M)` and $`H^2(N)` ({name}`TauCeti.mem_domain_chartSobolevRealization_iff`), read
through arbitrary chart partitions of $`M` and $`N`. This file shows that $`J` identifies $`H^2(N)`
with the deck-invariant part of $`H^2(M)` and transports $`\Delta_N` to the restriction of
$`\Delta_M` to the deck-invariant subspace:

* $`(J(u), J(w))` lies on the graph of $`\Delta_M` exactly when $`(u, w)` lies on the graph of
  $`\Delta_N`
  ({forward}`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_normalizedPullbackLp_iff`),
  so $`J` intertwines $`\Delta_N` and $`\Delta_M`
  ({forward}`TauCeti.Manifold.SobolevH1.intertwines_chartSobolevRealization_normalizedPullbackLp`);
* $`J(u)` lies in $`H^2(M)` exactly when $`u` lies in $`H^2(N)`
  ({forward}`TauCeti.Manifold.SobolevH1.normalizedPullbackLp_mem_domain_chartSobolevRealization_iff`),
  and then $`\Delta_M(J(u)) = J(\Delta_N(u))`
  ({forward}`TauCeti.Manifold.SobolevH1.chartSobolevRealization_normalizedPullbackLp`);
* $`J` maps $`H^2(N)` onto the deck-invariant elements of $`H^2(M)`
  ({forward}`TauCeti.Manifold.SobolevH1.map_normalizedPullbackLp_domain_chartSobolevRealization`);
* $`J` intertwines the resolvents: $`J \circ (z - \Delta_N)^{-1} = (z - \Delta_M)^{-1} \circ J` at
  every common resolvent point $`z`
  ({forward}`TauCeti.Manifold.SobolevH1.normalizedPullbackLp_comp_resolvent_chartSobolevRealization`);
* $`J` maps the eigenspace $`\ker (\Delta_N - \mu)` onto the deck-invariant part of
  $`\ker (\Delta_M - \mu)`
  ({forward}`TauCeti.Manifold.SobolevH1.map_normalizedPullbackLp_ker_subScalar_chartSobolevRealization`),
  and intertwines the spectral projections, the orthogonal projections $`\Pi_{\mu}` onto these
  eigenspaces: $`J(\Pi^N_{\mu}(u)) = \Pi^M_{\mu}(J(u))`
  ({forward (full := TauCeti.Manifold.SobolevH1.normalizedPullbackLp_starProjection_ker_subScalar_chartSobolevRealization)}`normalizedPullbackLp_starProjection_ker_subScalar_chartSobolevRealization`).

The $`H^2` realization is the complexification of the self-adjoint realization $`\Delta^+` of the
nonnegative Laplacian on real $`L^2`, the operator of the Dirichlet form: a pair of complex
functions lies on the graph of $`\Delta_M` exactly when the pairs of their real parts and of their
imaginary parts lie on that of $`\Delta^+_M`
({name}`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp`).
The normalized pullback commutes with taking real and imaginary parts
({name}`IsQuotientCoveringMap.compLp_normalizedPullbackLp`), and it transports $`\Delta^+_N` to
$`\Delta^+_M` with its domain
({name}`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_normalizedPullbackLp_iff`,
{name}`TauCeti.Manifold.SobolevH1.normalizedPullbackLp_mem_domain_negLaplacian_iff`). The statements
for $`\Delta_M` and $`\Delta_N` follow by splitting into real and imaginary parts.

For the spectral projections, the range of $`J` is the subspace $`L^2(M)^G` of deck-invariant
functions ({name}`IsQuotientCoveringMap.range_normalizedPullbackLp_eq_invariants`), which reduces
$`\Delta_M` because the deck transformations are isometries
({name}`TauCeti.Manifold.SobolevH1.isReducing_chartSobolevRealization_invariants`). So the
projection onto $`L^2(M)^G` maps $`\ker (\Delta_M - \mu)` into itself, and the projection of an
eigenfunction onto $`L^2(M)^G` is the transplant of an eigenfunction on $`N`
({name}`LinearPMap.IsReducing.apply_starProjection_ker_subScalar`).

## References

* P. Bérard, _Transplantation et isospectralité I_, Séminaire de Théorie spectrale et
  géométrie *9* (1990–1991), §II, Theorem 14, Lemma 16 and Comment 18, pp. 158–160.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N] [T2Space N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) y)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun y : N ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) y)]
  {G : Type*} [Group G] [MulAction G M] [Finite G] {q : M → N}
  (hq : IsQuotientCoveringMap q G)
  (hf : IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) q)
  {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
  {ι' : Type*} [Fintype ι'] {c' : ι' → OpenPartialHomeomorph N (CoordinateSpace n)}
  (hc' : ∀ i, c' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N)
  (ψ' : ∀ i, 𝓓(⟨(c' i).target, (c' i).open_target⟩, ℝ))
  (hψ' : ∀ y, ∑ i, (c' i).cutoffPullback (hc' i) (ψ' i) 1 y = 1)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- *Transplantation of the $`H^2` realization of the Laplacian.* For a finite quotient covering map
$`q : M \to N` which is a local Riemannian isometry and complex $`u, w \in L^2(N)`, the normalized
pullbacks satisfy $`\Delta_M(J(u)) = J(w)` exactly when $`\Delta_N u = w`, where $`\Delta_M` and
$`\Delta_N` are the $`H^2` realizations of the complexified operators $`-\Delta`: $`(J(u), J(w))`
lies on the graph of $`\Delta_M` exactly when $`(u, w)` lies on the graph of $`\Delta_N`. -/
theorem mem_graph_chartSobolevRealization_normalizedPullbackLp_iff
    {u w : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N)} :
    (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv u,
        hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv w) ∈
          (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
            (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
            zero_le_two).graph ↔
      (u, w) ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).graph := by
  simp only [mem_graph_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp,
    hq.compLp_normalizedPullbackLp (𝕜' := ℝ), mem_graph_negLaplacian_normalizedPullbackLp_iff hq hf]

/-- *The normalized pullback intertwines the $`H^2` realizations of the Laplacians.* For a finite
quotient covering map $`q : M \to N` which is a local Riemannian isometry, the normalized pullback
$`J : L^2(N) \to L^2(M)` maps $`H^2(N)` into $`H^2(M)`, and $`\Delta_M(J(u)) = J(\Delta_N(u))`
there. -/
theorem intertwines_chartSobolevRealization_normalizedPullbackLp :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).Intertwines
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two)
      (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toContinuousLinearMap :=
  LinearPMap.intertwines_iff_forall_mem_graph.2 fun _ hp ↦
    (mem_graph_chartSobolevRealization_normalizedPullbackLp_iff hq hf hc ψ hψ hc' ψ' hψ').2 hp

/-- *The normalized pullback identifies $`H^2(N)` with the invariant part of $`H^2(M)`.* For a
finite quotient covering map $`q : M \to N` which is a local Riemannian isometry, $`J(u)` lies in
the domain $`H^2(M)` of the $`H^2` realization of $`-\Delta` on {lean}`M` exactly when {lean}`u`
lies in $`H^2(N)`. -/
theorem normalizedPullbackLp_mem_domain_chartSobolevRealization_iff
    {u : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N)} :
    hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv u ∈
        (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).domain ↔
      u ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).domain := by
  simp only [mem_domain_chartSobolevRealization_iff_reCLM_compLp_imCLM_compLp,
    hq.compLp_normalizedPullbackLp (𝕜' := ℝ),
    normalizedPullbackLp_mem_domain_negLaplacian_iff hq hf]

/-- *The normalized pullback intertwines the $`H^2` realizations of the Laplacians.* For a finite
quotient covering map $`q : M \to N` which is a local Riemannian isometry and $`u \in H^2(N)`,
$`\Delta_M(J(u)) = J(\Delta_N(u))`. -/
@[simp]
theorem chartSobolevRealization_normalizedPullbackLp
    (u : (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
      (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
      zero_le_two).domain) :
    chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two
        ⟨hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv u,
          (normalizedPullbackLp_mem_domain_chartSobolevRealization_iff hq hf hc ψ hψ hc' ψ' hψ').2
            u.property⟩ =
      hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv
        (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
          zero_le_two u) :=
  ((intertwines_chartSobolevRealization_normalizedPullbackLp hq hf hc ψ hψ hc' ψ' hψ').apply_eq
    u).symm

/-- *The transplanted $`H^2` domain.* For a finite quotient covering map $`q : M \to N` which is a
local Riemannian isometry, the normalized pullback $`J : L^2(N) \to L^2(M)` maps $`H^2(N)` onto the
elements of $`H^2(M)` in its range, which are the deck-invariant elements
({name}`IsQuotientCoveringMap.mem_range_normalizedPullbackLp_iff`). -/
theorem map_normalizedPullbackLp_domain_chartSobolevRealization :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).domain.map (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toLinearMap =
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).domain ⊓
        LinearMap.range (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toLinearMap := by
  rw [inf_comm, ← Submodule.map_comap_eq]
  congr 1
  exact Submodule.ext fun _ ↦
    (normalizedPullbackLp_mem_domain_chartSobolevRealization_iff hq hf hc ψ hψ hc' ψ' hψ').symm

/-! ### Resolvents, eigenspaces and spectral projections -/

/-- *The normalized pullback intertwines the resolvents of the $`H^2` Laplacians.* For a finite
quotient covering map $`q : M \to N` which is a local Riemannian isometry and a common resolvent
point {lean}`z` of the $`H^2` realizations $`\Delta_N` and $`\Delta_M` of the complexified operators
$`-\Delta`, the normalized pullback $`J` satisfies
$`J \circ (z - \Delta_N)^{-1} = (z - \Delta_M)^{-1} \circ J`. -/
theorem normalizedPullbackLp_comp_resolvent_chartSobolevRealization {z : ℂ}
    (hzN : z ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
      (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
      zero_le_two).continuousResolventSet)
    (hzM : z ∈ (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
      zero_le_two).continuousResolventSet) :
    (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toContinuousLinearMap ∘L
        (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
          zero_le_two).resolvent z =
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).resolvent z ∘L
        (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toContinuousLinearMap :=
  (LinearPMap.intertwines_iff_comp_resolvent_eq hzN hzM).1
    (intertwines_chartSobolevRealization_normalizedPullbackLp hq hf hc ψ hψ hc' ψ' hψ')

/-- *Transplantation of the eigenspaces of the $`H^2` Laplacian.* For a finite quotient covering map
$`q : M \to N` which is a local Riemannian isometry, the normalized pullback $`J` maps the
eigenspace $`\ker (\Delta_N - \mu)` of the $`H^2` realization of the complexified operator
$`-\Delta` on {lean}`N` onto the elements of $`\ker (\Delta_M - \mu)` in its range, which are the
deck-invariant ones ({name}`IsQuotientCoveringMap.mem_range_normalizedPullbackLp_iff`). -/
theorem map_normalizedPullbackLp_ker_subScalar_chartSobolevRealization (μ : ℂ) :
    ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
        zero_le_two).subScalar μ).ker.map
          (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toLinearMap =
      ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).subScalar μ).ker ⊓
        LinearMap.range (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toLinearMap :=
  LinearPMap.map_ker_subScalar_eq_ker_subScalar_inf_range
    (fun _ _ ↦ mem_graph_chartSobolevRealization_normalizedPullbackLp_iff hq hf hc ψ hψ hc' ψ' hψ')
    μ

/-- *Transplantation of the spectral projections of the $`H^2` Laplacian.* For a finite quotient
covering map $`q : M \to N` which is a local Riemannian isometry, the normalized pullback
$`J : L^2(N) \to L^2(M)` intertwines the orthogonal projections $`\Pi_{\mu}` onto the eigenspaces
$`\ker (\Delta - \mu)` of the $`H^2` realizations of the complexified operators $`-\Delta` on
{lean}`N` and on {lean}`M`: $`J(\Pi^N_{\mu}(u)) = \Pi^M_{\mu}(J(u))`. -/
theorem normalizedPullbackLp_starProjection_ker_subScalar_chartSobolevRealization (μ : ℂ)
    [((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
      (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
      zero_le_two).subScalar μ).ker.HasOrthogonalProjection]
    [((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
      zero_le_two).subScalar μ).ker.HasOrthogonalProjection]
    (u : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N)) :
    hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv
        (((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc' ψ' hψ'
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) N))
          zero_le_two).subScalar μ).ker.starProjection u) =
      ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
          (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
          zero_le_two).subScalar μ).ker.starProjection
        (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv u) := by
  have := hq.contMDiffConstSMul_of_isLocalRiemannianIsometry hf
  -- the range of `J` is the deck-invariant subspace, which reduces `Δ_M`
  have hU := hq.range_normalizedPullbackLp_eq_invariants (𝕜 := ℂ) (F := ℂ) (p := 2)
    hf.inner_mfderiv
  have hR := isReducing_chartSobolevRealization_invariants hc ψ hψ (hq.inner_mfderiv_smul hf)
  have : (LinearMap.range (hq.normalizedPullbackLp (F := ℂ) ℂ 2
      hf.inner_mfderiv).toLinearMap).HasOrthogonalProjection :=
    hU ▸ isUnitary_lpKoopman.hasOrthogonalProjection_invariants
  -- `IsReducing` depends on the orthogonal-projection instance of the subspace, so a rewrite along
  -- `hU` has no type-correct motive; `convert` transports `hR`, closing the equation of subspaces
  -- with the hypothesis `hU`
  exact LinearPMap.IsReducing.apply_starProjection_ker_subScalar (by convert hR)
    (fun _ _ ↦ mem_graph_chartSobolevRealization_normalizedPullbackLp_iff hq hf hc ψ hψ hc' ψ' hψ')
    μ u

end TauCeti.Manifold.SobolevH1
