/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Covering
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1.ChartSobolev
import scripts.DocRoles

set_option doc.verso true

/-!
# Transplantation of the chart Sobolev space $`H^1` along finite coverings

Let a finite group $`G` act on a closed manifold $`M` modelled on $`\mathbb{R}^n`, $`n \ne 0`, and
let $`q : M \to N` be a quotient covering map for this action ({name}`IsQuotientCoveringMap` of $`q`
and $`G`) which is a local Riemannian isometry onto a closed Riemannian manifold $`N`, both metrics
being smooth. This is the situation of the projection $`X \to X / H` onto the quotient by a finite
group of isometries acting freely. The normalized pullback $`J = |G|^{-1/2} q^*` is a linear
isometry from the complex $`L^2(N)` to the complex $`L^2(M)`
({name}`IsQuotientCoveringMap.normalizedPullbackLp`), onto the deck-invariant elements
({name}`IsQuotientCoveringMap.mem_range_normalizedPullbackLp_iff`).

This file shows that $`J` identifies the Sobolev space $`H^1(N)` of a chart partition of $`N`
({name}`TauCeti.chartSobolevSpace`), the space of order one on which the pseudodifferential
operators of $`N` act, with the deck-invariant part of the chart space $`H^1(M)`:

* $`J(u)` lies in $`H^1(M)` exactly when $`u` lies in $`H^1(N)`
  ({forward}`TauCeti.Manifold.SobolevH1.normalizedPullbackLp_mem_range_chartSobolevToLp_iff`);
* $`J` maps $`H^1(N)` onto the deck-invariant elements of $`H^1(M)`
  ({forward}`TauCeti.Manifold.SobolevH1.map_normalizedPullbackLp_range_chartSobolevToLp`).

Here $`H^1(M)` and $`H^1(N)` are viewed inside $`L^2` through their inclusions
({name}`TauCeti.chartSobolevToLp`), and the chart partitions of $`M` and $`N` are arbitrary. The
order-two counterpart, for the domains $`H^2` of the Laplacians, is
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Transplantation.H2")}`TauCeti.Manifold.SobolevH1.normalizedPullbackLp_mem_domain_chartSobolevRealization_iff`.

The proof splits into real and imaginary parts. A complex function lies in the chart space $`H^1`
exactly when its real and imaginary parts are values of the Riemannian Sobolev space $`H^1`
({name}`TauCeti.Manifold.SobolevH1.mem_range_chartSobolevToLp_iff_reCLM_compLp_imCLM_compLp`), the
normalized pullback commutes with taking real and imaginary parts
({name}`IsQuotientCoveringMap.compLp_normalizedPullbackLp`), and it preserves the values of the
Riemannian space $`H^1`
({name}`TauCeti.Manifold.SobolevH1.normalizedPullbackLp_mem_range_toLp_iff`).

## References

* P. Bérard, _Transplantation et isospectralité I_, Séminaire de Théorie spectrale et
  géométrie *9* (1990–1991), §II, Lemma 16 and Comment 18, pp. 159–160.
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

/-- *The normalized pullback preserves $`H^1`.* For a finite quotient covering map $`q : M \to N`
which is a local Riemannian isometry, the normalized pullback $`J u \in L^2(M)` of a complex
$`u \in L^2(N)` lies in the Sobolev space $`H^1(M)` of a chart partition of {lean}`M` exactly when
{lean}`u` lies in the Sobolev space $`H^1(N)` of a chart partition of {lean}`N`. -/
theorem normalizedPullbackLp_mem_range_chartSobolevToLp_iff
    {u : Lp ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N)} :
    hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv u ∈
        LinearMap.range (chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) hc ψ
          hasSmoothPositiveDensity_riemannianVolume hψ zero_le_one).toLinearMap ↔
      u ∈ LinearMap.range (chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N) hc' ψ'
        hasSmoothPositiveDensity_riemannianVolume hψ' zero_le_one).toLinearMap := by
  simp only [mem_range_chartSobolevToLp_iff_reCLM_compLp_imCLM_compLp,
    hq.compLp_normalizedPullbackLp (𝕜' := ℝ), normalizedPullbackLp_mem_range_toLp_iff hq hf]

/-- *The transplanted $`H^1`.* For a finite quotient covering map $`q : M \to N` which is a local
Riemannian isometry, the normalized pullback $`J : L^2(N) \to L^2(M)` maps the Sobolev space
$`H^1(N)` of a chart partition of {lean}`N` onto the elements of the Sobolev space $`H^1(M)` of a
chart partition of {lean}`M` in its range, which are the deck-invariant elements
({name}`IsQuotientCoveringMap.mem_range_normalizedPullbackLp_iff`). -/
theorem map_normalizedPullbackLp_range_chartSobolevToLp :
    (LinearMap.range (chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) N) hc' ψ'
        hasSmoothPositiveDensity_riemannianVolume hψ' zero_le_one).toLinearMap).map
        (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toLinearMap =
      LinearMap.range (chartSobolevToLp (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) hc ψ
          hasSmoothPositiveDensity_riemannianVolume hψ zero_le_one).toLinearMap ⊓
        LinearMap.range (hq.normalizedPullbackLp ℂ 2 hf.inner_mfderiv).toLinearMap := by
  rw [inf_comm, ← Submodule.map_comap_eq]
  congr 1
  exact Submodule.ext fun _ ↦
    (normalizedPullbackLp_mem_range_chartSobolevToLp_iff hq hf hc ψ hψ hc' ψ' hψ').symm

end TauCeti.Manifold.SobolevH1
