/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# Group actions by isometries and the $`H^2` realization of the Laplacian

Let $`M` be a closed manifold modelled on $`\mathbb{R}^n`, $`n \ne 0`, with a smooth Riemannian
metric, and write $`\Delta_M` for the $`H^2` realization of the complexified operator $`-\Delta` on
complex $`L^2` ({name}`TauCeti.chartSobolevRealization`), with domain the Sobolev space $`H^2(M)` of
an arbitrary chart partition. This file shows that the invariant functions of a finite group of
isometries reduce it.

* For a group $`G` acting on $`M` by smooth maps preserving the metric, each unitary
  $`f \mapsto f (g^{-1} \cdot \cdot)` of $`L^2(M)` ({name}`TauCeti.lpKoopman`) preserves $`H^2(M)`
  and commutes with $`\Delta_M`
  ({forward}`TauCeti.Manifold.SobolevH1.intertwines_chartSobolevRealization_lpKoopman`).
* When $`G` is finite, the orthogonal projection onto the invariant functions $`L^2(M)^G` is the
  average of these unitaries, so $`L^2(M)^G` *reduces* $`\Delta_M`
  ({forward}`TauCeti.Manifold.SobolevH1.isReducing_chartSobolevRealization_invariants`), and the
  reduced part, the restriction of $`\Delta_M` to $`L^2(M)^G`, has compact resolvent
  ({forward}`TauCeti.Manifold.SobolevH1.hasCompactResolvent_chartSobolevRealization_restrict_invariants`).

The first statement follows from the naturality of $`\Delta_M` under Riemannian isometries
({name}`TauCeti.Manifold.SobolevH1.mem_graph_chartSobolevRealization_compMeasurePreserving_iff`).

## References

* P. Bérard, _Transplantation et isospectralité. I_, Math. Ann. 292 (1992), §II.
* K. Schmüdgen, _Unbounded Self-adjoint Operators on Hilbert Space_, Springer GTM 265 (2012),
  Section 1.4 (reducing subspaces).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace Distributions

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Group

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  (hG : ∀ (g : G) (x : M) (u w : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    ⟪mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x u,
      mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x w⟫_ℝ = ⟪u, w⟫_ℝ)

/-- *Isometries commute with the $`H^2` realization of the Laplacian.* For a group acting on a
closed manifold by smooth maps preserving the metric, the unitary
$`f \mapsto f (g^{-1} \cdot \cdot)` of complex $`L^2(M)` preserves the domain $`H^2(M)` of the
$`H^2` realization of the complexified operator $`-\Delta` and commutes with it. -/
theorem intertwines_chartSobolevRealization_lpKoopman (g : G) :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).Intertwines
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two)
      (lpKoopman ℂ ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) g) := by
  rw [LinearPMap.intertwines_iff_forall_mem_graph]
  intro p hp
  simpa only [lpKoopman_apply, RiemannianIsometry.coe_constSMul] using
    (mem_graph_chartSobolevRealization_compMeasurePreserving_iff hc ψ hψ hc ψ hψ
      (RiemannianIsometry.constSMul g⁻¹ (hG g⁻¹))).2 hp

/-- *Invariant functions reduce the $`H^2` realization of the Laplacian.* For a finite group acting
on a closed manifold by smooth maps preserving the metric, the subspace $`L^2(M)^G` of invariant
complex functions reduces the $`H^2` realization of the complexified operator $`-\Delta`: the
orthogonal projection onto it, the average of the action over {lean}`G`, preserves $`H^2(M)` and
commutes with the operator. -/
theorem isReducing_chartSobolevRealization_invariants [Finite G] :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).IsReducing
      (lpKoopman ℂ ℂ 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M)
        (fun g ↦ measurePreserving_smul_riemannianVolume g (hG g))).invariants :=
  isUnitary_lpKoopman.isReducing_invariants fun g x y h ↦
    LinearPMap.intertwines_iff_forall_mem_graph.1
      (intertwines_chartSobolevRealization_lpKoopman hc ψ hψ hG g) (x, y) h

/-- *The $`H^2` Laplacian on invariant functions has compact resolvent.* For a finite group acting
on a closed manifold by smooth maps preserving the metric, the restriction of the $`H^2` realization
of the complexified operator $`-\Delta` to the subspace $`L^2(M)^G` of invariant complex functions
has compact resolvent. -/
theorem hasCompactResolvent_chartSobolevRealization_restrict_invariants [Finite G] :
    ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
        (ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) M))
        zero_le_two).restrict
      (isReducing_chartSobolevRealization_invariants hc ψ hψ
        hG).isInvariant.apply_mem).HasCompactResolvent :=
  (isReducing_chartSobolevRealization_invariants hc ψ hψ hG).hasCompactResolvent_restrict <|
    IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization
      hasSmoothPositiveDensity_riemannianVolume hc ψ hψ
      isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami two_pos
      integral_inner_complexifyLinearMap_neg_smoothLaplaceBeltrami

end Group

end TauCeti.Manifold.SobolevH1
