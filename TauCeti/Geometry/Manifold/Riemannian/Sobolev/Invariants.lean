/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Laplacian
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
public import TauCeti.RepresentationTheory.Continuous.Unitary.Reducing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian on the invariant functions of a finite group of isometries

Let a group $`G` act on a closed Riemannian manifold $`M` by smooth maps whose differentials
preserve the metric. Each translation $`x \mapsto g \cdot x` preserves the Riemannian volume
({name}`TauCeti.measurePreserving_smul_riemannianVolume`), so $`G` acts on $`L^2(M)` by the unitary
pullback representation $`(g \cdot f)(x) = f (g^{-1} \cdot x)` ({name}`TauCeti.lpKoopman`). Its
invariant vectors form the closed subspace $`L^2(M)^G` of the classes $`f` with
$`f (g \cdot x) = f x` almost everywhere ({name}`TauCeti.mem_invariants_lpKoopman_iff`).

The nonnegative Laplacian $`\Delta^+ = -\operatorname{div} \operatorname{grad}` of $`M`, realized as
a self-adjoint operator on $`L^2(M)` ({name}`TauCeti.Manifold.SobolevH1.negLaplacian`), is natural
under Riemannian isometries, so every $`g \cdot` preserves its domain and commutes with it
({forward}`TauCeti.Manifold.SobolevH1.intertwines_negLaplacian_lpKoopman`). When $`G` is finite, the
orthogonal projection onto $`L^2(M)^G` is the average $`f \mapsto |G|^{-1} \sum_g g \cdot f` of
these unitaries, so it too preserves the domain and commutes with $`\Delta^+`: the invariant
subspace *reduces* $`\Delta^+`
({forward}`TauCeti.Manifold.SobolevH1.isReducing_negLaplacian_invariants`). The reduced part, the
restriction of $`\Delta^+` to the invariant functions, is then self-adjoint
({forward}`TauCeti.Manifold.SobolevH1.isSelfAdjoint_negLaplacian_restrict_invariants`) with compact
resolvent
({forward}`TauCeti.Manifold.SobolevH1.hasCompactResolvent_negLaplacian_restrict_invariants`).

For a subgroup $`H` acting freely, the invariant subspace $`L^2(M)^H` is the image of $`L^2(M / H)`
under the normalized pullback along the quotient map (compare
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Covering")}`IsQuotientCoveringMap.mem_range_normalizedPullbackLp_iff`).
Since $`L^2(M)^H` reduces $`\Delta^+`, the spectral theory of $`\Delta^+` splits along
$`L^2(M) = L^2(M)^H \oplus (L^2(M)^H)^\perp`.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.intertwines_negLaplacian_lpKoopman`: each element of $`G`
  acts on $`L^2(M)` by a unitary preserving the domain of $`\Delta^+` and commuting with it.
* {forward}`TauCeti.Manifold.SobolevH1.isReducing_negLaplacian_invariants`: for finite $`G`, the
  subspace $`L^2(M)^G` of invariant functions reduces $`\Delta^+`.
* {forward}`TauCeti.Manifold.SobolevH1.isSelfAdjoint_negLaplacian_restrict_invariants`,
  {forward}`TauCeti.Manifold.SobolevH1.hasCompactResolvent_negLaplacian_restrict_invariants`: the
  restriction of $`\Delta^+` to $`L^2(M)^G` is self-adjoint with compact resolvent.

## References

* P. Bérard, _Transplantation et isospectralité. I_, Math. Ann. 292 (1992), §II.
* K. Schmüdgen, _Unbounded Self-adjoint Operators on Hilbert Space_, Springer GTM 265 (2012),
  Section 1.4 (reducing subspaces).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
  (hG : ∀ (g : G) (x : M) (u w : TangentSpace I x),
    ⟪mfderiv I I (g • ·) x u, mfderiv I I (g • ·) x w⟫_ℝ = ⟪u, w⟫_ℝ)

/-- *Isometries commute with the Laplacian.* For a group acting on a closed manifold by smooth maps
preserving the metric, the unitary $`f \mapsto f (g^{-1} \cdot \cdot)` of $`L^2(M)` preserves the
domain of $`\Delta^+` and commutes with it. -/
theorem intertwines_negLaplacian_lpKoopman (g : G) :
    (negLaplacian I M).Intertwines (negLaplacian I M)
      (lpKoopman ℝ ℝ 2 (riemannianVolume I M)
        (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) g) := by
  rw [LinearPMap.intertwines_iff_forall_mem_graph]
  intro p hp
  simpa only [lpKoopman_apply, RiemannianIsometry.coe_constSMul] using
    (mem_graph_negLaplacian_compMeasurePreserving_iff
      (RiemannianIsometry.constSMul g⁻¹ (hG g⁻¹))).2 hp

/-- *Invariant functions reduce the Laplacian.* For a finite group acting on a closed manifold by
smooth maps preserving the metric, the subspace $`L^2(M)^G` of invariant functions reduces
$`\Delta^+`: the orthogonal projection onto it, the average of the action over {lean}`G`, preserves
the domain of $`\Delta^+` and commutes with $`\Delta^+`. -/
theorem isReducing_negLaplacian_invariants [Finite G] :
    (negLaplacian I M).IsReducing
      (lpKoopman ℝ ℝ 2 (riemannianVolume I M)
        (fun g ↦ measurePreserving_smul_riemannianVolume g (hG g))).invariants :=
  isUnitary_lpKoopman.isReducing_invariants fun g x y h ↦
    LinearPMap.intertwines_iff_forall_mem_graph.1 (intertwines_negLaplacian_lpKoopman hG g)
      (x, y) h

/-- *The Laplacian on invariant functions is self-adjoint.* For a finite group acting on a closed
manifold by smooth maps preserving the metric, the restriction of $`\Delta^+` to the subspace
$`L^2(M)^G` of invariant functions is a self-adjoint operator on $`L^2(M)^G`. -/
theorem isSelfAdjoint_negLaplacian_restrict_invariants [Finite G] :
    IsSelfAdjoint ((negLaplacian I M).restrict
      (isReducing_negLaplacian_invariants hG).isInvariant.apply_mem) :=
  (isReducing_negLaplacian_invariants hG).isSelfAdjoint_restrict isSelfAdjoint_negLaplacian

variable [I.Boundaryless] in
/-- *The Laplacian on invariant functions has compact resolvent.* For a finite group acting on a
closed manifold by smooth maps preserving the metric, the restriction of $`\Delta^+` to the subspace
$`L^2(M)^G` of invariant functions has compact resolvent. Together with self-adjointness
({name}`TauCeti.Manifold.SobolevH1.isSelfAdjoint_negLaplacian_restrict_invariants`), this is the
hypothesis under which a spectrum consists of isolated eigenvalues of finite multiplicity. -/
theorem hasCompactResolvent_negLaplacian_restrict_invariants [Finite G] :
    ((negLaplacian I M).restrict
      (isReducing_negLaplacian_invariants hG).isInvariant.apply_mem).HasCompactResolvent :=
  (isReducing_negLaplacian_invariants hG).hasCompactResolvent_restrict
    hasCompactResolvent_negLaplacian

end TauCeti.Manifold.SobolevH1
