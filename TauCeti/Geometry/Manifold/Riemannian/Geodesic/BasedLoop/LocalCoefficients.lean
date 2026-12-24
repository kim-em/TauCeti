/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.CompactApproximation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.BasedLoop.Coherence
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the based loop space with local coefficients from broken geodesics

Let $`M` be a Riemannian manifold whose distance is the Riemannian distance, and let $`r` be a
radius such that the tangent ball of radius $`r` at every point is a normal domain. The closed
broken geodesics through the tuples of the based distance cuts $`\mathcal{L}^n_x M` at a point $`x`
form a cocone $`\operatorname{geo}^n : \mathcal{L}^n_x M \to \Omega_x M` with apex the Moore loops
based at $`x` ({name}`TauCeti.Manifold.basedCyclicDistanceCutCocone`), and singular homology with
constant coefficients turns it into a colimit cocone
({name}`TauCeti.Manifold.isColimitMapCoconeSingularHomologyBasedCyclicDistanceCutCocone`). This file
proves the same with local coefficients: for every local system $`L` on the based loop space,

$`H_k(\Omega_x M; L) = \operatorname{colim}_n H_k(\mathcal{L}^n_x M; (\operatorname{geo}^n)^* L)`

({forward}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyBasedCyclicDistanceCutCocone`). The
same holds over a union $`S` of path components of the based loop space, such as the contractible
loops based at $`x`, for every local system $`L` on $`S`, with the parts
$`(\operatorname{geo}^n)^{-1}(S)` of the based distance cuts:
$`H_k(S; L) = \operatorname{colim}_n H_k((\operatorname{geo}^n)^{-1}(S); (\operatorname{geo}^n)^* L)`,
in the namespace TauCeti.Manifold
({forward (full := TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyRestrictPreimageBasedCyclicDistanceCutCocone)}`isColimitWhiskerOverTwistedHomologyRestrictPreimageBasedCyclicDistanceCutCocone`).
These are the based forms of
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.LocalCoefficients")}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyCyclicDistanceCutCocone`
and
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.LocalCoefficients")}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyRestrictPreimageCyclicDistanceCutCocone`.

It is the compact-approximation criterion with local coefficients for a coherent approximation,
{name}`TauCeti.LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox`:
the based broken geodesics approximate the based loop space coherently on compact sets
({name}`TauCeti.Manifold.isCoherentCompactApprox_basedCyclicDistanceCutCocone`), and so do their
restrictions over $`S`
({name}`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.restrictPreimage`).

## Main results

* {forward}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyBasedCyclicDistanceCutCocone`: the
  homology of the based loop space with local coefficients is the colimit of the homology of the
  based distance cuts.
* {forward}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyRestrictPreimageBasedCyclicDistanceCutCocone`:
  the same for a union of path components of the based loop space.

## References

* J. Milnor, _Morse theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16 (the approximation of the based path space by broken geodesics).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §13.2, Propositions 13.2.2 and
  13.2.3.
* A. Hatcher, _Algebraic Topology_, Section 3.H, for homology with local coefficients.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Limits Manifold Metric Set
open scoped ContDiff Manifold NNReal

noncomputable section

namespace TauCeti.Manifold

universe u w

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {δ : (n : ℕ) → Fin (n + 1) → ℝ}

/-- *The homology of the based loop space with local coefficients is the colimit of the homology of
the based distance cuts.* For cut-offs $`\delta n i < r` which grow from each stage to the next,
$`\delta n i \le \delta (n + 1) j`, and with {lean}`δ 0 0` positive, a point {lean}`x` of {lean}`M`
and a local system {lean}`L` on the Moore loop space based at {lean}`x`, the based broken-geodesic
maps $`\operatorname{geo}^n : \mathcal{L}^n_x M \to \Omega_x M` induce an isomorphism
$`\operatorname{colim}_n H_k(\mathcal{L}^n_x M; (\operatorname{geo}^n)^* L) \cong H_k(\Omega_x M; L)`.
-/
def isColimitWhiskerOverTwistedHomologyBasedCyclicDistanceCutCocone {R : Type*} [Ring R]
    (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) (x : M)
    (L : LocalCoefficientSystem.{_, u, max u w} R
      (basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).pt)
    (k : ℕ) :
    IsColimit ((LocalCoefficientSystem.overTwistedHomologyCocone L k).whisker
      ((basedCyclicDistanceCutFunctor M hpos.le hδ x).toOver _
        (basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).ι.app
        (basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).w)) :=
  LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox _ L
    (isCoherentCompactApprox_basedCyclicDistanceCutCocone hr hpos hlt hδ x) k

/-- *The homology of a union of components of the based loop space with local coefficients is the
colimit of the homology of its parts of the based distance cuts.* Let {lean}`x` be a point of
{lean}`M` and {lean}`S` a union of path components of the Moore loop space based at {lean}`x`, such
as the contractible loops. For cut-offs $`\delta n i < r` which grow from each stage to the next,
$`\delta n i \le \delta (n + 1) j`, and with {lean}`δ 0 0` positive, and for a local system
{lean}`L` on {lean}`S`, the restrictions of the based broken-geodesic maps to the parts
$`(\operatorname{geo}^n)^{-1}(S)` of the based distance cuts
({name}`CategoryTheory.Limits.Cocone.restrictPreimage`) induce an isomorphism
$`\operatorname{colim}_n H_k((\operatorname{geo}^n)^{-1}(S); (\operatorname{geo}^n)^* L) \cong H_k(S; L)`.
-/
def isColimitWhiskerOverTwistedHomologyRestrictPreimageBasedCyclicDistanceCutCocone {R : Type*}
    [Ring R] {x : M} {S : Set (MooreLoopSpace M x)} (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    (L : LocalCoefficientSystem.{_, u, max u w} R
      ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).restrictPreimage S).pt)
    (k : ℕ) :
    IsColimit ((LocalCoefficientSystem.overTwistedHomologyCocone L k).whisker
      (((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).preimageFunctor S).toOver _
        ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).restrictPreimage S).ι.app
        ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).restrictPreimage S).w)) :=
  LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox _ L
    ((isCoherentCompactApprox_basedCyclicDistanceCutCocone hr hpos hlt hδ x).restrictPreimage hS) k

end TauCeti.Manifold
