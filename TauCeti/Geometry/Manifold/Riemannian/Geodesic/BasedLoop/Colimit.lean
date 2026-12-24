/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.BasedLoop.Coherence
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
import scripts.DocRoles

set_option doc.verso true

/-!
# The colimit of the based distance cuts is weakly equivalent to the based loop space

Let $`M` be a Riemannian manifold whose distance is the Riemannian distance, and let $`r` be a
radius such that the tangent ball of radius $`r` at every point is a normal domain. For cut-offs
$`\delta n i < r` which grow from each stage to the next and start positive, and a point $`x` of
$`M`, the based distance cuts

$`\mathcal{L}^n_x M = \{q \in M^{n+1} \mid q_0 = x,\ d(q_i, q_{i-1}) \le \delta(n, i)\}`

form a sequence $`\mathcal{L}^0_x M \to \mathcal{L}^1_x M \to \cdots` whose maps repeat the first
vertex ({name}`TauCeti.basedCyclicDistanceCutFunctor`), and the closed broken geodesics
$`\operatorname{geo}^n : \mathcal{L}^n_x M \to \Omega_x M` through the tuples, Moore loops based at
$`x`, form a cocone over it ({name}`TauCeti.Manifold.basedCyclicDistanceCutCocone`). This file shows
that the map

$`\operatorname{colim} \operatorname{geo}^n : \operatorname{colim}_n \mathcal{L}^n_x M \to \Omega_x M`

from the colimit of the sequence in {name}`TopCat`, with its final topology, to the Moore loop space
based at $`x` is a weak homotopy equivalence
({forward}`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_basedCyclicDistanceCutCocone`). This is
the based form of the comparison of the broken-geodesic approximation with the free loop space,
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Colimit")}`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_cyclicDistanceCutCocone`.
The same holds for a union $`S` of path components of the based loop space, such as the contractible
loops based at $`x`, with the parts $`(\operatorname{geo}^n)^{-1}(S)` of the based distance cuts in
place of the $`\mathcal{L}^n_x M`
({forward}`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_restrictPreimage_basedCyclicDistanceCutCocone`).

Both statements combine two facts. The cocone of based broken geodesics approximates the based loop
space coherently on compact sets
({name}`TauCeti.Manifold.isCoherentCompactApprox_basedCyclicDistanceCutCocone`), and so do its
restrictions to unions of path components
({name}`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.restrictPreimage`). The maps of the
sequence of based distance cuts are closed embeddings of Hausdorff spaces
({name}`TauCeti.isClosedEmbedding_basedCyclicDistanceCutFunctor_map_succ`), so the colimit
approximates itself coherently ({name}`TauCeti.TopCat.isCoherentCompactApprox_of_isColimit`). A
morphism between two coherent approximations of the same diagram is a weak homotopy equivalence
({name}`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence`).

## Main results

* {forward}`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_basedCyclicDistanceCutCocone`: the map
  from the colimit of the based distance cuts to the based loop space is a weak homotopy
  equivalence.
* {forward}`TauCeti.Manifold.isWeakHomotopyEquivalence_desc_restrictPreimage_basedCyclicDistanceCutCocone`:
  the same over a union of path components of the based loop space.

## References

* J. Milnor, _Morse theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16 (the approximation of the based path space by broken geodesics).
* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open Bundle CategoryTheory Limits Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {δ : (n : ℕ) → Fin (n + 1) → ℝ}

include hr in
/-- *The colimit of the based distance cuts is weakly equivalent to the based loop space.* Let the
cut-offs $`\delta n i < r` grow from each stage to the next and start positive, and let {lean}`x` be
a point of {lean}`M`. For every colimit {lean}`c` of the sequence of based distance cuts
$`\mathcal{L}^0_x M \to \mathcal{L}^1_x M \to \cdots` in {name}`TopCat`, the map
$`\operatorname{colim} \operatorname{geo}^n : c \to \Omega_x M` induced by the based broken
geodesics is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_desc_basedCyclicDistanceCutCocone (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) (x : M)
    {c : Cocone (basedCyclicDistanceCutFunctor M hpos.le hδ x)} (hc : IsColimit c) :
    (hc.desc (basedCyclicDistanceCutCocone hr hlt hpos.le hδ x)).hom.IsWeakHomotopyEquivalence :=
  -- The stages are `TopCat.of` bundles, whose carriers instance search does not unfold; the `T1`
  -- instance of the underlying based cut is supplied by hand.
  have (n : ℕ) : T1Space ((basedCyclicDistanceCutFunctor M hpos.le hδ x).obj n) :=
    inferInstanceAs (T1Space (basedCyclicDistanceCut (X := M) (δ n) x))
  TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit hc
    (fun n ↦ (TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ
      (isClosedEmbedding_basedCyclicDistanceCutFunctor_map_succ M hpos.le hδ x) hc n).isEmbedding)
    (isCoherentCompactApprox_basedCyclicDistanceCutCocone hr hpos hlt hδ x)

include hr in
/-- *The colimit of the based distance cuts over a union of path components is weakly equivalent to
it.* Let the cut-offs $`\delta n i < r` grow from each stage to the next and start positive, let
{lean}`x` be a point of {lean}`M` and let {lean}`S` be a union of path components of the Moore loop
space based at {lean}`x`, such as the contractible loops. For every colimit {lean}`c` in
{name}`TopCat` of the sequence of the parts $`(\operatorname{geo}^n)^{-1}(S)` of the based distance
cuts over {lean}`S`, the map $`c \to S` induced by the based broken geodesics is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_desc_restrictPreimage_basedCyclicDistanceCutCocone {x : M}
    {S : Set (MooreLoopSpace M x)} (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    {c : Cocone ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).preimageFunctor S)}
    (hc : IsColimit c) :
    ContinuousMap.IsWeakHomotopyEquivalence
      (hc.desc ((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).restrictPreimage S)).hom :=
  -- The stages are `TopCat.of` bundles assembled by `preimageFunctor`, whose carriers instance
  -- search does not unfold; the `T1` instance of the underlying preimage is supplied by hand.
  have (n : ℕ) :
      T1Space (((basedCyclicDistanceCutCocone hr hlt hpos.le hδ x).preimageFunctor S).obj n) :=
    inferInstanceAs (T1Space (basedCyclicDistanceCutBrokenGeodesic hr (hlt n) x ⁻¹' S))
  TauCeti.TopCat.isWeakHomotopyEquivalence_desc_of_isColimit hc
    (fun n ↦ (TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit_of_succ
      (fun k ↦ (basedCyclicDistanceCutCocone hr hlt hpos.le hδ
        x).isClosedEmbedding_preimageFunctor_map S
          (isClosedEmbedding_basedCyclicDistanceCutFunctor_map_succ M hpos.le hδ x k))
      hc n).isEmbedding)
    ((isCoherentCompactApprox_basedCyclicDistanceCutCocone hr hpos hlt hδ x).restrictPreimage hS)

end TauCeti.Manifold
