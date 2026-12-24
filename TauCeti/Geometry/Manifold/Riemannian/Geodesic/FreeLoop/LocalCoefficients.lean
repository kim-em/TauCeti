/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.CompactApproximation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Coherence
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the free loop space with local coefficients from broken geodesics

Let $`M` be a Riemannian manifold whose distance is the Riemannian distance, and let $`r` be a
radius such that the tangent ball of radius $`r` at every point is a normal domain. The closed
broken geodesics through the tuples of the distance cuts $`\mathcal{L}^nM` form a cocone
$`\operatorname{geo}^n : \mathcal{L}^nM \to \mathcal{L}M` over the sequence of distance cuts
({name}`TauCeti.Manifold.cyclicDistanceCutCocone`), and singular homology with constant coefficients
turns it into a colimit cocone
({name}`TauCeti.Manifold.isColimitMapCoconeSingularHomologyCyclicDistanceCutCocone`). This file
proves the same with local coefficients: for every local system $`L` on the free loop space,

$`H_k(\mathcal{L}M; L) = \operatorname{colim}_n H_k(\mathcal{L}^nM; (\operatorname{geo}^n)^* L)`

({forward}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyCyclicDistanceCutCocone`). The same
holds over a union $`S` of path components of the free loop space, such as the contractible loops
$`\mathcal{L}_0M`, for every local system $`L` on $`S`, with the parts
$`(\operatorname{geo}^n)^{-1}(S)` of the distance cuts:
$`H_k(S; L) = \operatorname{colim}_n H_k((\operatorname{geo}^n)^{-1}(S); (\operatorname{geo}^n)^* L)`
({forward}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyRestrictPreimageCyclicDistanceCutCocone`).
Local systems pulled back from $`M` along the evaluation of a loop at its base point, such as the
orientation system of $`M`, are examples, but $`L` need not be of this form: its monodromy along a
loop of loops, such as the rotation of a loop, need not be seen at the base points.

It is the compact-approximation criterion with local coefficients for a coherent approximation,
{name}`TauCeti.LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox`:
the broken geodesics approximate the free loop space coherently on compact sets
({name}`TauCeti.Manifold.isCoherentCompactApprox_cyclicDistanceCutCocone`, from
{module}`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Coherence`), and so do their
restrictions over $`S`
({name}`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.restrictPreimage`).

## Main results

* {forward}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyCyclicDistanceCutCocone`: the
  homology of the free loop space with local coefficients is the colimit of the homology of the
  distance cuts.
* {forward}`TauCeti.Manifold.isColimitWhiskerOverTwistedHomologyRestrictPreimageCyclicDistanceCutCocone`:
  the same for a union of path components of the free loop space.

## References

* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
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

/-! ### The colimit with local coefficients -/

section Colimit

variable {δ : (n : ℕ) → Fin (n + 1) → ℝ}

/-- *The homology of the free loop space with local coefficients is the colimit of the homology of
the distance cuts.* For cut-offs $`\delta n i < r` which grow from each stage to the next,
$`\delta n i \le \delta (n + 1) j`, and with {lean}`δ 0 0` positive, and for a local system
{lean}`L` on the free loop space, the broken-geodesic maps
$`\operatorname{geo}^n : \mathcal{L}^nM \to \mathcal{L}M` induce an isomorphism
$`\operatorname{colim}_n H_k(\mathcal{L}^nM; (\operatorname{geo}^n)^* L) \cong H_k(\mathcal{L}M; L)`.
-/
def isColimitWhiskerOverTwistedHomologyCyclicDistanceCutCocone {R : Type*} [Ring R]
    (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    (L : LocalCoefficientSystem.{_, u, max u w} R (cyclicDistanceCutCocone hr hlt hpos.le hδ).pt)
    (k : ℕ) :
    IsColimit ((LocalCoefficientSystem.overTwistedHomologyCocone L k).whisker
      ((cyclicDistanceCutFunctor M hpos.le hδ).toOver _
        (cyclicDistanceCutCocone hr hlt hpos.le hδ).ι.app
        (cyclicDistanceCutCocone hr hlt hpos.le hδ).w)) :=
  LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox _ L
    (isCoherentCompactApprox_cyclicDistanceCutCocone hr hpos hlt hδ) k

/-! ### Unions of components of the free loop space -/

section Component

variable {S : Set (MooreFreeLoopSpace M)}

/-- *The homology of a union of components of the free loop space with local coefficients is the
colimit of the homology of its parts of the distance cuts.* Let {lean}`S` be a union of path
components of the free loop space, such as the contractible loops $`\mathcal{L}_0M`. For cut-offs
$`\delta n i < r` which grow from each stage to the next, $`\delta n i \le \delta (n + 1) j`, and
with {lean}`δ 0 0` positive, and for a local system {lean}`L` on {lean}`S`, the restrictions of the
broken-geodesic maps to the parts $`(\operatorname{geo}^n)^{-1}(S)` of the distance cuts
({name}`CategoryTheory.Limits.Cocone.restrictPreimage`) induce an isomorphism
$`\operatorname{colim}_n H_k((\operatorname{geo}^n)^{-1}(S); (\operatorname{geo}^n)^* L) \cong H_k(S; L)`.
-/
def isColimitWhiskerOverTwistedHomologyRestrictPreimageCyclicDistanceCutCocone {R : Type*}
    [Ring R] (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r)
    (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)
    (L : LocalCoefficientSystem.{_, u, max u w} R
      ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).pt)
    (k : ℕ) :
    IsColimit ((LocalCoefficientSystem.overTwistedHomologyCocone L k).whisker
      (((cyclicDistanceCutCocone hr hlt hpos.le hδ).preimageFunctor S).toOver _
        ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).ι.app
        ((cyclicDistanceCutCocone hr hlt hpos.le hδ).restrictPreimage S).w)) :=
  LocalCoefficientSystem.isColimitWhiskerOverTwistedHomologyCoconeOfIsCoherentCompactApprox _ L
    ((isCoherentCompactApprox_cyclicDistanceCutCocone hr hpos hlt hδ).restrictPreimage hS) k

end Component

end Colimit

end TauCeti.Manifold
