/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.ClusterSet
import TauCeti.Analysis.Normed.Module.Ball.Cut
import scripts.DocRoles

set_option doc.verso true

/-!
# The two boundary pieces of a crosscut, and choosing between them

Write $`\Omega = f '' U` for the image of an open $`U \subseteq \mathbb{C}` under a conformal map,
and cut $`U` by a circle $`\operatorname{sphere}(\zeta, \rho)` into the near side
$`U \cap \operatorname{ball}(\zeta, \rho)`, the far side
$`U \setminus \operatorname{closedBall}(\zeta, \rho)` and the cut
$`U \cap \operatorname{sphere}(\zeta, \rho)` itself, with images $`A`, $`B` and $`\gamma`.
{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Image` observes that
$`\operatorname{frontier}(\Omega)` is then covered by $`\operatorname{frontier}(A)`,
$`\operatorname{frontier}(B)` and $`\operatorname{closure}(\gamma)`, and studies the *middle piece*
$`\operatorname{frontier}(\Omega) \cap \operatorname{closure}(\gamma)`. This file studies the other
two pieces,

> $`P = \operatorname{frontier}(\Omega) \cap \operatorname{closure}(A)` and
$`Q = \operatorname{frontier}(\Omega) \cap \operatorname{closure}(B)`,

and proves two facts about them that the Carathéodory boundary correspondence needs of the cut:

* *the two pieces already cover, with no leftover*: $`\operatorname{frontier}(\Omega) = P \cup Q`
  ({forward}`TauCeti.frontier_image_eq_union_inter_closure_image`). There is no third piece to
  account for, because the cut clings to _both_ sides — in a normed space the cutting sphere is
  adherent to the ball it bounds and to the exterior of the closed ball alike — so the middle piece
  lies inside $`P \cap Q` rather than beside them;
* *a preconnected complement chooses between them*: if a set $`S \subseteq \mathbb{C}` contains
  $`P \cap Q` and $`\operatorname{frontier}(\Omega) \setminus S` is preconnected, then
  $`P \subseteq S` or $`Q \subseteq S`
  ({forward}`TauCeti.subset_or_subset_of_isPreconnected_frontier_image_sdiff`).

## What is settled here, and what is not

Both facts are proved outright: no statement below takes an unproved input as a hypothesis, and none
asks for a Jordan curve theorem, for local connectedness of $`\Omega` at its boundary, or for an
estimate on $`f`. The dichotomy is a statement about an arbitrary set $`S`, and its hypotheses —
that $`S` swallows $`P \cap Q` and that what is left of the image boundary is preconnected — are
conditions on $`S`, discharged by whoever supplies one.

What is _not_ settled here is the _choice of boundary arc_ that
{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Jordan` and
{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Arc` both name as the step left open,
namely which arc of $`\operatorname{frontier}(\Omega)` a short image crosscut cuts off. Feeding a
boundary arc to the dichotomy needs $`P \cap Q` to be no larger than the middle piece,
$`\operatorname{frontier}(\Omega) \cap \operatorname{closure}(A) \cap \operatorname{closure}(B) \subseteq \operatorname{closure}(\gamma)`
— the assertion that the two sides of the crosscut cling to the image boundary only along the
crosscut. That is a planar-separation statement this development does not have, and it is a
prerequisite to be proved on its own, not something to assume; so no theorem here is stated in a
shape that presumes it.

The two pieces are stated with $`\operatorname{closure}(A)` rather than
$`\operatorname{frontier}(A)`, the shape the crosscut criterion
{name (scope := "TauCeti.Analysis.Complex.Conformal.CutDiameter")}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.CutDiameter` consumes being the latter. A
consumer converts between the two with
{name (scope := "TauCeti.Topology.Frontier")}`TauCeti.frontier_inter_closure_eq_frontier_inter_frontier`
of {module}`TauCeti.Topology.Frontier`, applied to {lean}`Set.image_mono Set.inter_subset_left` on
the near side and to {lean}`Set.image_mono Set.sdiff_subset` on the far side: on the frontier of a
set, adherence to a subset is membership of that subset's frontier, for any subset and with no
hypothesis on $`f`. The closure shape is used throughout because it needs nothing more than
continuity of $`f`.

## Which piece is which

Each piece captures the boundary behaviour of $`f` over its own side of the cutting circle: a value
$`f` clusters at over a boundary point of $`U` strictly inside the circle lies in $`P`, and one over
a boundary point strictly outside lies in $`Q`
({forward}`TauCeti.clusterSetOn_subset_frontier_inter_closure_image_inter_ball` and its far-side
companion). Together with the surjectivity of the boundary correspondence
({name}`TauCeti.biUnion_clusterSetOn_eq_frontier_image`) this says which part of
$`\operatorname{frontier}(\Omega)` each piece is responsible for, and it is how a caller who has
confined one piece to a small $`S` tells which of the two alternatives of the dichotomy it is in.

## Generality

Everything below is stated for maps of $`\mathbb{C}` on an arbitrary open $`U`, as in
{module -checked}`TauCeti.Analysis.Complex.Conformal.CutDiameter`; nothing asks
$`U \cap \operatorname{sphere}(\zeta, \rho)` to be a crosscut, or $`\zeta` to lie on
$`\operatorname{frontier}(U)`. The metric step that never mentions a map — that both sides of a cut
cling to the cutting sphere — is stated for a seminormed real vector space in
{module}`TauCeti.Analysis.Normed.Module.Ball.Cut` and consumed here. Only the cluster-set lemmas ask
$`f` to be holomorphic and injective; the splitting and the dichotomy need no more than continuity,
and the radius is unrestricted apart from $`\rho \ne 0`, which is what makes the cutting sphere
adherent to the ball.

## Main results

* {forward}`TauCeti.image_inter_sphere_subset_closure_image_inter_ball` and
  {forward}`TauCeti.image_inter_sphere_subset_closure_image_sdiff_closedBall` — the image of the cut
  is adherent to the images of both sides, and hence
  {forward}`TauCeti.frontier_inter_closure_image_inter_sphere_subset_inter` — the middle piece lies
  in both boundary pieces.
* {forward}`TauCeti.frontier_image_subset_union_closure_image` and
  {forward}`TauCeti.frontier_image_eq_union_inter_closure_image` — *the splitting*: the two boundary
  pieces cover the boundary of the image, with no third piece.
* {forward}`TauCeti.clusterSetOn_subset_frontier_inter_closure_image_inter_ball` and
  {forward}`TauCeti.clusterSetOn_subset_frontier_inter_closure_image_sdiff_closedBall` — each piece
  captures the values $`f` clusters at over the boundary points of $`U` on its own side of the
  circle.
* {forward}`TauCeti.subset_or_subset_of_isPreconnected_frontier_image_sdiff` — *the dichotomy*: a
  set containing the intersection of the two pieces and with preconnected complement in the image
  boundary contains one of the two pieces.

## References

* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, §2.2–2.3.
* P. L. Duren, _Univalent Functions_, Ch. 3.
-/

public section

namespace TauCeti

open Metric Set Topology

variable {f : ℂ → ℂ} {U : Set ℂ} {ζ w : ℂ} {ρ : ℝ}

/-! ## The cut clings to both sides -/

/-- *The image of the cut is adherent to the image of the near side.* For {lean}`f` continuous on an
open {lean}`U` and a cutting circle of nonzero radius, {lean}`f '' (U ∩ sphere ζ ρ)` lies in the
closure of {lean}`f '' (U ∩ ball ζ ρ)`.

The metric content is {name}`TauCeti.inter_sphere_subset_closure_inter_ball`: the part of the
cutting sphere inside an open set is adherent to the near side of the cut. Continuity of {lean}`f`
along the near side carries that adherence to the images, by
{name}`ContinuousWithinAt.mem_closure_image`. Neither holomorphy nor injectivity is used. -/
theorem image_inter_sphere_subset_closure_image_inter_ball (hUo : IsOpen U)
    (hfc : ContinuousOn f U) (hρ : ρ ≠ 0) :
    f '' (U ∩ sphere ζ ρ) ⊆ closure (f '' (U ∩ ball ζ ρ)) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ((hfc z hz.1).mono inter_subset_left).mem_closure_image
    (inter_sphere_subset_closure_inter_ball hUo ζ hρ hz)

/-- *The image of the cut is adherent to the image of the far side.* The mirror of
{name}`TauCeti.image_inter_sphere_subset_closure_image_inter_ball`, on
{name}`TauCeti.inter_sphere_subset_closure_sdiff_closedBall`: in a normed space the cutting sphere
is adherent to the exterior of the closed ball as well as to the open one, so the cut is separated
from neither side. -/
theorem image_inter_sphere_subset_closure_image_sdiff_closedBall (hUo : IsOpen U)
    (hfc : ContinuousOn f U) (hρ : ρ ≠ 0) :
    f '' (U ∩ sphere ζ ρ) ⊆ closure (f '' (U \ closedBall ζ ρ)) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ((hfc z hz.1).mono sdiff_subset).mem_closure_image
    (inter_sphere_subset_closure_sdiff_closedBall hUo ζ hρ hz)

/-- *The middle piece belongs to both boundary pieces.* The part
{lean}`frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ))` of the image boundary that the image of
the cut clings to lies in $`P` and in $`Q` alike.

This is why the covering below has no leftover: the middle piece of
{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Image` is not a third piece beside
$`P` and $`Q` but a part of their intersection, and it is the part that
{name (scope := "TauCeti.Analysis.Complex.Conformal.Crosscut.Image")}`TauCeti.diam_frontier_inter_closure_image_inter_sphere_le`
and the length--area method make small.
-/
theorem frontier_inter_closure_image_inter_sphere_subset_inter (hUo : IsOpen U)
    (hfc : ContinuousOn f U) (hρ : ρ ≠ 0) :
    frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ)) ⊆
      frontier (f '' U) ∩ closure (f '' (U ∩ ball ζ ρ)) ∩
        (frontier (f '' U) ∩ closure (f '' (U \ closedBall ζ ρ))) := by
  refine fun p hp => ⟨⟨hp.1, ?_⟩, hp.1, ?_⟩
  · exact closure_minimal (image_inter_sphere_subset_closure_image_inter_ball hUo hfc hρ)
      isClosed_closure hp.2
  · exact closure_minimal (image_inter_sphere_subset_closure_image_sdiff_closedBall hUo hfc hρ)
      isClosed_closure hp.2

/-! ## The splitting of the image boundary -/

/-- *The boundary of the image is covered by the closures of the images of the two sides.* No
third set is needed: the image of the cut is adherent to both sides, so its closure adds nothing.

The decomposition {lean}`U = (U ∩ ball ζ ρ) ∪ (U \ closedBall ζ ρ) ∪ (U ∩ sphere ζ ρ)` is
{name}`TauCeti.image_eq_image_inter_ball_union_image_sdiff_closedBall_union_image_inter_sphere`;
taking closures, {lean}`frontier (f '' U) ⊆ closure (f '' U)` splits into the three closures, and
the third is absorbed by {name}`TauCeti.image_inter_sphere_subset_closure_image_inter_ball`. -/
theorem frontier_image_subset_union_closure_image (hUo : IsOpen U) (hfc : ContinuousOn f U)
    (hρ : ρ ≠ 0) :
    frontier (f '' U) ⊆
      closure (f '' (U ∩ ball ζ ρ)) ∪ closure (f '' (U \ closedBall ζ ρ)) := by
  have himg : f '' U =
      f '' (U ∩ ball ζ ρ) ∪ f '' (U \ closedBall ζ ρ) ∪ f '' (U ∩ sphere ζ ρ) :=
    image_eq_image_inter_ball_union_image_sdiff_closedBall_union_image_inter_sphere f
  have hγ : closure (f '' (U ∩ sphere ζ ρ)) ⊆ closure (f '' (U ∩ ball ζ ρ)) :=
    closure_minimal (image_inter_sphere_subset_closure_image_inter_ball hUo hfc hρ) isClosed_closure
  refine frontier_subset_closure.trans ?_
  rw [himg, closure_union, closure_union]
  exact union_subset (union_subset subset_union_left subset_union_right)
    (hγ.trans subset_union_left)

/-- *A circle splits the boundary of the image in two.* The two boundary pieces

>
$`P = \operatorname{frontier}(f '' U) \cap \operatorname{closure}(f '' (U \cap \operatorname{ball}(\zeta, \rho)))`
and >
$`Q = \operatorname{frontier}(f '' U) \cap \operatorname{closure}(f '' (U \setminus \operatorname{closedBall}(\zeta, \rho)))`

cover {lean}`frontier (f '' U)` exactly, with the middle piece lying in both by
{name}`TauCeti.frontier_inter_closure_image_inter_sphere_subset_inter`.

{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Image` records the weaker covering by
$`\operatorname{frontier}(A)`, $`\operatorname{closure}(\gamma)` and $`\operatorname{frontier}(B)`
as elementary set theory that nothing there consumes; the sharpening to a two-piece cover is what
the dichotomy below runs on, a third piece being exactly what would defeat a connectivity argument.
-/
theorem frontier_image_eq_union_inter_closure_image (hUo : IsOpen U) (hfc : ContinuousOn f U)
    (hρ : ρ ≠ 0) :
    frontier (f '' U) = frontier (f '' U) ∩ closure (f '' (U ∩ ball ζ ρ)) ∪
      frontier (f '' U) ∩ closure (f '' (U \ closedBall ζ ρ)) := by
  rw [← inter_union_distrib_left]
  exact (inter_eq_left.mpr (frontier_image_subset_union_closure_image hUo hfc hρ)).symm

/-! ## Which piece a boundary point falls in -/

/-- *A boundary value reached from inside the cutting circle lies in the near piece.* For {lean}`f`
holomorphic and injective on an open {lean}`U` and a point {lean}`w` of {lean}`frontier U` strictly
inside {lean}`sphere ζ ρ`, every value {lean}`f` clusters at when {lean}`w` is approached along
{lean}`U` lies in {lean}`frontier (f '' U) ∩ closure (f '' (U ∩ ball ζ ρ))`.

The cluster set is local ({name}`TauCeti.clusterSetOn_inter_of_mem_nhds`), so the approach set may
be cut down to {lean}`U ∩ ball ζ ρ`, the trace on {lean}`U` of a neighbourhood of {lean}`w`; cluster
values along a set are adherent to its image, and they lie on {lean}`frontier (f '' U)` by
properness of a conformal map. -/
theorem clusterSetOn_subset_frontier_inter_closure_image_inter_ball (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hw : w ∈ frontier U) (hwρ : dist w ζ < ρ) :
    clusterSetOn f U w ⊆ frontier (f '' U) ∩ closure (f '' (U ∩ ball ζ ρ)) := by
  refine subset_inter (clusterSetOn_subset_frontier_image hUo hd hinj hw) ?_
  rw [← clusterSetOn_inter_of_mem_nhds (f := f) (U := U) (isOpen_ball.mem_nhds (mem_ball.mpr hwρ))]
  exact clusterSetOn_subset_closure_image

/-- *A boundary value reached from outside the cutting circle lies in the far piece.* The mirror of
{name}`TauCeti.clusterSetOn_subset_frontier_inter_closure_image_inter_ball`: for {lean}`w` on
{lean}`frontier U` strictly outside {lean}`sphere ζ ρ`, the complement of {lean}`closedBall ζ ρ` is
the neighbourhood of {lean}`w` the approach set is cut down to.

Together with the surjectivity of the boundary correspondence
({name}`TauCeti.biUnion_clusterSetOn_eq_frontier_image`) the two statements say which part of
{lean}`frontier (f '' U)` each piece is responsible for: everything reached from the far arc of
{lean}`frontier U` lies in the far piece, so a caller who knows two such values far apart knows that
the far piece is not the small one. -/
theorem clusterSetOn_subset_frontier_inter_closure_image_sdiff_closedBall (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hw : w ∈ frontier U) (hwρ : ρ < dist w ζ) :
    clusterSetOn f U w ⊆ frontier (f '' U) ∩ closure (f '' (U \ closedBall ζ ρ)) := by
  refine subset_inter (clusterSetOn_subset_frontier_image hUo hd hinj hw) ?_
  have hmem : (closedBall ζ ρ)ᶜ ∈ 𝓝 w :=
    isClosed_closedBall.isOpen_compl.mem_nhds (by simpa [mem_closedBall] using not_le.mpr hwρ)
  rw [sdiff_eq, ← clusterSetOn_inter_of_mem_nhds (f := f) (U := U) hmem]
  exact clusterSetOn_subset_closure_image

/-! ## Choosing between the two pieces -/

/-- *A preconnected complement chooses between the two boundary pieces.* If a set {lean}`S` contains
the intersection $`P \cap Q` of the two pieces and {lean}`frontier (f '' U) \ S` is preconnected,
then $`P \subseteq S` or $`Q \subseteq S`.

It is pure connectivity: the two pieces are closed and cover {lean}`frontier (f '' U)` by
{name}`TauCeti.frontier_image_eq_union_inter_closure_image`, so they cover
{lean}`frontier (f '' U) \ S`, on which they are disjoint because their intersection was put into
{lean}`S`; {name}`isPreconnected_iff_subset_of_disjoint_closed` therefore confines that difference
to one of them, and the _other_ piece is then trapped inside {lean}`S`.

Both hypotheses are conditions on {lean}`S` alone, so a caller supplies them for the {lean}`S` it
has in hand; a small {lean}`S` then makes one of the two pieces small. Nothing here says which sets
{lean}`S` a crosscut admits: that needs $`P \cap Q` to be no larger than the middle piece
({name}`TauCeti.frontier_inter_closure_image_inter_sphere_subset_inter` gives only the other
inclusion), which is a planar-separation question not settled here. -/
theorem subset_or_subset_of_isPreconnected_frontier_image_sdiff (hUo : IsOpen U)
    (hfc : ContinuousOn f U) (hρ : ρ ≠ 0) {S : Set ℂ}
    (hS : frontier (f '' U) ∩ closure (f '' (U ∩ ball ζ ρ)) ∩
        closure (f '' (U \ closedBall ζ ρ)) ⊆ S)
    (hpre : IsPreconnected (frontier (f '' U) \ S)) :
    frontier (f '' U) ∩ closure (f '' (U ∩ ball ζ ρ)) ⊆ S ∨
      frontier (f '' U) ∩ closure (f '' (U \ closedBall ζ ρ)) ⊆ S := by
  have hcov : frontier (f '' U) \ S ⊆ frontier (f '' U) ∩ closure (f '' (U ∩ ball ζ ρ)) ∪
      frontier (f '' U) ∩ closure (f '' (U \ closedBall ζ ρ)) := by
    intro p hp
    rw [← frontier_image_eq_union_inter_closure_image hUo hfc hρ]
    exact hp.1
  have hdisj : (frontier (f '' U) \ S) ∩
      (frontier (f '' U) ∩ closure (f '' (U ∩ ball ζ ρ)) ∩
        (frontier (f '' U) ∩ closure (f '' (U \ closedBall ζ ρ)))) = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    exact hp.1.2 (hS ⟨hp.2.1, hp.2.2.2⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _
    (isClosed_frontier.inter isClosed_closure) (isClosed_frontier.inter isClosed_closure)
    hcov hdisj with h | h
  · refine Or.inr fun p hp => ?_
    by_contra hpS
    exact hpS (hS ⟨h ⟨hp.1, hpS⟩, hp.2⟩)
  · refine Or.inl fun p hp => ?_
    by_contra hpS
    exact hpS (hS ⟨hp, (h ⟨hp.1, hpS⟩).2⟩)

end TauCeti
