/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import TauCeti.Analysis.Normed.Module.DiamFrontier
public import TauCeti.Topology.ClusterSet
import TauCeti.Topology.MetricSpace.Cut
import scripts.DocRoles

set_option doc.verso true

/-!
# The piece a crosscut cuts off, measured by its boundary

{module}`TauCeti.Topology.MetricSpace.Cut` supplies the set-splitting lemmas that cut a set at a
point $`\zeta` by the circle $`\operatorname{sphere}(\zeta, \rho)`, leaving the _crosscut
neighbourhood_ $`U \cap \operatorname{ball}(\zeta, \rho)` of $`\zeta`, and
{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Basic` turns an oscillation bound on
that neighbourhood into a boundary limit for a _disc_ $`U`, by the maximum modulus principle. This
file carries that criterion to an arbitrary open $`U`, and supplies the oscillation bound for a
_conformal_ map, in the geometric form in which the Carathéodory boundary correspondence produces
it: the image of the crosscut neighbourhood is no wider than the image of the crosscut arc together
with the piece of $`\partial\Omega` that arc cuts off.

## The boundary of the image of a crosscut neighbourhood

Write $`\Omega = f '' U` for the image domain and
$`A = f '' (U \cap \operatorname{ball}(\zeta, \rho))` for the image of the crosscut neighbourhood,
$`f` being holomorphic and injective on the open set $`U`. Then
({forward}`TauCeti.frontier_image_inter_ball_subset`)

>
$`\operatorname{frontier}(A) \subseteq f '' (U \cap \operatorname{sphere}(\zeta, \rho)) \cup \operatorname{frontier}(\Omega)`:

the boundary of $`A` consists of the _image crosscut_ and of boundary points of $`\Omega`, and
nothing else.

Nothing in that statement distinguishes the two sides of the crosscut, nor uses any complex
analysis, so it is proved once and elsewhere:
{name}`TauCeti.frontier_image_subset_image_union_frontier_image` in
{module}`TauCeti.Topology.Frontier` splits an arbitrary set into two pieces $`s`, $`t` with disjoint
open images and a remainder $`u`, over arbitrary topological spaces. All that is spent here is the
open mapping theorem, which turns the two open sides of the crosscut into open images, and
{name}`Disjoint.image`, which makes those images disjoint from injectivity. Simple connectivity
plays no role, and neither does the geometry of $`\Omega` — nor even openness of $`U`, which enters
only when the splitting is produced.

Instantiating it at the near side and at the far side
$`U \setminus \operatorname{closedBall}(\zeta, \rho)`, which by
{name}`TauCeti.sdiff_sphere_eq_inter_ball_union_sdiff_closedBall` are disjoint and open and leave
exactly the crosscut arc, gives {forward}`TauCeti.frontier_image_inter_ball_subset` and
{forward}`TauCeti.frontier_image_sdiff_closedBall_subset`: a consumer may bound either side.

## From the boundary to the piece

A bounded set in a normed space is no wider than anything bounded that contains its frontier
({name}`TauCeti.diam_le_diam_of_frontier_subset`, in
{module}`TauCeti.Analysis.Normed.Module.DiamFrontier`), so the inclusion above is already a diameter
bound: for any $`E` containing the boundary points of $`\Omega` that lie on
$`\operatorname{frontier}(A)`,

>
$`\operatorname{diam} A \le \operatorname{diam}(f '' (U \cap \operatorname{sphere}(\zeta, \rho)) \cup E)`

({forward}`TauCeti.diam_image_inter_ball_le`), and likewise for the far side
({forward}`TauCeti.diam_image_sdiff_closedBall_le`). Feeding those bounds, one for each tolerance,
to the Cauchy criterion {name}`TauCeti.subsingleton_clusterSetOn_of_forall_exists` of
{module}`TauCeti.Topology.ClusterSet` — a diameter bound on the image of an approach region bounding
the distance between two of its values by {name}`Metric.dist_le_diam_of_mem` — gives the boundary
limit {forward}`TauCeti.exists_tendsto_nhdsWithin_of_forall_exists_diam_union_le` and, if the bounds
are available at every point of $`\operatorname{frontier}(U)`, the continuous extension to
$`\operatorname{closure}(U)`,
{forward}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le`.

This is the *geometric* counterpart of the analytic criterion
{name (scope := "TauCeti.Analysis.Complex.Conformal.Crosscut.Basic")}`TauCeti.exists_continuousOn_closedBall_eqOn`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Basic`. That one asks for a bound
on the values of $`f` along the crosscut arc _and along a collar_ of the boundary circle, and runs
on the maximum modulus principle; this one replaces the collar bound by a hypothesis about the
_image_, namely that the boundary points of $`\Omega` clinging to the cut-off piece can be enclosed
in a small set $`E`. That is the shape in which the two other inputs of Carathéodory's argument
arrive: the length–area method makes the image crosscut short, and local connectedness of
$`\partial\Omega` supplies the small connected $`E` joining its two ends. Neither is proved here;
what is proved here is that those two data suffice, with no maximum principle and no estimate on
$`f` inside the domain.

Nothing below assumes that $`\zeta` lies on $`\operatorname{frontier}(U)`, or that $`\Omega` is
anything but bounded, so the hypotheses stay checkable; only the final two theorems, which produce a
limit, ask $`\zeta` to be adherent to $`U`.

## Generality

The domain $`U` is an arbitrary open set rather than a disc. The disc is where the _inputs_ live —
{module -checked}`TauCeti.Analysis.Complex.Conformal.ShortCrosscut` makes an image crosscut of a
disc short — but nothing in the argument below uses the shape of $`U`, and the Carathéodory
correspondence is a statement about both a Jordan domain and the disc it is mapped from, so both
directions of it are served only by the general form. The cut itself is still a circle
$`\operatorname{sphere}(\zeta, \rho)`, which is what makes the crosscut neighbourhoods a
neighbourhood basis of $`\zeta`.

Everything below is stated for maps of $`\mathbb{C}`. The three steps that never mention a
holomorphic map are stated at their own generality elsewhere, and consumed here:
{name}`TauCeti.frontier_image_subset_image_union_frontier_image` for maps between arbitrary
topological spaces, {name}`TauCeti.diam_le_diam_of_frontier_subset` — through
{name}`TauCeti.diam_frontier` and {name}`IsPreconnected.inter_frontier_nonempty` — for an arbitrary
real normed space, and {name}`TauCeti.subsingleton_clusterSetOn_of_forall_exists` for a map between
metric spaces. What remains here is exactly the conformal content: the open mapping theorem, and the
reading of a circular cut as a crosscut.

## Main results

* {forward}`TauCeti.frontier_image_inter_ball_subset` and
  {forward}`TauCeti.frontier_image_sdiff_closedBall_subset` — the boundary of the image of either
  side of a crosscut is covered by the image crosscut and the boundary of the image domain.
* {forward}`TauCeti.diam_image_inter_ball_le` and {forward}`TauCeti.diam_image_sdiff_closedBall_le`
  — either side of a crosscut has image no wider than the image crosscut together with the boundary
  piece it cuts off.
* {forward}`TauCeti.subsingleton_clusterSetOn_of_forall_exists_diam_union_le` — small cut-off pieces
  make the boundary cluster set a subsingleton.
* {forward}`TauCeti.exists_tendsto_nhdsWithin_of_forall_exists_diam_union_le` and
  {forward}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le` — the resulting
  boundary limit and continuous extension to the closure.

## References

* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, §2.2–2.3.
* P. L. Duren, _Univalent Functions_, Ch. 3.
-/

public section

namespace TauCeti

open Bornology Complex Filter Metric Set Topology

variable {f : ℂ → ℂ} {U : Set ℂ} {ζ : ℂ} {ρ : ℝ}

/-! ## The boundary of the image of one side -/

/-- *The boundary of the image of a crosscut neighbourhood lies on the image crosscut and on the
boundary of the image domain.* For {lean}`f` holomorphic and injective on an open {lean}`U`, the
frontier of the image {lean}`f '' (U ∩ ball ζ ρ)` of the crosscut neighbourhood is covered by the
image {lean}`f '' (U ∩ sphere ζ ρ)` of the crosscut arc together with {lean}`frontier (f '' U)`.

This is {name}`TauCeti.frontier_image_subset_image_union_frontier_image` for the near side of the
crosscut, the two sides of which are disjoint and open and cover the domain apart from the crosscut
arc by {name}`TauCeti.eq_inter_ball_union_sdiff_closedBall_union_inter_sphere`. That lemma asks
nothing of {lean}`f` beyond openness and disjointness of the images of the two sides, so
{name}`TauCeti.isOpen_image_of_differentiableOn_of_injOn` is the only place the analytic hypotheses
enter, and {name}`Disjoint.image` reads the disjointness off injectivity alone. -/
theorem frontier_image_inter_ball_subset (hUo : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) :
    frontier (f '' (U ∩ ball ζ ρ)) ⊆ f '' (U ∩ sphere ζ ρ) ∪ frontier (f '' U) := by
  have hcov :=
    eq_inter_ball_union_sdiff_closedBall_union_inter_sphere (s := U) (x := ζ) (ρ := ρ)
  exact frontier_image_subset_image_union_frontier_image
    (isOpen_image_of_differentiableOn_of_injOn (hUo.inter isOpen_ball)
      (hd.mono inter_subset_left) (hinj.mono inter_subset_left))
    (isOpen_image_of_differentiableOn_of_injOn (hUo.sdiff isClosed_closedBall)
      (hd.mono sdiff_subset) (hinj.mono sdiff_subset))
    (disjoint_inter_ball_sdiff_closedBall.image hinj inter_subset_left sdiff_subset)
    inter_subset_left hcov.subset

/-- *The boundary of the image of the far side of a crosscut lies on the image crosscut and on the
boundary of the image domain.* The mirror of {name}`TauCeti.frontier_image_inter_ball_subset`: it is
{name}`TauCeti.frontier_image_subset_image_union_frontier_image` read across the crosscut: both
sides lie in {lean}`U`, so either may play the role of the side that lemma bounds. -/
theorem frontier_image_sdiff_closedBall_subset (hUo : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) :
    frontier (f '' (U \ closedBall ζ ρ)) ⊆ f '' (U ∩ sphere ζ ρ) ∪ frontier (f '' U) := by
  have hcov : U = U \ closedBall ζ ρ ∪ U ∩ ball ζ ρ ∪ U ∩ sphere ζ ρ := by
    calc
      U = U ∩ ball ζ ρ ∪ U \ closedBall ζ ρ ∪ U ∩ sphere ζ ρ :=
        eq_inter_ball_union_sdiff_closedBall_union_inter_sphere
      _ = U \ closedBall ζ ρ ∪ U ∩ ball ζ ρ ∪ U ∩ sphere ζ ρ := by
        rw [union_comm (U ∩ ball ζ ρ)]
  exact frontier_image_subset_image_union_frontier_image
    (isOpen_image_of_differentiableOn_of_injOn (hUo.sdiff isClosed_closedBall)
      (hd.mono sdiff_subset) (hinj.mono sdiff_subset))
    (isOpen_image_of_differentiableOn_of_injOn (hUo.inter isOpen_ball)
      (hd.mono inter_subset_left) (hinj.mono inter_subset_left))
    (disjoint_inter_ball_sdiff_closedBall.symm.image hinj sdiff_subset inter_subset_left)
    sdiff_subset hcov.subset

/-! ## The diameter of the cut-off piece -/

/-- *The image of a crosscut neighbourhood is no wider than the image crosscut together with the
boundary piece it cuts off.* If every boundary point of the image domain $`f '' U` that lies on the
frontier of {lean}`f '' (U ∩ ball ζ ρ)` belongs to a bounded set {lean}`E`, then the diameter of
that image is at most the diameter of {lean}`f '' (U ∩ sphere ζ ρ) ∪ E`.

This is {name}`TauCeti.frontier_image_inter_ball_subset` read through
{name}`TauCeti.diam_le_diam_of_frontier_subset` — a bounded set is no wider than anything bounded
containing its frontier — the two boundary hypotheses combining into the single inclusion
{lean}`frontier (f '' (U ∩ ball ζ ρ)) ⊆ f '' (U ∩ sphere ζ ρ) ∪ E` that lemma consumes. No estimate
on {lean}`f` is used, the width of the piece being entirely determined by the width of what bounds
it. -/
theorem diam_image_inter_ball_le (hUo : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hb : IsBounded (f '' U)) {E : Set ℂ} (hE : IsBounded E)
    (hEsub : frontier (f '' U) ∩ frontier (f '' (U ∩ ball ζ ρ)) ⊆ E) :
    diam (f '' (U ∩ ball ζ ρ)) ≤ diam (f '' (U ∩ sphere ζ ρ) ∪ E) :=
  diam_le_diam_of_frontier_subset (hb.subset (image_mono inter_subset_left))
    ((hb.subset (image_mono inter_subset_left)).union hE)
    fun _ hp => (frontier_image_inter_ball_subset hUo hd hinj hp).imp id fun h => hEsub ⟨h, hp⟩

/-- *The image of the far side of a crosscut is no wider than the image crosscut together with the
boundary piece it cuts off.* The mirror of {name}`TauCeti.diam_image_inter_ball_le`: whichever of
the two sides a boundary piece is supplied for, that side is the one bounded. -/
theorem diam_image_sdiff_closedBall_le (hUo : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hb : IsBounded (f '' U)) {E : Set ℂ} (hE : IsBounded E)
    (hEsub : frontier (f '' U) ∩ frontier (f '' (U \ closedBall ζ ρ)) ⊆ E) :
    diam (f '' (U \ closedBall ζ ρ)) ≤ diam (f '' (U ∩ sphere ζ ρ) ∪ E) :=
  diam_le_diam_of_frontier_subset (hb.subset (image_mono sdiff_subset))
    ((hb.subset (image_mono inter_subset_left)).union hE)
    fun _ hp =>
      (frontier_image_sdiff_closedBall_subset hUo hd hinj hp).imp id fun h => hEsub ⟨h, hp⟩

/-! ## The boundary limit -/

/-- *The crosscut criterion in geometric form, cluster-set version.* If for every $`\varepsilon > 0`
there is a crosscut radius $`\rho > 0` and a bounded set $`E` enclosing the boundary points of the
image domain that cling to the cut-off piece, such that the image crosscut together with $`E` has
diameter at most $`\varepsilon`, then {lean}`f` has at most one cluster value at {lean}`ζ` along
{lean}`U`.

This is {name}`TauCeti.diam_image_inter_ball_le` fed to the Cauchy criterion
{name}`TauCeti.subsingleton_clusterSetOn_of_forall_exists`: the crosscut neighbourhood is an
approach region, and {name}`Metric.dist_le_diam_of_mem` reads the diameter bound on its image as a
bound on the distance between two values of {lean}`f` there, the image being bounded because
$`f '' U` is. -/
theorem subsingleton_clusterSetOn_of_forall_exists_diam_union_le (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hb : IsBounded (f '' U))
    (h : ∀ ε > 0, ∃ ρ > 0, ∃ E : Set ℂ, IsBounded E ∧
      frontier (f '' U) ∩ frontier (f '' (U ∩ ball ζ ρ)) ⊆ E ∧
      diam (f '' (U ∩ sphere ζ ρ) ∪ E) ≤ ε) :
    (clusterSetOn f U ζ).Subsingleton := by
  refine subsingleton_clusterSetOn_of_forall_exists fun ε hε => ?_
  obtain ⟨ρ, hρ, E, hEb, hEsub, hEdiam⟩ := h ε hε
  exact ⟨ρ, hρ, fun _ hx _ hy => (dist_le_diam_of_mem (hb.subset (image_mono inter_subset_left))
    (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
    ((diam_image_inter_ball_le hUo hd hinj hb hEb hEsub).trans hEdiam)⟩

/-- *The crosscut criterion in geometric form, boundary-limit version.* A conformal map of a domain
with bounded image has a limit at a point {lean}`ζ` of its closure, along the domain, as soon as the
pieces it cuts off at {lean}`ζ` can be made small in the sense of
{name}`TauCeti.subsingleton_clusterSetOn_of_forall_exists_diam_union_le`.

The cluster set is a subsingleton by that theorem, and it is nonempty because {lean}`f` maps the
domain into the compact closure of its bounded image, which is what
{name}`TauCeti.exists_tendsto_of_clusterSetOn_subsingleton` needs. -/
theorem exists_tendsto_nhdsWithin_of_forall_exists_diam_union_le (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hb : IsBounded (f '' U))
    (hζ : ζ ∈ closure U)
    (h : ∀ ε > 0, ∃ ρ > 0, ∃ E : Set ℂ, IsBounded E ∧
      frontier (f '' U) ∩ frontier (f '' (U ∩ ball ζ ρ)) ⊆ E ∧
      diam (f '' (U ∩ sphere ζ ρ) ∪ E) ≤ ε) :
    ∃ v, Tendsto f (𝓝[U] ζ) (𝓝 v) :=
  exists_tendsto_of_clusterSetOn_subsingleton hb.isCompact_closure
    (fun w hw => subset_closure ⟨w, hw, rfl⟩) hζ
    (subsingleton_clusterSetOn_of_forall_exists_diam_union_le hUo hd hinj hb h)

/-- *The crosscut criterion in geometric form, continuous-extension version.* If the hypothesis of
{name}`TauCeti.exists_tendsto_nhdsWithin_of_forall_exists_diam_union_le` holds at _every_ boundary
point of the domain, the conformal map {lean}`f` extends continuously to {lean}`closure U`.

This is the shape the Carathéodory boundary correspondence is proved in once the two geometric
inputs are available: the length–area method makes the image crosscut short at some radius, and
local connectedness of the image boundary supplies the small set $`E` joining its ends. Nothing here
asserts that the extension is injective, which is an independent matter. For a disc,
{name (scope := "Mathlib.Analysis.InnerProductSpace.EuclideanDist")}`Metric.frontier_ball` and
{name (scope := "Mathlib.Analysis.InnerProductSpace.EuclideanDist")}`Metric.closure_ball` turn the
hypothesis and the conclusion into statements about $`\operatorname{sphere}(c, r)` and
$`\operatorname{closedBall}(c, r)`. -/
theorem exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hb : IsBounded (f '' U))
    (h : ∀ w ∈ frontier U, ∀ ε > 0, ∃ ρ > 0, ∃ E : Set ℂ, IsBounded E ∧
      frontier (f '' U) ∩ frontier (f '' (U ∩ ball w ρ)) ⊆ E ∧
      diam (f '' (U ∩ sphere w ρ) ∪ E) ≤ ε) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closure U) ∧ EqOn F f U :=
  exists_continuousOn_closure_eqOn_of_isBounded hd.continuousOn hb fun w hw =>
    subsingleton_clusterSetOn_of_forall_exists_diam_union_le hUo hd hinj hb (h w hw)

end TauCeti
