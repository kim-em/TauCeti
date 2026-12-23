/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.CutDiameter
public import TauCeti.Topology.UniformlyLocallyConnected
import TauCeti.Analysis.Complex.Conformal.ClusterSet
import TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints
import scripts.DocRoles

set_option doc.verso true

/-!
# How a circle splits the image of a domain, and its boundary

{module}`TauCeti.Analysis.Complex.Conformal.Crosscut.Basic` cuts a disc $`\operatorname{ball}(c, r)`
at a boundary point $`\zeta` by the circle $`\operatorname{sphere}(\zeta, \rho)` and proves that the
two sides $`\operatorname{ball}(c, r) \cap \operatorname{ball}(\zeta, \rho)` and
$`\operatorname{ball}(c, r) \setminus \operatorname{closedBall}(\zeta, \rho)` are the two connected
components of what is left; for $`0 < \rho < 2 \cdot r` the piece
$`\operatorname{ball}(c, r) \cap \operatorname{sphere}(\zeta, \rho)` left over is then a genuine
_crosscut_, the single arc that {module}`TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints`
describes. {module}`TauCeti.Analysis.Complex.Conformal.CutDiameter` transports such a cut of an
_arbitrary_ open $`U` to a conformal image and bounds the width of the two sides by the width of the
image of the cut together with the boundary piece cut off. This file completes that picture on the
image side: it splits $`\operatorname{frontier}(f '' U)`, identifies the middle piece of that
splitting as a union of cluster sets of $`f` along the cut, and supplies — from local connectedness
of that frontier — a small connected boundary set enclosing that middle piece.

Nothing below assumes that $`U \cap \operatorname{sphere}(\zeta, \rho)` _is_ a crosscut. For an
arbitrary $`U` it may be empty, disconnected, or the whole circle, and it need not separate $`U`;
the statements are about that intersection as it stands, and the words _crosscut_, _arc_ and
_endpoint_ are used only where a hypothesis puts them there — for a disc, in
{forward}`TauCeti.isConnected_clusterSetOn_ball_inter_sphere`.

## The decomposition

Write $`\Omega = f '' U`, $`A = f '' (U \cap \operatorname{ball}(\zeta, \rho))`,
$`B = f '' (U \setminus \operatorname{closedBall}(\zeta, \rho))` for the images of the parts of $`U`
inside and outside the circle, and $`\gamma = f '' (U \cap \operatorname{sphere}(\zeta, \rho))` for
the image of the part on it, $`f` being holomorphic and injective on the open set $`U`. The three
parts cover $`U` — the two sides cover $`U \setminus \operatorname{sphere}(\zeta, \rho)` by
{name}`TauCeti.sdiff_sphere_eq_inter_ball_union_sdiff_closedBall` — so
$`\Omega = A \cup \gamma \cup B`, and the frontier of a union is covered by the frontiers of its
parts, so a frontier point of $`\Omega` is a frontier point of $`A`, a frontier point of $`B`, or an
adherent point of $`\gamma`:

>
$`\operatorname{frontier}(\Omega) \subseteq \operatorname{frontier}(A) \cup \operatorname{closure}(\gamma) \cup \operatorname{frontier}(B)`

This is the sense in which the circle _cuts the image boundary in two_: the two boundary pieces
$`\operatorname{frontier}(\Omega) \cap \operatorname{frontier}(A)` and
$`\operatorname{frontier}(\Omega) \cap \operatorname{frontier}(B)` cover
$`\operatorname{frontier}(\Omega)` apart from the *middle piece*
$`\operatorname{frontier}(\Omega) \cap \operatorname{closure}(\gamma)`, which for a bounded
$`\gamma` — $`\Omega` itself need not be bounded — is no wider than $`\gamma` itself
({forward}`TauCeti.diam_frontier_inter_closure_image_inter_sphere_le`) and by the length–area
estimate of {module -checked}`TauCeti.Analysis.Complex.Conformal.ShortCrosscut` can be made as small
as desired. That covering is elementary set theory and is not recorded as a lemma: nothing below
consumes it, every result here being about the middle piece itself. The covering that _is_ consumed
runs the other way, bounding the frontier of one side by the cut and the frontier of the whole
({name}`TauCeti.frontier_image_inter_ball_subset` of
{module}`TauCeti.Analysis.Complex.Conformal.CutDiameter`, whose topological core
{name}`TauCeti.frontier_image_subset_image_union_frontier_image` is in
{module}`TauCeti.Topology.Frontier`).

## The middle piece, and the connected boundary set enclosing it

The middle piece is not merely small, it is *exactly the values $`f` clusters at along the cut, at
the points of $`\operatorname{frontier}(U)` on the circle*
({forward}`TauCeti.frontier_inter_closure_image_inter_sphere_eq_biUnion_clusterSetOn`):

>
$`\operatorname{frontier}(\Omega) \cap \operatorname{closure}(\gamma) = \bigcup_{e \in \operatorname{frontier}(U) \cap \operatorname{sphere}(\zeta, \rho)} \operatorname{clusterSetOn}(f, S, e)`

for $`S = U \cap \operatorname{sphere}(\zeta, \rho)` the cut itself. For a crosscut of a disc the
index set is the two endpoints of the crosscut arc
({name}`TauCeti.sphere_inter_sphere_eq_pair_circleMap`); for a general domain it is the whole trace
of $`\operatorname{frontier}(U)` on the cutting circle, which is where $`S` can run out of the
domain, and the cluster sets at points of it not adherent to $`S` are empty. The equality itself
allows all of those cluster sets to be empty; as soon as $`\gamma` is bounded, each point of the
index set adherent to $`S` carries one ({name}`TauCeti.clusterSetOn_nonempty`), and for a crosscut
of a disc each is in fact a continuum
({forward}`TauCeti.isConnected_clusterSetOn_ball_inter_sphere`), so $`\gamma` clings to the boundary
of the image wherever the cut leaves the domain, and the middle piece is where it does so.

Both inclusions come from the same source. The closure of $`\gamma` is $`\gamma` together with those
cluster sets ({forward}`TauCeti.closure_image_inter_sphere_eq_union_biUnion_clusterSetOn`), because
closing $`U \cap \operatorname{sphere}(\zeta, \rho)` adds only points of
$`\operatorname{frontier}(U)` on the circle — that intersection has empty interior in the plane, so
its frontier is its whole closure — and a continuous $`f` contributes only its own values over the
cut itself. A value taken _on_ the cut lies in the open set $`\Omega`, which is disjoint from
$`\operatorname{frontier}(\Omega)`, so the middle piece can only consist of cluster values;
conversely each cluster value lies on $`\operatorname{frontier}(\Omega)`, since a conformal map is
proper ({name}`TauCeti.clusterSetOn_subset_frontier_image`), and is adherent to $`\gamma` by
construction.

What this does _not_ say is that those cluster sets are joined to one another: the identification is
of the middle piece with a union of cluster sets, not with a connected subset of
$`\operatorname{frontier}(\Omega)` running between them.

That nonemptiness is what the enclosure theorem consumes. If $`\operatorname{frontier}(\Omega)` is
uniformly locally connected — exactly local connectedness by
{name}`IsCompact.isUniformlyLocallyConnected_iff`, since $`\operatorname{frontier}(\Omega)` is
compact — then for every $`\varepsilon > 0` there is a single $`\delta > 0`, independent of the
centre $`\zeta` and the radius $`\rho` of the cutting circle, such that a $`\gamma` of diameter less
than $`\delta` has its whole middle piece enclosed in a _connected_ subset of
$`\operatorname{frontier}(\Omega)` of diameter at most $`\varepsilon`
({forward}`TauCeti.exists_isConnected_subset_frontier_image_of_diam_lt`), the general enclosure
statement {name}`TauCeti.IsUniformlyLocallyConnected.exists_isConnected_superset` applied to the
middle piece. This is where the local connectedness of $`\partial\Omega` that
{module}`TauCeti.Analysis.Complex.Conformal.CutDiameter` names as one of its two geometric inputs
enters, the other being the length–area estimate.

What is *not* proved here is that the resulting connected set encloses the boundary piece: that
$`\operatorname{frontier}(\Omega) \cap \operatorname{frontier}(A)` is contained in it together with
$`\gamma`. Classically that is a separation argument about the closed curve formed by the image of
the cut and the boundary set, and no part of it is claimed below.

## Generality

The domain $`U` is an arbitrary open set rather than a disc, matching
{module}`TauCeti.Analysis.Complex.Conformal.CutDiameter`, whose criterion
{name}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le` these results feed:
a disc-shaped input cannot be handed to a criterion stated for a general domain without first
specialising the criterion, and the Carathéodory correspondence is a statement about a Jordan domain
and the disc it is mapped from at once, so both directions of it are served only by the general
form. Nothing below uses the shape of $`U`; the two endpoints of a crosscut of a disc become the
trace of $`\operatorname{frontier}(U)` on the cutting circle, and the disc hypotheses
$`\operatorname{dist} \zeta c = r` and $`\rho < 2 \cdot r`, which made the cut a crosscut spanning
less than a half turn, disappear. The one statement that does use the disc is the continuum theorem
{forward}`TauCeti.isConnected_clusterSetOn_ball_inter_sphere`, whose input is that small balls meet
the crosscut in a subarc.

Everything here is stated for maps of $`\mathbb{C}`. The inputs that are not about conformality are
stated at their own generality elsewhere: {name}`TauCeti.diam_frontier` for an arbitrary real normed
space, {name}`TauCeti.IsUniformlyLocallyConnected` for an arbitrary pseudometric space, and the
splitting of the domain by the cutting sphere
({name}`TauCeti.sdiff_sphere_eq_inter_ball_union_sdiff_closedBall`) for an arbitrary set in an
arbitrary pseudometric space, in {module}`TauCeti.Topology.MetricSpace.Cut`.

## Main results

* {forward}`TauCeti.closure_image_inter_sphere_eq_union_biUnion_clusterSetOn` — the closure of the
  image of the cut is that image together with the cluster sets of $`f` along it.
* {forward}`TauCeti.closure_image_inter_sphere_subset_union_frontier_image` — an image crosscut is
  relatively closed in the image domain, and
  {forward}`TauCeti.disjoint_image_of_subset_closure_image_inter_sphere_union_frontier_image`
  — so a set disjoint from the crosscut has image disjoint from anything on its closure and the
  image boundary.
* {forward}`TauCeti.isConnected_clusterSetOn_ball_inter_sphere` — at an endpoint of a crosscut of a
  disc a cluster set is a continuum once $`f` is continuous along the crosscut with bounded image;
  its nonemptiness for a general domain is the generic {name}`TauCeti.clusterSetOn_nonempty`,
  applied to the cut.
* {forward}`TauCeti.frontier_inter_closure_image_inter_sphere_eq_biUnion_clusterSetOn` — the middle
  piece is _exactly_ the union of those cluster sets, its one-sided inclusion being
  {forward}`TauCeti.clusterSetOn_inter_sphere_subset_frontier_inter_closure_image`.
* {forward}`TauCeti.diam_frontier_inter_closure_image_inter_sphere_le` and
  {forward}`TauCeti.nonempty_frontier_inter_closure_image_inter_sphere` — for a bounded image of the
  cut, the middle piece is nonempty and no wider than that image. For a disc,
  {name}`TauCeti.nonempty_frontier_ball_inter_closure_ball_inter_sphere` in
  {module}`TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints` discharges the nonemptiness
  hypothesis of the second.
* {forward}`TauCeti.exists_isConnected_subset_frontier_image_of_diam_lt` — a uniformly locally
  connected image boundary encloses the middle piece of every small cut in a small connected
  boundary set, at a rate independent of the centre and radius of the cutting circle.

## References

* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, §2.2–2.3.
* P. L. Duren, _Univalent Functions_, Ch. 3.
-/

public section

namespace TauCeti

open Bornology Complex Filter Metric Set Topology

variable {f : ℂ → ℂ} {U K V : Set ℂ} {c ζ e : ℂ} {r ρ : ℝ}

/-! ## Where the cut leaves the domain -/

/-- The frontier of the intersection of a set with a circle is contained in that intersection
together with the points of the frontier of the set lying on the circle. This is
{name}`frontier_inter_subset` with the circle's own frontier and closure — both the circle itself —
filled in, and {lean}`closure U` split as {lean}`U ∪ frontier U`.

Kept private: it is the elementary topological step of
{forward}`TauCeti.closure_image_inter_sphere_eq_union_biUnion_clusterSetOn`, phrased for the one
shape of cut this file uses. -/
private lemma frontier_inter_sphere_subset (U : Set ℂ) (ζ : ℂ) (ρ : ℝ) :
    frontier (U ∩ sphere ζ ρ) ⊆ U ∩ sphere ζ ρ ∪ frontier U ∩ sphere ζ ρ := by
  refine (frontier_inter_subset U (sphere ζ ρ)).trans ?_
  rw [isClosed_sphere.closure_eq, frontier_sphere' ζ ρ, closure_eq_self_union_frontier,
    union_inter_distrib_right]
  exact union_subset subset_union_right subset_rfl

/-- *The closure of the image of {lean}`U ∩ sphere ζ ρ` is that image together with the cluster sets
of {lean}`f` at the points of {lean}`frontier U` on the circle.* The set {lean}`U ∩ sphere ζ ρ` has
empty interior in the plane, so its frontier is its whole closure, and closing it adds only points
of {lean}`frontier U` lying on the circle; a continuous {lean}`f` contributes nothing new over
{lean}`U ∩ sphere ζ ρ` itself, so all of {lean}`closure (f '' (U ∩ sphere ζ ρ))` beyond
{lean}`f '' (U ∩ sphere ζ ρ)` is cluster values there. The cluster-set content is
{name}`TauCeti.closure_image_eq_image_union_biUnion_clusterSetOn`, applied to
{lean}`U ∩ sphere ζ ρ`, whose closure is compact because the circle is.

Only continuity of {lean}`f` on {lean}`U ∩ sphere ζ ρ` is used; {lean}`f` need be neither
holomorphic nor injective, {lean}`U` need not be open, the image need not be bounded, and the radius
is unrestricted. Points of the index set not adherent to {lean}`U ∩ sphere ζ ρ` contribute an empty
cluster set, so nothing is claimed about how many of them are met. -/
theorem closure_image_inter_sphere_eq_union_biUnion_clusterSetOn
    (hfc : ContinuousOn f (U ∩ sphere ζ ρ)) :
    closure (f '' (U ∩ sphere ζ ρ)) =
      f '' (U ∩ sphere ζ ρ) ∪
        ⋃ e ∈ frontier U ∩ sphere ζ ρ, clusterSetOn f (U ∩ sphere ζ ρ) e := by
  have hcomp : IsCompact (closure (U ∩ sphere ζ ρ)) :=
    (isCompact_sphere ζ ρ).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_sphere)
  refine subset_antisymm ?_
    (union_subset subset_closure
      (iUnion₂_subset fun _ _ => clusterSetOn_subset_closure_image))
  rw [closure_image_eq_image_union_biUnion_clusterSetOn hcomp hfc]
  refine union_subset subset_union_left (iUnion₂_subset fun w hw => ?_)
  rcases frontier_inter_sphere_subset U ζ ρ hw with hwcut | hwend
  · rw [clusterSetOn_eq_singleton_of_continuousWithinAt hwcut (hfc w hwcut)]
    exact singleton_subset_iff.mpr (subset_union_left (mem_image_of_mem f hwcut))
  · exact subset_union_right.trans' (subset_biUnion_of_mem hwend)

/-- *A cluster set along {lean}`U ∩ sphere ζ ρ` lies in the middle piece.* For {lean}`f` holomorphic
and injective on an open {lean}`U` and a point {lean}`e` of {lean}`frontier U`, every value
{lean}`f` clusters at along {lean}`U ∩ sphere ζ ρ` as {lean}`e` is approached is a boundary value of
the image adherent to {lean}`f '' (U ∩ sphere ζ ρ)`.

Both halves are already available: the cluster set along {lean}`U ∩ sphere ζ ρ` is contained in the
cluster set along the whole domain, which {name}`TauCeti.clusterSetOn_subset_frontier_image` —
properness of a conformal map — puts on {lean}`frontier (f '' U)`; and cluster values are adherent
to the image of the approach set by {name}`TauCeti.clusterSetOn_subset_closure_image`. -/
theorem clusterSetOn_inter_sphere_subset_frontier_inter_closure_image (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (he : e ∈ frontier U) :
    clusterSetOn f (U ∩ sphere ζ ρ) e ⊆
      frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ)) :=
  subset_inter
    (fun _ hv => clusterSetOn_subset_frontier_image hUo hd hinj he
      (clusterSetOn_mono inter_subset_left hv))
    fun _ hv => clusterSetOn_subset_closure_image hv

/-- *Taking the closure of an image crosscut adds only boundary points of the image domain.* For
{lean}`f` holomorphic and injective on an open {lean}`U`, a point adherent to the image crosscut
{lean}`f '' (U ∩ sphere ζ ρ)` either lies on it or lies on {lean}`frontier (f '' U)`: the image
crosscut is relatively closed in the image domain.

The closure decomposition is
{name}`TauCeti.closure_image_inter_sphere_eq_union_biUnion_clusterSetOn`, and
{name}`TauCeti.clusterSetOn_inter_sphere_subset_frontier_inter_closure_image` puts every added
cluster value on {lean}`frontier (f '' U)`. -/
theorem closure_image_inter_sphere_subset_union_frontier_image (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) :
    closure (f '' (U ∩ sphere ζ ρ)) ⊆ f '' (U ∩ sphere ζ ρ) ∪ frontier (f '' U) := by
  rw [closure_image_inter_sphere_eq_union_biUnion_clusterSetOn
    (hd.continuousOn.mono inter_subset_left)]
  exact union_subset_union_right _ (iUnion₂_subset fun _ he =>
    (clusterSetOn_inter_sphere_subset_frontier_inter_closure_image hUo hd hinj he.1).trans
      inter_subset_left)

/-- *A subset of the domain missing the crosscut has image off the closed image crosscut and the
image boundary.* If $`V \subseteq U` is disjoint from {lean}`U ∩ sphere ζ ρ`, then $`f '' V` avoids
every {lean}`K` contained in the closed image crosscut and {lean}`frontier (f '' U)`. Injectivity
separates it from the crosscut, relative closedness handles the closure, and openness of $`f '' U`
handles the image boundary. -/
theorem disjoint_image_of_subset_closure_image_inter_sphere_union_frontier_image
    (hUo : IsOpen U) (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hVU : V ⊆ U)
    (hV : Disjoint V (U ∩ sphere ζ ρ))
    (hK : K ⊆ closure (f '' (U ∩ sphere ζ ρ)) ∪ frontier (f '' U)) : Disjoint (f '' V) K := by
  have hΩo : IsOpen (f '' U) := isOpen_image_of_differentiableOn_of_injOn hUo hd hinj
  have hfr : Disjoint (f '' V) (frontier (f '' U)) :=
    (disjoint_frontier_iff_isOpen.mpr hΩo).symm.mono_left (image_mono hVU)
  have hKsub : K ⊆ f '' (U ∩ sphere ζ ρ) ∪ frontier (f '' U) :=
    hK.trans (union_subset
      (closure_image_inter_sphere_subset_union_frontier_image hUo hd hinj) subset_union_right)
  exact ((hV.image hinj hVU inter_subset_left).union_right hfr).mono_right hKsub

/-- *Each end of an image crosscut of a disc is a continuum.* For {lean}`f` continuous along a
genuine circular crosscut of a disc and with bounded image _of the crosscut_, the cluster set at
either endpoint is nonempty and connected; it is compact by
{name}`TauCeti.isCompact_clusterSetOn_of_isBounded`. This is the Collingwood–Lohwater continuum
theorem {name}`TauCeti.isConnected_clusterSetOn`, whose local hypothesis — that arbitrarily small
neighbourhoods of the endpoint meet the crosscut in a preconnected set — is exactly
{name}`TauCeti.isPreconnected_ball_inter_sphere_inter_ball`, a crosscut spanning less than a half
turn and so meeting each ball centred on it in a subarc. That input is what keeps this statement
about a disc while its neighbours above are about an arbitrary domain: a general
$`U \cap \operatorname{sphere}(\zeta, \rho)` may meet a small ball in many pieces. -/
theorem isConnected_clusterSetOn_ball_inter_sphere
    (hfc : ContinuousOn f (ball c r ∩ sphere ζ ρ)) (hb : IsBounded (f '' (ball c r ∩ sphere ζ ρ)))
    (hζ : dist ζ c = r) (hρ : 0 < ρ) (hρr : ρ < 2 * r) (he : e ∈ sphere c r ∩ sphere ζ ρ) :
    IsConnected (clusterSetOn f (ball c r ∩ sphere ζ ρ) e) := by
  have hecl : e ∈ closedBall c r ∩ sphere ζ ρ := ⟨sphere_subset_closedBall he.1, he.2⟩
  exact isConnected_clusterSetOn_of_isBounded hfc hb
    (by rw [closure_ball_inter_sphere hζ hρ hρr]; exact hecl)
    (isPreconnectedApproachAt_of_isPreconnected_inter_ball hρ fun δ _ _ =>
      isPreconnected_ball_inter_sphere_inter_ball hζ hecl δ)

/-! ## The middle piece -/

/-- *The middle piece is exactly the cluster sets along {lean}`U ∩ sphere ζ ρ`.* For {lean}`f`
holomorphic and injective on an open {lean}`U`,

> {lean}`frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ))`
> = {lean}`⋃ e ∈ frontier U ∩ sphere ζ ρ, clusterSetOn f (U ∩ sphere ζ ρ) e`,

the index set being, for a crosscut of a disc, the two endpoints of the crosscut arc
({name}`TauCeti.sphere_inter_sphere_eq_pair_circleMap`). So the part of the image boundary that
{lean}`f '' (U ∩ sphere ζ ρ)` clings to is not merely small: it is the union of those cluster sets.
That image is not assumed bounded here, so the equality by itself leaves the cluster sets possibly
empty; add that boundedness and every point of the index set adherent to {lean}`U ∩ sphere ζ ρ`
carries one by {name}`TauCeti.clusterSetOn_nonempty`, which is what a small connected boundary set
enclosing the middle piece — {forward}`TauCeti.exists_isConnected_subset_frontier_image_of_diam_lt`
— has to _join_.

One inclusion is {name}`TauCeti.clusterSetOn_inter_sphere_subset_frontier_inter_closure_image`. For
the other, {name}`TauCeti.closure_image_inter_sphere_eq_union_biUnion_clusterSetOn` splits a point
of {lean}`closure (f '' (U ∩ sphere ζ ρ))` into a value taken on {lean}`U ∩ sphere ζ ρ` and a
cluster value, and a value taken there lies in the _open_ image $`f '' U`, which is disjoint from
its own frontier. -/
theorem frontier_inter_closure_image_inter_sphere_eq_biUnion_clusterSetOn (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ)) =
      ⋃ e ∈ frontier U ∩ sphere ζ ρ, clusterSetOn f (U ∩ sphere ζ ρ) e := by
  refine subset_antisymm ?_ (iUnion₂_subset fun e he =>
    clusterSetOn_inter_sphere_subset_frontier_inter_closure_image hUo hd hinj he.1)
  rintro v ⟨hvfr, hvcl⟩
  rw [closure_image_inter_sphere_eq_union_biUnion_clusterSetOn
    (hd.continuousOn.mono inter_subset_left)] at hvcl
  refine hvcl.resolve_left fun hv => ?_
  have hopen : IsOpen (f '' U) := isOpen_image_of_differentiableOn_of_injOn hUo hd hinj
  exact (hopen.frontier_eq ▸ hvfr).2 (image_mono inter_subset_left hv)

/-- *The middle piece is no wider than the image of {lean}`U ∩ sphere ζ ρ`.* It is contained in the
closure of that image, and closing a set does not change its diameter. Only that image is asked to
be bounded; the image of {lean}`U` itself need not be. -/
theorem diam_frontier_inter_closure_image_inter_sphere_le
    (hb : IsBounded (f '' (U ∩ sphere ζ ρ))) :
    diam (frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ)))
      ≤ diam (f '' (U ∩ sphere ζ ρ)) :=
  calc diam (frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ)))
      ≤ diam (closure (f '' (U ∩ sphere ζ ρ))) := diam_mono inter_subset_right hb.closure
    _ = diam (f '' (U ∩ sphere ζ ρ)) := diam_closure _

/-- *The middle piece is nonempty*: for {lean}`f` holomorphic and injective on an open {lean}`U`, a
bounded image of {lean}`U ∩ sphere ζ ρ` and a point {lean}`e` of {lean}`frontier U` adherent to
{lean}`U ∩ sphere ζ ρ`, the set {lean}`frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ))` has a
point. So the image of {lean}`U ∩ sphere ζ ρ` does cling to the boundary of the image, and — by
{name}`TauCeti.frontier_inter_closure_image_inter_sphere_eq_biUnion_clusterSetOn` — it does so at
each such {lean}`e`.

The cluster set of {lean}`f` along {lean}`U ∩ sphere ζ ρ` at {lean}`e` is nonempty and contained in
the middle piece. As for the diameter bound, only the image of {lean}`U ∩ sphere ζ ρ` is asked to be
bounded. -/
theorem nonempty_frontier_inter_closure_image_inter_sphere (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hb : IsBounded (f '' (U ∩ sphere ζ ρ)))
    (he : e ∈ frontier U ∩ closure (U ∩ sphere ζ ρ)) :
    (frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ))).Nonempty := by
  obtain ⟨v, hv⟩ := clusterSetOn_nonempty hb.isCompact_closure
    (fun _ hz => subset_closure (mem_image_of_mem f hz)) he.2
  exact ⟨v, clusterSetOn_inter_sphere_subset_frontier_inter_closure_image hUo hd hinj he.1 hv⟩

/-! ## The small connected set enclosing the middle piece -/

/-- *A uniformly locally connected image boundary encloses the middle piece of every small cut in a
small connected boundary set.* For {lean}`f` holomorphic and injective on an open {lean}`U` with
bounded image and {lean}`frontier (f '' U)` uniformly locally connected, every $`\varepsilon > 0`
admits a single $`\delta > 0` — independent of the centre $`\zeta` and the radius $`\rho` of the
cutting circle — such that whenever $`f '' (U \cap \operatorname{sphere}(\zeta, \rho))` has diameter
less than $`\delta`, the middle piece is contained in a bounded connected subset of
{lean}`frontier (f '' U)` of diameter at most {lean}`ε`. The cut is asked to reach
{lean}`frontier U`, which for a circular crosscut of a disc is
{name}`TauCeti.nonempty_frontier_ball_inter_closure_ball_inter_sphere`; a cut missing
{lean}`frontier U` altogether has an empty middle piece and nothing to enclose.

This is where the local connectedness of $`\partial\Omega` that
{name}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le` needs enters, the
other of its two geometric inputs being the length–area estimate
{name (scope := "TauCeti.Analysis.Complex.Conformal.ShortCrosscut")}`TauCeti.exists_diam_image_ball_inter_sphere_le`.
It does not by itself discharge that criterion, whose enclosing set has to contain the whole
boundary piece
$`\operatorname{frontier}(f '' U) \cap \operatorname{frontier}(f '' (U \cap \operatorname{ball}(\zeta, \rho)))`
and not only the middle piece.

Everything topological is in
{name}`TauCeti.IsUniformlyLocallyConnected.exists_isConnected_superset`, the statement that a
uniformly locally connected set encloses each of its small subsets in a small connected subset. What
remains is that the middle piece is a subset of {lean}`frontier (f '' U)` that is bounded, nonempty
by {name}`TauCeti.nonempty_frontier_inter_closure_image_inter_sphere`, and of diameter less than
$`\delta` by {name}`TauCeti.diam_frontier_inter_closure_image_inter_sphere_le`. -/
theorem exists_isConnected_subset_frontier_image_of_diam_lt (hUo : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hb : IsBounded (f '' U))
    (hulc : IsUniformlyLocallyConnected (frontier (f '' U))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ζ : ℂ, ∀ ρ : ℝ, (frontier U ∩ closure (U ∩ sphere ζ ρ)).Nonempty →
      diam (f '' (U ∩ sphere ζ ρ)) < δ →
        ∃ S ⊆ frontier (f '' U), IsConnected S ∧
          frontier (f '' U) ∩ closure (f '' (U ∩ sphere ζ ρ)) ⊆ S ∧ IsBounded S ∧ diam S ≤ ε := by
  obtain ⟨δ, hδ, hencl⟩ := hulc.exists_isConnected_superset hε
  refine ⟨δ, hδ, fun ζ ρ ⟨w, hw⟩ hdiam => ?_⟩
  have hcut : IsBounded (f '' (U ∩ sphere ζ ρ)) := hb.subset (image_mono inter_subset_left)
  exact hencl _ inter_subset_left (hcut.closure.subset inter_subset_right)
    (nonempty_frontier_inter_closure_image_inter_sphere hUo hd hinj hcut hw)
    (lt_of_le_of_lt (diam_frontier_inter_closure_image_inter_sphere_le hcut) hdiam)

end TauCeti
