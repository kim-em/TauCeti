/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import TauCeti.Topology.ClusterSet
public import TauCeti.Topology.JordanCurve.Subcontinuum
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Convex.ClusterSet
import TauCeti.Topology.Frontier
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary cluster set of a conformal map

The cluster set $`\operatorname{clusterSetOn}(f, U, w)` of a map $`f` on $`U` at a point $`w`, and
the criterion {name}`TauCeti.exists_continuousOn_closure_eqOn` turning subsingleton boundary cluster
sets into a continuous extension, use nothing about conformality and live in
{module}`TauCeti.Topology.ClusterSet`: the cluster set is defined over an arbitrary pair of
topological spaces, and the criterion is a compactness statement, holding for any map of a $`T_3`
codomain taking its values in a compact set — a bounded-image map into a proper metric space being
the special case {name}`TauCeti.exists_continuousOn_closure_eqOn_of_isBounded`. This file adds what
conformality contributes.

{module}`TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence` proves what a conformal map does
_given_ a continuous extension to the closure. This file supplies the missing half of that
interface: it removes the extension from the hypotheses.

* *Unconditionally, the boundary cluster set of a conformal map lies on the frontier of the image.*
  This is the extension-free form of {name}`TauCeti.notMem_image_of_mem_frontier`: no continuous
  extension is assumed, and the conclusion is about _every_ cluster value. The mechanism is the
  properness of a conformal map, exactly as there — a cluster value inside the open set $`f '' U`
  would be approached frequently inside a compact subset of $`f '' U` that properness says $`f`
  leaves eventually.
* *An extension injective on the frontier is injective on the closure.* This supplies the
  injectivity hypothesis of {name}`TauCeti.closureHomeomorph`, reducing it to a condition on the
  boundary alone, because the boundary values have just been shown to avoid the image.
* *Conversely, the boundary cluster sets exhaust the frontier of the image*, for a bounded
  domain: no boundary point of $`f '' U` is missed. This is the surjectivity of the boundary
  correspondence, and it is what makes the inclusion of the first item an equality.
* *Relatively: the boundary piece a subdomain clings to is the union of its own boundary cluster
  sets.* For any $`V \subseteq U` with compact closure,
  $`\operatorname{frontier}(f '' U) \cap \operatorname{frontier}(f '' V) = \bigcup_{e \in \operatorname{frontier}(U) \cap \operatorname{closure}(V)} \operatorname{clusterSetOn}(f, V, e)`,
  the cluster sets being taken _along $`V`_. The previous item is the case $`V = U`. The point of
  the relative form is that $`V` may be shrunk: taking $`V` to be the ball neighbourhood
  $`U \cap \operatorname{ball}(w, \rho)` of a boundary point identifies the boundary piece that
  neighbourhood clings to — the piece the circle $`\operatorname{sphere}(w, \rho)` cuts off, in the
  case where $`U \cap \operatorname{sphere}(w, \rho)` is a crosscut — and letting $`\rho` fall
  shrinks those pieces exactly to $`\operatorname{clusterSetOn}(f, U, w)`.

A third ingredient is again not about conformality and is proved upstream, in
{module}`TauCeti.Analysis.Convex.ClusterSet`: on a *convex* domain — the unit disc, in the
Riemann-mapping application — the cluster set of a continuous map with bounded image is a
_continuum_, by {name}`Convex.isConnected_clusterSetOn_of_isBounded`. Combining it with the
first item above, the boundary cluster set of a conformal map of the disc onto a bounded region is
a nonempty compact connected subset of the frontier of the image, and Carathéodory's theorem is
exactly the assertion that this continuum degenerates to a point.

Together with the extension criterion these are the two halves of the vocabulary that Carathéodory's
boundary correspondence is stated in. Carathéodory's theorem asserts that for a Riemann map of a
Jordan domain every boundary cluster set is a singleton; feeding that into
{name}`TauCeti.exists_continuousOn_closure_eqOn` gives a continuous extension to
$`\operatorname{closure}(U)`, and upgrading it to a homeomorphism of closures needs one further
input, namely injectivity of the extension on $`\operatorname{frontier}(U)`, which
{forward}`TauCeti.injOn_closure_of_injOn_frontier` then propagates to $`\operatorname{closure}(U)`
for {name}`TauCeti.closureHomeomorph`. Boundary injectivity is not proved here, and neither is the
singleton property — but the last section reduces it.

The relative form is what connects that vocabulary to the _geometric_ criterion of
{module -checked}`TauCeti.Analysis.Complex.Conformal.CutDiameter`. There,
{name (scope := "TauCeti.Analysis.Complex.Conformal.CutDiameter")}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le`
produces the continuous extension from a bound on the diameter of
$`f '' (U \cap \operatorname{sphere}(w, \rho))` together with a bounded set enclosing
$`\operatorname{frontier}(f '' U) \cap \operatorname{frontier}(f '' (U \cap \operatorname{ball}(w, \rho)))`.
The first of those two data is what the length–area method of
{module -checked}`TauCeti.Analysis.Complex.Conformal.LengthArea` supplies; what the relative form
does with the second is _name_ it — as a union of cluster sets over the boundary points of $`U`
inside the closed disc — and show that these sets are precisely what the cluster set at $`w` is the
limit of. No estimate on them is claimed here.

## The singleton property on a Jordan image boundary

For a *convex* domain the three facts above compose into a structural description of the boundary
cluster set. It is compact, it is a continuum, and it lies on $`\operatorname{frontier}(f '' U)`; so
if that frontier is a Jordan curve — the Carathéodory hypothesis — the cluster set is a *compact
connected subset of a Jordan curve*, and {module}`TauCeti.Topology.JordanCurve.Subcontinuum`
classifies those: each is a point, an arc, or the whole curve. That is
{forward}`TauCeti.subsingleton_or_exists_injective_path_clusterSetOn`.

The classification comes with a criterion excluding the two nondegenerate cases at once: a compact
connected subset of a Jordan curve that is _nowhere dense_ in it — every point of it adherent to the
rest of the curve — is a subsingleton, so a single point for a cluster set, which is nonempty.
Feeding that criterion to the extension theorem
{name}`TauCeti.exists_continuousOn_closure_eqOn_of_isBounded` gives
{forward}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_subset_closure_sdiff`: *a conformal map
of a convex domain onto a bounded region with Jordan boundary, none of whose boundary cluster sets
has interior in that boundary curve, extends continuously to the closure.* The hypothesis is not a
property of the curve on its own: $`\operatorname{clusterSetOn}(f, U, w)` depends on the map, the
domain and the boundary point, and what is asked of it is _relative nowhere density_ — each of those
cluster sets, one for every $`w \in \operatorname{frontier}(U)`, is to be nowhere dense in the
curve. What the criterion does is trade the analytic content of Carathéodory's theorem for that
purely topological condition on where the cluster sets sit; what it does not do is _verify_ the
condition for a Riemann map, which the crosscut and length–area files are aimed at. For Jordan
domains, {module -checked}`TauCeti.Analysis.Complex.Conformal.Jordan.Approach` reaches boundary
injectivity by a different route, through preconnected approach regions
({name (scope := "TauCeti.Analysis.Complex.Conformal.Jordan.Approach")}`TauCeti.IsJordanDomain.isPreconnectedApproachAt`)
and the inverse cluster set, without verifying this condition.

The results below are stated for maps of $`\mathbb{C}`, as in
{module}`TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence`.

## Main results

* {forward}`TauCeti.notMem_image_of_mem_clusterSetOn` and
  {forward}`TauCeti.clusterSetOn_subset_frontier_image` — a boundary cluster value of a conformal
  map lies on the frontier of the image.
* {forward}`TauCeti.injOn_closure_of_injOn_frontier` — an extension injective on the frontier is
  injective on the closure.
* {forward}`TauCeti.exists_mem_frontier_mem_clusterSetOn` and
  {forward}`TauCeti.biUnion_clusterSetOn_eq_frontier_image` — *the boundary correspondence is onto*:
  on a bounded domain the boundary cluster sets cover the frontier of the image, with no openness of
  $`U` needed, and when $`U` is open they exactly exhaust it. The case a Riemann map presents is the
  unit disc, where {name}`frontier_ball` rewrites $`\operatorname{frontier}(U)` to the unit circle.
* {forward}`TauCeti.frontier_inter_closure_image_eq_biUnion_clusterSetOn` and
  {forward}`TauCeti.frontier_inter_frontier_image_eq_biUnion_clusterSetOn` — *the relative form*:
  the boundary piece a subdomain $`V \subseteq U` clings to is the union of the cluster sets along
  $`V` over the boundary points of $`U` adherent to $`V`, whether that piece is read off
  $`\operatorname{closure}(f '' V)` or off $`\operatorname{frontier}(f '' V)`.
* {forward}`TauCeti.frontier_inter_frontier_image_inter_ball_eq_biUnion_clusterSetOn` and
  {forward}`TauCeti.iInter_frontier_inter_frontier_image_inter_ball_eq_clusterSetOn` — *the boundary
  piece at a point*: its identification for the ball neighbourhood
  $`U \cap \operatorname{ball}(w, \rho)`, and the fact that these pieces shrink, as $`\rho` falls,
  exactly to $`\operatorname{clusterSetOn}(f, U, w)`.
* {forward}`TauCeti.subsingleton_or_exists_injective_path_clusterSetOn` — on a convex domain whose
  image has Jordan frontier, a boundary cluster set other than the whole frontier is a point or an
  arc.
* {forward}`TauCeti.subsingleton_clusterSetOn_of_subset_closure_sdiff` — such a cluster set that is
  nowhere dense in the frontier is a point or empty; it is a single point for
  $`w \in \operatorname{frontier}(U)`.
* {forward}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_subset_closure_sdiff` — *a
  nowhere-density criterion for the Carathéodory extension*: if no boundary cluster set has interior
  in the Jordan frontier of the image, the map extends continuously to $`\operatorname{closure}(U)`.

## References

* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
* E. F. Collingwood and A. J. Lohwater, _The Theory of Cluster Sets_, Ch. 1.
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, Ch. 2.
-/

public section

namespace TauCeti

open Filter Metric Set Topology

variable {U : Set ℂ} {f F : ℂ → ℂ} {v w : ℂ}

/-- *A boundary cluster value of a conformal map is not attained.* If {lean}`f` is holomorphic and
injective on an open {lean}`U` and {lean}`w` is a boundary point of {lean}`U`, then no value
approached by {lean}`f` near {lean}`w` lies in $`f '' U`.

This is {name}`TauCeti.notMem_image_of_mem_frontier` with the continuous extension removed from the
hypotheses: there, the boundary value is $`F(w)` for a given extension $`F`; here it is an arbitrary
cluster value, and the same properness argument applies. A cluster value inside the _open_ set
$`f '' U` would be approached frequently inside a compact ball contained in $`f '' U`, which
properness says {lean}`f` leaves eventually along $`\mathcal{N}[U] w`. -/
theorem notMem_image_of_mem_clusterSetOn (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hw : w ∈ frontier U) (hv : v ∈ clusterSetOn f U w) : v ∉ f '' U := by
  intro hmem
  have hVo : IsOpen (f '' U) := isOpen_image_of_differentiableOn_of_injOn hUo hfd hfi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo _ hmem
  have hwU : w ∉ U := (hUo.frontier_eq.subset hw).2
  have hlim : Tendsto (fun z : ℂ => z) (𝓝[U] w) (𝓝 w) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hesc : ∀ᶠ z in 𝓝[U] w, f z ∉ closedBall v (δ / 2) :=
    eventually_notMem_of_tendsto_of_notMem hUo hfd hfi self_mem_nhdsWithin hlim hwU
      (isCompact_closedBall _ _) ((closedBall_subset_ball (by linarith)).trans hball)
  have hfreq : ∃ᶠ z in 𝓝[U] w, f z ∈ closedBall v (δ / 2) :=
    mem_clusterSetOn_iff_frequently.mp hv _ (closedBall_mem_nhds v (by linarith))
  obtain ⟨z, hz1, hz2⟩ := (hfreq.and_eventually hesc).exists
  exact hz2 hz1

/-- *The boundary cluster set of a conformal map lies on the frontier of the image.* Combining
{name}`TauCeti.clusterSetOn_subset_closure_image` with
{name}`TauCeti.notMem_image_of_mem_clusterSetOn`: cluster values are limits of image points, and the
image is open, so its frontier is {lean}`closure (f '' U) \ f '' U`. -/
theorem clusterSetOn_subset_frontier_image (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hw : w ∈ frontier U) :
    clusterSetOn f U w ⊆ frontier (f '' U) := by
  intro v hv
  rw [(isOpen_image_of_differentiableOn_of_injOn hUo hfd hfi).frontier_eq]
  exact ⟨clusterSetOn_subset_closure_image hv, notMem_image_of_mem_clusterSetOn hUo hfd hfi hw hv⟩

/-- *An extension injective on the frontier is injective on the closure.* For a conformal {lean}`f`
on an open {lean}`U`, a continuous extension {lean}`F` to {lean}`closure U` that is injective on
{lean}`frontier U` is injective on all of {lean}`closure U`.

The two halves of {lean}`closure U = U ∪ frontier U` cannot interfere: on {lean}`U` the map is the
injective {lean}`f`, on {lean}`frontier U` it is injective by hypothesis, and a boundary value lies
outside $`f '' U` by {name}`TauCeti.notMem_image_of_mem_frontier`. This supplies the injectivity
hypothesis of {name}`TauCeti.closureHomeomorph`, reducing it to a condition on the boundary alone.
-/
theorem injOn_closure_of_injOn_frontier (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U)
    (hFfr : InjOn F (frontier U)) : InjOn F (closure U) := by
  have hsplit : ∀ z ∈ closure U, z ∈ U ∨ z ∈ frontier U := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · exact Or.inr (by rw [hUo.frontier_eq]; exact ⟨hz, hzU⟩)
  have hout : ∀ z ∈ frontier U, F z ∉ f '' U := fun z hz =>
    notMem_image_of_mem_frontier hUo hfd hfi hFc hFf hz
  intro a ha b hb hab
  rcases hsplit a ha with haU | haF <;> rcases hsplit b hb with hbU | hbF
  · refine hfi haU hbU ?_
    rw [← hFf haU, ← hFf hbU]
    exact hab
  · refine absurd ?_ (hout b hbF)
    rw [← hab, hFf haU]
    exact ⟨a, haU, rfl⟩
  · refine absurd ?_ (hout a haF)
    rw [hab, hFf hbU]
    exact ⟨b, hbU, rfl⟩
  · exact hFfr haF hbF hab

/-! ## The boundary correspondence is onto -/

/-- *Every boundary point of the image is a boundary cluster value.* If {lean}`f` is holomorphic and
injective on a bounded {lean}`U`, then each point of {lean}`frontier (f '' U)` is approached by
{lean}`f` at some point of {lean}`frontier U`.

All the work is done by the general covering theorem
{name}`TauCeti.exists_mem_frontier_mem_clusterSetOn_of_notMem_image`, which needs only that
{lean}`closure U` be compact — here, boundedness of {lean}`U` — and that {lean}`f` be continuous on
{lean}`U`. What conformality contributes is that {lean}`f '' interior U` is _open_, so that a
boundary value {lean}`v` of the image is not attained on {lean}`interior U`: either it is not
attained at all, and the covering theorem applies, or it is attained on {lean}`frontier U`, where it
is the value of {lean}`f` there.

This is the converse of {name}`TauCeti.clusterSetOn_subset_frontier_image`, which needs {lean}`U`
open. If {lean}`U` is also open, the two together say that the boundary correspondence
{lean}`fun w ↦ clusterSetOn f U w` is onto {lean}`frontier (f '' U)`: the union of the boundary
cluster sets is exactly that frontier. Without openness of {lean}`U` only the covering statement
below holds, since a boundary cluster set can then contain values in the interior of the image.
Carathéodory's theorem refines this for a Riemann map of a Jordan domain by showing each of these
cluster sets to be a singleton, which turns the correspondence into a continuous _map_ of
{lean}`frontier U` onto {lean}`frontier (f '' U)`; that this map is moreover _injective_ is a
further assertion of Carathéodory's theorem, and does not follow from the singleton property. The
surjectivity below holds with no hypothesis on {lean}`frontier U` whatever. -/
theorem exists_mem_frontier_mem_clusterSetOn (hUb : Bornology.IsBounded U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hv : v ∈ frontier (f '' U)) :
    ∃ w ∈ frontier U, v ∈ clusterSetOn f U w := by
  by_cases hvn : v ∈ f '' U
  · -- an attained boundary value is attained on `frontier U`, as the image of `interior U` is open
    obtain ⟨u, hu, rfl⟩ := hvn
    have hui : u ∉ interior U := fun hui => hv.2 <| interior_maximal (image_mono interior_subset)
      (isOpen_image_of_differentiableOn_of_injOn isOpen_interior (hfd.mono interior_subset)
        (hfi.mono interior_subset)) (mem_image_of_mem f hui)
    refine ⟨u, ⟨subset_closure hu, hui⟩, ?_⟩
    rw [clusterSetOn_eq_singleton_of_continuousWithinAt hu (hfd.continuousOn u hu)]
    exact mem_singleton _
  · exact exists_mem_frontier_mem_clusterSetOn_of_notMem_image hUb.isCompact_closure
      hfd.continuousOn (frontier_subset_closure hv) hvn

/-- *The boundary piece a subdomain clings to is the union of its own boundary cluster sets.* For
{lean}`f` holomorphic and injective on an open {lean}`U` and any $`V \subseteq U` with compact
closure,

> {lean}`frontier (f '' U) ∩ closure (f '' V) = ⋃ e ∈ frontier U ∩ closure V, clusterSetOn f V e`.

So the part of the image boundary that the image of {lean}`V` reaches is not merely covered by
cluster sets: it _is_ the union of the cluster sets of {lean}`f` *along {lean}`V`* at the boundary
points of {lean}`U` adherent to {lean}`V`. Taking $`V = U` recovers
{forward}`TauCeti.biUnion_clusterSetOn_eq_frontier_image`; the content of the relative form is that
shrinking {lean}`V` shrinks both sides in step, which is what makes the boundary piece an object one
can estimate.

Both inclusions come from the same source. Closing $`f '' V` adds exactly the cluster values along
{lean}`V` over {lean}`frontier V`
({name}`TauCeti.closure_image_eq_image_union_biUnion_clusterSetOn`, which is why {lean}`closure V`
is asked to be compact); a value _taken_ on {lean}`V` lies in the open set $`f '' U`, which is
disjoint from its own frontier, so only cluster values survive on the left; and a cluster value at a
point $`e` of {lean}`frontier V` lying in {lean}`U` would be $`f(e)` by continuity, which is again a
taken value, so the surviving $`e` are exactly those outside {lean}`U`, that is on
{lean}`frontier U`. Conversely a cluster set along {lean}`V` at a point of {lean}`frontier U` sits
inside $`\operatorname{clusterSetOn}(f, U, e)`, hence on {lean}`frontier (f '' U)` by
{name}`TauCeti.clusterSetOn_subset_frontier_image`, and inside {lean}`closure (f '' V)` by
construction.

Neither {lean}`V` nor {lean}`U` is asked to be connected, and {lean}`V` need not be open. What the
Carathéodory boundary correspondence consumes are the two sides a circle cuts {lean}`U` into:
$`V = U \cap \operatorname{ball}(\zeta, \rho)`, whose closure is compact for every {lean}`U`, lying
as it does in $`\operatorname{closedBall}(\zeta, \rho)`, and
$`V = U \setminus \operatorname{closedBall}(\zeta, \rho)`, for which the compactness hypothesis is a
real restriction — it holds when {lean}`U` is bounded, but for unbounded {lean}`U` that side has
unbounded closure. -/
theorem frontier_inter_closure_image_eq_biUnion_clusterSetOn (hUo : IsOpen U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) {V : Set ℂ} (hVU : V ⊆ U)
    (hVc : IsCompact (closure V)) :
    frontier (f '' U) ∩ closure (f '' V) = ⋃ e ∈ frontier U ∩ closure V, clusterSetOn f V e := by
  have hopen : IsOpen (f '' U) := isOpen_image_of_differentiableOn_of_injOn hUo hfd hfi
  refine subset_antisymm ?_ (iUnion₂_subset fun e he => subset_inter
    (fun _ hv => clusterSetOn_subset_frontier_image hUo hfd hfi he.1 (clusterSetOn_mono hVU hv))
    fun _ hv => clusterSetOn_subset_closure_image hv)
  rintro u ⟨hufr, hucl⟩
  have hunot : u ∉ f '' U := fun h =>
    eq_empty_iff_forall_notMem.mp hopen.inter_frontier_eq u ⟨h, hufr⟩
  rw [closure_image_eq_image_union_biUnion_clusterSetOn hVc (hfd.continuousOn.mono hVU)] at hucl
  rcases hucl with hu | hu
  · exact absurd (image_mono hVU hu) hunot
  obtain ⟨e, he, hue⟩ := mem_iUnion₂.mp hu
  have hecl : e ∈ closure V := frontier_subset_closure he
  refine mem_iUnion₂.mpr ⟨e, ⟨?_, hecl⟩, hue⟩
  rw [hUo.frontier_eq]
  refine ⟨closure_mono hVU hecl, fun heU => ?_⟩
  rw [clusterSetOn_eq_singleton_of_tendsto hecl
    ((hfd.differentiableAt (hUo.mem_nhds heU)).continuousAt.continuousWithinAt),
    mem_singleton_iff] at hue
  exact hunot ⟨e, heU, hue.symm⟩

/-- *The boundary piece a subdomain clings to, read on the frontier of its image.* The form of
{name}`TauCeti.frontier_inter_closure_image_eq_biUnion_clusterSetOn` that a domain-splitting
estimate consumes:

> {lean}`frontier (f '' U) ∩ frontier (f '' V) = ⋃ e ∈ frontier U ∩ closure V, clusterSetOn f V e`.

The left-hand sides of the two statements agree because $`f '' V` lies in the open set $`f '' U`, so
the boundary of $`f '' U` reaches {lean}`closure (f '' V)` only through {lean}`frontier (f '' V)` —
that is {name}`TauCeti.frontier_inter_closure_eq_frontier_inter_frontier`, a fact of pure topology.

The distinction matters because the two descriptions arise on opposite sides of the argument. The
cluster-set description is produced by a _limit_ argument, which naturally speaks of closures;
{name (scope := "TauCeti.Analysis.Complex.Conformal.CutDiameter")}`TauCeti.diam_image_inter_ball_le`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.CutDiameter` — which bounds the width of one
side of a crosscut by the width of the crosscut together with the boundary piece it cuts off — asks
for the _frontier_ form, this being the shape in which the splitting lemma
{name}`TauCeti.frontier_image_subset_image_union_frontier_image` delivers it. -/
theorem frontier_inter_frontier_image_eq_biUnion_clusterSetOn (hUo : IsOpen U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) {V : Set ℂ} (hVU : V ⊆ U)
    (hVc : IsCompact (closure V)) :
    frontier (f '' U) ∩ frontier (f '' V) = ⋃ e ∈ frontier U ∩ closure V, clusterSetOn f V e := by
  rw [← frontier_inter_closure_eq_frontier_inter_frontier (image_mono hVU),
    frontier_inter_closure_image_eq_biUnion_clusterSetOn hUo hfd hfi hVU hVc]

/-- *The boundary cluster sets exhaust the frontier of the image.* For a conformal map of a bounded
open set, the union of the cluster sets over {lean}`frontier U` is exactly
{lean}`frontier (f '' U)`.

This is the case $`V = U` of {name}`TauCeti.frontier_inter_closure_image_eq_biUnion_clusterSetOn`,
where both intersections collapse: $`\operatorname{frontier}(s) \subseteq \operatorname{closure}(s)`
on each side. Neither connectedness nor simple connectedness of {lean}`U` is used, and nothing is
assumed about {lean}`frontier U`. -/
theorem biUnion_clusterSetOn_eq_frontier_image (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) :
    ⋃ w ∈ frontier U, clusterSetOn f U w = frontier (f '' U) := by
  have h := frontier_inter_closure_image_eq_biUnion_clusterSetOn hUo hfd hfi (subset_refl U)
    hUb.isCompact_closure
  rwa [inter_eq_self_of_subset_left (frontier_subset_closure (s := f '' U)),
    inter_eq_self_of_subset_left (frontier_subset_closure (s := U)), eq_comm] at h

/-! ## The boundary piece at a point -/

/-- *The boundary piece the ball neighbourhood of a point clings to.* The instance of
{name}`TauCeti.frontier_inter_frontier_image_eq_biUnion_clusterSetOn` at
$`V = U \cap \operatorname{ball}(w, \rho)`, whose closure is compact because it lies in
{lean}`closedBall w ρ`:

> {lean}`frontier (f '' U) ∩ frontier (f '' (U ∩ ball w ρ))`
> = {lean}`⋃ e ∈ frontier U ∩ closure (U ∩ ball w ρ), clusterSetOn f (U ∩ ball w ρ) e`.

The left-hand side is exactly the set that
{name (scope := "TauCeti.Analysis.Complex.Conformal.CutDiameter")}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists_diam_union_le`
of {module -checked}`TauCeti.Analysis.Complex.Conformal.CutDiameter` asks to be enclosed in a small
bounded set: what that criterion needs made small at each boundary point of {lean}`U`, alongside the
image of the circle {lean}`sphere w ρ`. So this identifies its second geometric input — the first
being the length–area estimate, which makes the image of that circle short — as a union of cluster
sets _along the ball neighbourhood_, indexed by the boundary points of {lean}`U` that the
neighbourhood reaches. Nothing here asks {lean}`U ∩ sphere w ρ` to be a crosscut; when it is one,
{lean}`U ∩ ball w ρ` is the side of that crosscut towards {lean}`w` and the set below is the
boundary piece it cuts off.

It is not the middle piece {lean}`frontier (f '' U) ∩ closure (f '' (U ∩ sphere w ρ))` of
{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Image`, which is indexed by the
boundary points _on the circle_ and is small as soon as the image of that circle is. The piece here
is indexed by the boundary points _inside_ the closed disc, and making it small is a separate step,
not taken here. -/
theorem frontier_inter_frontier_image_inter_ball_eq_biUnion_clusterSetOn (hUo : IsOpen U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (w : ℂ) (ρ : ℝ) :
    frontier (f '' U) ∩ frontier (f '' (U ∩ ball w ρ)) =
      ⋃ e ∈ frontier U ∩ closure (U ∩ ball w ρ), clusterSetOn f (U ∩ ball w ρ) e :=
  frontier_inter_frontier_image_eq_biUnion_clusterSetOn hUo hfd hfi inter_subset_left
    ((isCompact_closedBall w ρ).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall))

/-- *The boundary pieces at a point shrink exactly to its cluster set.* At a boundary
point {lean}`w` of {lean}`U`,

> {lean}`⋂ ρ > 0, frontier (f '' U) ∩ frontier (f '' (U ∩ ball w ρ)) = clusterSetOn f U w`.

The pieces decrease as $`\rho` does — the ball neighbourhoods are nested, so by
{name}`TauCeti.frontier_inter_closure_eq_frontier_inter_frontier` and monotonicity of
{name}`closure` so are the pieces — and what they decrease to is precisely the set of values
{lean}`f` approaches at {lean}`w`. So Carathéodory's assertion that a boundary cluster set is a
singleton is equivalent to the boundary pieces at {lean}`w` shrinking to a point, which is the form
the crosscut estimates of the Carathéodory boundary correspondence aim at: they bound the _diameter_
of a piece at a well-chosen radius rather than describe the pieces individually.

The inclusion $`\supseteq` is {name}`TauCeti.clusterSetOn_subset_frontier_image` together with
{name}`TauCeti.clusterSetOn_inter_of_mem_nhds`, which says a cluster set may be computed inside any
ball about the point, so the cluster set is adherent to the image of every ball neighbourhood. The
inclusion $`\subseteq` is {name}`TauCeti.clusterSetOn_eq_iInter`: every approach region in
$`\mathcal{N}[U] w` contains some $`U \cap \operatorname{ball}(w, \rho)`, so a point adherent to the
image of each of those is adherent to the image of each approach region. -/
theorem iInter_frontier_inter_frontier_image_inter_ball_eq_clusterSetOn (hUo : IsOpen U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hw : w ∈ frontier U) :
    ⋂ ρ > (0 : ℝ), frontier (f '' U) ∩ frontier (f '' (U ∩ ball w ρ)) = clusterSetOn f U w := by
  refine subset_antisymm (fun u hu => ?_) (subset_iInter₂ fun ρ hρ => ?_)
  · rw [clusterSetOn_eq_iInter]
    refine mem_iInter₂.mpr fun s hs => ?_
    obtain ⟨t, hto, hwt, hts⟩ := mem_nhdsWithin.mp hs
    obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.mp hto w hwt
    refine closure_mono (image_mono ?_) (frontier_subset_closure (mem_iInter₂.mp hu ρ hρ).2)
    exact fun z hz => hts ⟨hρt hz.2, hz.1⟩
  · have hwcl : w ∈ closure (U ∩ ball w ρ) := by
      rw [mem_closure_iff_nhdsWithin_neBot,
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (ball_mem_nhds w hρ))]
      exact mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hw)
    rw [frontier_inter_frontier_image_inter_ball_eq_biUnion_clusterSetOn hUo hfd hfi w ρ,
      ← clusterSetOn_inter_of_mem_nhds (f := f) (U := U) (ball_mem_nhds w hρ)]
    exact subset_biUnion_of_mem ⟨hw, hwcl⟩

/-! ## The singleton property on a Jordan image boundary

The hypotheses of this section are those of Carathéodory's theorem apart from simple connectivity,
which plays no role once the map is given: $`U` is open and convex — the disc of a Riemann map is
the case of interest, and convexity is what makes the cluster sets connected — the image is bounded,
and its frontier is a Jordan curve. -/

/-- *A boundary cluster set on a Jordan image boundary is a point, an arc, or the whole curve.*
For a conformal map of a convex domain whose image has Jordan frontier, a boundary cluster set other
than that whole frontier is either a subsingleton or the range of an injective path.

This is {name}`TauCeti.IsJordanCurve.subsingleton_or_exists_injective_path` applied to the cluster
set, which {name}`TauCeti.isCompact_clusterSetOn_of_isBounded`,
{name}`Convex.isConnected_clusterSetOn_of_isBounded` and
{name}`TauCeti.clusterSetOn_subset_frontier_image` together exhibit as a compact connected subset of
the curve. Carathéodory's theorem is the assertion that for a Riemann map of a Jordan domain the
first case always holds. Off {lean}`frontier U` the cluster set is a point or empty
({name}`ContinuousOn.subsingleton_clusterSetOn_of_notMem_frontier`), so no hypothesis
{lean}`w ∈ frontier U` is needed. -/
theorem subsingleton_or_exists_injective_path_clusterSetOn (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hfb : Bornology.IsBounded (f '' U))
    (hJ : IsJordanCurve (frontier (f '' U)))
    (hne : clusterSetOn f U w ≠ frontier (f '' U)) :
    (clusterSetOn f U w).Subsingleton ∨
      ∃ (p q : ℂ) (γ : Path p q), Function.Injective γ ∧ range γ = clusterSetOn f U w := by
  by_cases hw : w ∈ frontier U
  swap
  · exact Or.inl (hfd.continuousOn.subsingleton_clusterSetOn_of_notMem_frontier hw)
  exact hJ.subsingleton_or_exists_injective_path (clusterSetOn_subset_frontier_image hUo hfd hfi hw)
    (isCompact_clusterSetOn_of_isBounded hfb)
    (hUc.isConnected_clusterSetOn_of_isBounded hfd.continuousOn hfb
      (frontier_subset_closure hw)).isPreconnected hne

/-- *A boundary cluster set that is nowhere dense in a Jordan image boundary is a point or empty.*
If every value the conformal map clusters at over the boundary point {lean}`w` is adherent to the
rest of {lean}`frontier (f '' U)`, then there is at most one such value: the conclusion is that the
cluster set is a subsingleton, possibly empty (off {lean}`frontier U` the cluster set may be empty).
For {lean}`w ∈ frontier U` it is a single point, being a nonempty continuum by
{name}`Convex.isConnected_clusterSetOn_of_isBounded`.

This is the nondegeneracy criterion
{name}`TauCeti.IsJordanCurve.subsingleton_of_subset_closure_sdiff` for subcontinua of a Jordan
curve, and it is the whole content of the reduction: the cluster set is a continuum on the curve,
and a continuum on a Jordan curve that occupies no relatively open piece of it can only be a point.
-/
theorem subsingleton_clusterSetOn_of_subset_closure_sdiff (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hfb : Bornology.IsBounded (f '' U))
    (hJ : IsJordanCurve (frontier (f '' U)))
    (hnwd : clusterSetOn f U w ⊆ closure (frontier (f '' U) \ clusterSetOn f U w)) :
    (clusterSetOn f U w).Subsingleton := by
  by_cases hw : w ∈ frontier U
  swap
  · exact hfd.continuousOn.subsingleton_clusterSetOn_of_notMem_frontier hw
  exact hJ.subsingleton_of_subset_closure_sdiff (clusterSetOn_subset_frontier_image hUo hfd hfi hw)
    (isCompact_clusterSetOn_of_isBounded hfb)
    (hUc.isConnected_clusterSetOn_of_isBounded hfd.continuousOn hfb
      (frontier_subset_closure hw)).isPreconnected hnwd

/-- *A nowhere-density criterion for the Carathéodory extension.* A holomorphic injection of a
convex open set onto a bounded region whose frontier is a Jordan curve extends continuously to the
closure of the domain, provided no boundary cluster set occupies a relatively open piece of that
frontier. Boundedness is asked of the image $`f '' U`, not of the domain.

This is the sufficient condition for Carathéodory's continuous extension that the classification of
subcontinua supplies: the extension criterion
{name}`TauCeti.exists_continuousOn_closure_eqOn_of_isBounded` asks exactly that every boundary
cluster set be a subsingleton, and {name}`TauCeti.subsingleton_clusterSetOn_of_subset_closure_sdiff`
weakens that to relative nowhere density of each of those sets in the curve. The hypothesis
{lean}`hnwd` remains a condition on the cluster sets, which depend on {lean}`f`, {lean}`U` and the
boundary point, and not one on {lean}`frontier (f '' U)` by itself; what has gone is the analytic
content, not the map. Verifying the hypothesis for a Riemann map is what the crosscut and
length–area material is aimed at, and is not done here; nor is injectivity of the extension on
{lean}`frontier U`, which {name}`TauCeti.injOn_closure_of_injOn_frontier` still asks for separately.
-/
theorem exists_continuousOn_closure_eqOn_of_forall_subset_closure_sdiff (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hfb : Bornology.IsBounded (f '' U)) (hJ : IsJordanCurve (frontier (f '' U)))
    (hnwd : ∀ w ∈ frontier U,
      clusterSetOn f U w ⊆ closure (frontier (f '' U) \ clusterSetOn f U w)) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closure U) ∧ EqOn F f U :=
  exists_continuousOn_closure_eqOn_of_isBounded hfd.continuousOn hfb fun w hw =>
    subsingleton_clusterSetOn_of_subset_closure_sdiff hUo hUc hfd hfi hfb hJ (hnwd w hw)

end TauCeti
