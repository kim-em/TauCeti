/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Topology.MapClusterPt
import scripts.DocRoles

set_option doc.verso true

/-!
# Cluster sets and the continuous extension they produce

The *cluster set* of a map $`f` on $`U` at a point $`w` is the set of values approached by $`f(z)`
as $`z \to w` inside $`U`. It is the standard tool for reading off boundary behaviour: $`f` extends
continuously across $`w` exactly when it has a limit along $`\mathcal{N}[U] w`, and — *once the
values of $`f` are confined to a compact set* — that happens as soon as the cluster set at $`w` has
at most one element. The compactness is not decoration: the cluster set of $`z \mapsto 1 / z` on
$`\operatorname{ball}(0, 1) \setminus \{0\}` at $`0` is empty, so it is a subsingleton while the map
has no limit.

The second classical property of a cluster set, in the same spirit, is that it is a *continuum*:
when the approach regions $`U \cap t` are connected along a neighbourhood basis of $`w` — as they
are at every boundary point of a convex domain — a cluster set with compact ambient values is
nonempty, compact and connected. So a boundary cluster set is either a single point or a
nondegenerate connected set; it is never a scattered pair of values, and a boundary correspondence
theorem has only to rule out the nondegenerate case.

Nothing in this file is specific to one geometry. The definition and its basic API live over an
arbitrary pair of topological spaces, the $`\varepsilon`-$`\delta` characterization over metric
spaces, and the extension theorem over an arbitrary $`T_3` codomain, into a compact subset of which
the map is assumed to take its values; a proper metric codomain with a bounded image is the special
case in which that compact set is supplied by the boundedness. The complex-analytic consequences —
that the boundary cluster set of a conformal map lies on the frontier of the image — are in
{module -checked}`TauCeti.Analysis.Complex.Conformal.ClusterSet`, the consumer this file was written
for. Carathéodory's continuity theorem, in
{module -checked}`TauCeti.Analysis.Complex.Conformal.Caratheodory`, is proved by checking that the
boundary cluster sets of a conformal map of a disc are singletons and feeding that into the bounded
form {forward}`TauCeti.exists_continuousOn_closure_eqOn_of_isBounded` of the extension theorem
{forward}`TauCeti.exists_continuousOn_closure_eqOn`.

The cluster set is $`\{v \mid \operatorname{MapClusterPt}(v, \mathcal{N}[U] w, f)\}`; Mathlib has
the {name}`ClusterPt`/{name}`MapClusterPt` API, on which everything below is built, but no name for
this set. The extension itself is Mathlib's $`\operatorname{extendFrom}(U, f)`, whose continuity
comes from {name}`continuousOn_extendFrom`: all the criterion adds is the production of the
pointwise limits that theorem asks for.

## Main definitions

* {forward}`TauCeti.clusterSetOn` — the cluster set of $`f` on $`U` at $`w`.
* {forward}`TauCeti.IsPreconnectedApproachAt` — a set has preconnected approach regions at a point.

## Main results

* {forward}`TauCeti.clusterSetOn_eq_iInter` and
  {forward}`TauCeti.mem_clusterSetOn_iff_forall_exists` — the two textbook characterizations, as a
  nested intersection and in $`\varepsilon`-$`\delta` form.
* {forward}`TauCeti.isClosed_clusterSetOn`, {forward}`TauCeti.clusterSetOn_subset_closure_image`,
  {forward}`TauCeti.isCompact_clusterSetOn` and {forward}`TauCeti.clusterSetOn_nonempty` — the
  cluster set is a closed subset of $`\operatorname{closure}(f '' U)`, and is compact and nonempty
  at every point of $`\operatorname{closure}(U)` once $`f` maps $`U` into a compact set.
* {forward}`TauCeti.clusterSetOn_eq_singleton_of_tendsto`,
  {forward}`TauCeti.clusterSetOn_eq_singleton_of_continuousWithinAt` and
  {forward}`TauCeti.exists_tendsto_of_clusterSetOn_subsingleton` — a limit along $`\mathcal{N}[U] w`
  makes the cluster set a singleton, in particular at a point of $`U` where $`f` is continuous;
  conversely a subsingleton cluster set at a point of $`\operatorname{closure}(U)` produces a limit,
  provided $`f` maps $`U` into a compact set.
* {forward}`ContinuousOn.subsingleton_clusterSetOn_of_notMem_frontier` — off the frontier of $`U` a
  cluster set of a continuous map is a point or empty.
* {forward}`TauCeti.exists_mem_closure_mem_clusterSetOn`,
  {forward}`TauCeti.exists_mem_frontier_mem_clusterSetOn_of_notMem_image`,
  {forward}`TauCeti.closure_image_eq_biUnion_clusterSetOn` and
  {forward}`TauCeti.closure_image_eq_image_union_biUnion_clusterSetOn` — *the cluster sets cover the
  closure of the image* once $`\operatorname{closure}(U)` is compact: every adherent value of
  $`f '' U` is a cluster value at some point of $`\operatorname{closure}(U)` — at a point of
  $`\operatorname{frontier}(U)`, if the value is not attained and $`f` is continuous — so
  $`\operatorname{closure}(f '' U)` is the union of the cluster sets, and — for continuous $`f` — is
  the image together with the _boundary_ cluster values.
* {forward}`ContinuousOn.continuousOn_extendFrom_closure` — a continuous map on $`U` with a limit at
  every point of $`\operatorname{frontier}(U)` extends continuously to $`\operatorname{closure}(U)`
  by Mathlib's {name}`extendFrom`.
* {forward}`TauCeti.exists_continuousOn_closure_eqOn` — *the extension criterion*: a continuous map
  into a compact set, with subsingleton boundary cluster sets, extends continuously to
  $`\operatorname{closure}(U)`; {forward}`TauCeti.exists_continuousOn_closure_eqOn_of_isBounded` is
  the proper-metric form, where the compact set is the closure of the bounded image.
* {forward}`TauCeti.exists_tendsto_of_forall_exists` and
  {forward}`TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists` — *the Cauchy criterion*: in
  a complete metric codomain, an oscillation of $`f` near $`w` that tends to zero gives a limit
  along $`\mathcal{N}[U] w`, with no compactness assumed, and at every boundary point a continuous
  extension to $`\operatorname{closure}(U)`.
* {forward}`TauCeti.isPreconnected_clusterSetOn` and {forward}`TauCeti.isConnected_clusterSetOn` —
  *the cluster set is a continuum* once the approach regions $`U \cap t` are preconnected along a
  neighbourhood basis of $`w`; {forward}`TauCeti.isCompact_clusterSetOn_of_isBounded` and
  {forward}`TauCeti.isConnected_clusterSetOn_of_isBounded` are again the proper-metric forms.
* {forward}`TauCeti.isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset`,
  {forward}`TauCeti.isPreconnectedApproachAt_of_notMem_closure`,
  {forward}`TauCeti.IsPreconnectedApproachAt.congr`, and
  {forward}`TauCeti.isPreconnectedApproachAt_inter_of_mem_nhds` — metric-space, exterior, and
  set-germ properties of preconnected approach regions.

## References

* E. F. Collingwood and A. J. Lohwater, _The Theory of Cluster Sets_, Ch. 1.
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, Ch. 2.
-/

public section

namespace TauCeti

open Filter Metric Set Topology

/-! ## The cluster set -/

section TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {K : Set Y}
  {f : X → Y} {v : Y} {w : X}

/-- The *cluster set* of {lean}`f` on {lean}`U` at {lean}`w`: the set of values approached by
$`f(z)` as $`z` tends to {lean}`w` from inside {lean}`U`. Equivalently, the set of cluster points of
the filter $`\mathcal{N}[U] w` pushed forward by {lean}`f`.

The point {lean}`w` is not required to lie in {lean}`U`, and the interesting case is
{lean}`w ∈ frontier U`, where the cluster set records the boundary behaviour of {lean}`f`. If
{lean}`w ∉ closure U` the filter $`\mathcal{N}[U] w` is trivial and the cluster set is empty. -/
def clusterSetOn (f : X → Y) (U : Set X) (w : X) : Set Y := {v | MapClusterPt v (𝓝[U] w) f}

/-- Membership in the cluster set is exactly Mathlib's {name}`MapClusterPt` for the filter
$`\mathcal{N}[U] w`. This is the normal form: the alternative characterizations below are
deliberately left untagged. -/
@[simp]
lemma mem_clusterSetOn_iff : v ∈ clusterSetOn f U w ↔ MapClusterPt v (𝓝[U] w) f := Iff.rfl

/-- Membership in the cluster set, unfolded: every neighbourhood of {lean}`v` is hit by {lean}`f`
frequently along $`\mathcal{N}[U] w`. -/
lemma mem_clusterSetOn_iff_frequently :
    v ∈ clusterSetOn f U w ↔ ∀ s ∈ 𝓝 v, ∃ᶠ z in 𝓝[U] w, f z ∈ s :=
  mapClusterPt_iff_frequently

/-- The cluster set of {lean}`f` along {lean}`U` at {lean}`w` is the intersection of the closures of
the images under {lean}`f` of all sets in the neighbourhood filter $`\mathcal{N}[U] w`. -/
lemma clusterSetOn_eq_iInter : clusterSetOn f U w = ⋂ s ∈ 𝓝[U] w, closure (f '' s) := by
  ext v
  rw [mem_clusterSetOn_iff, MapClusterPt, clusterPt_iff_forall_mem_closure, mem_iInter₂]
  refine ⟨fun h s hs => h _ (image_mem_map hs), fun h t ht => ?_⟩
  exact closure_mono (image_preimage_subset f t) (h _ (mem_map.mp ht))

/-- The cluster set is closed: it is a set of cluster points of a filter. -/
lemma isClosed_clusterSetOn : IsClosed (clusterSetOn f U w) := isClosed_setOfPred_clusterPt

/-- Enlarging the set along which {lean}`f` is followed enlarges the cluster set. -/
lemma clusterSetOn_mono {V : Set X} (h : U ⊆ V) : clusterSetOn f U w ⊆ clusterSetOn f V w :=
  fun _ hv => hv.mono (nhdsWithin_mono w h)

/-- *The cluster set is local*: cutting the approach set down by a neighbourhood of the point leaves
it unchanged, since $`\mathcal{N}[U \cap V] w = \mathcal{N}[U] w` when {lean}`V ∈ 𝓝 w`. The converse
inclusion to {name}`TauCeti.clusterSetOn_mono` therefore holds for such a {lean}`V`, and a cluster
set may be computed inside any ball about {lean}`w`. -/
@[simp]
lemma clusterSetOn_inter_of_mem_nhds {V : Set X} (hV : V ∈ 𝓝 w) :
    clusterSetOn f (U ∩ V) w = clusterSetOn f U w := by
  ext v
  rw [mem_clusterSetOn_iff, mem_clusterSetOn_iff,
    nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hV)]

/-- Every cluster value is a limit of image points: the cluster set sits inside
{lean}`closure (f '' U)`. -/
lemma clusterSetOn_subset_closure_image : clusterSetOn f U w ⊆ closure (f '' U) :=
  fun _ hv => hv.clusterPt.mem_closure_of_mem _ (image_mem_map self_mem_nhdsWithin)

/-- The cluster set is compact whenever {lean}`f` maps {lean}`U` into a compact set: it is a closed
subset of that set. -/
lemma isCompact_clusterSetOn [T2Space Y] (hK : IsCompact K) (hfK : MapsTo f U K) :
    IsCompact (clusterSetOn f U w) :=
  hK.of_isClosed_subset isClosed_clusterSetOn <|
    clusterSetOn_subset_closure_image.trans <|
      hK.isClosed.closure_subset_iff.mpr hfK.image_subset

/-- *Off the closure of {lean}`U` the cluster set is empty*: the filter $`\mathcal{N}[U] w` is then
trivial. -/
@[simp]
lemma clusterSetOn_eq_empty_of_notMem_closure (hw : w ∉ closure U) : clusterSetOn f U w = ∅ := by
  have hbot : 𝓝[U] w = ⊥ := not_neBot.mp fun h => hw (mem_closure_iff_nhdsWithin_neBot.mpr h)
  ext v
  rw [mem_clusterSetOn_iff_frequently, hbot]
  simpa using (⟨univ, univ_mem⟩ : ∃ s : Set Y, s ∈ 𝓝 v)

/-- *The cluster set is nonempty at every point of the closure*, provided {lean}`f` maps {lean}`U`
into a compact set. Some such hypothesis is needed: the cluster set of $`z \mapsto 1 / z` on
$`\operatorname{ball}(0, 1) \setminus \{0\}` at $`0` is empty, the values escaping to infinity. -/
lemma clusterSetOn_nonempty (hK : IsCompact K) (hfK : MapsTo f U K) (hw : w ∈ closure U) :
    (clusterSetOn f U w).Nonempty := by
  have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  have hle : map f (𝓝[U] w) ≤ 𝓟 K :=
    le_principal_iff.mpr (mem_map.mpr (mem_of_superset self_mem_nhdsWithin hfK))
  obtain ⟨v, -, hv⟩ := hK.exists_mapClusterPt hle
  exact ⟨v, hv⟩

/-! ## Cluster sets and limits -/

/-- If {lean}`f` has a limit {lean}`v` along $`\mathcal{N}[U] w`, the cluster set is exactly
{lean}`({v} : Set Y)`.
-/
lemma clusterSetOn_eq_singleton_of_tendsto [T2Space Y] (hw : w ∈ closure U)
    (hv : Tendsto f (𝓝[U] w) (𝓝 v)) : clusterSetOn f U w = {v} := by
  have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  exact hv.setOf_mapClusterPt_eq_singleton

/-- *At a point of {lean}`U` where {lean}`f` is continuous the cluster set is the value.* Nothing
but {lean}`f w` is approached, so a cluster set carries information only at points off {lean}`U` —
which is why a boundary-correspondence theorem never has to say anything about the interior.

This is the normal form of a cluster set at an interior continuity point, and is tagged
{attr}`@[simp]`: with the two hypotheses to hand, {tactic}`simp [*]` rewrites
{lean}`clusterSetOn f U w` to {lean}`({f w} : Set Y)`. -/
@[simp]
lemma clusterSetOn_eq_singleton_of_continuousWithinAt [T2Space Y] (hw : w ∈ U)
    (hfc : ContinuousWithinAt f U w) : clusterSetOn f U w = {f w} :=
  clusterSetOn_eq_singleton_of_tendsto (subset_closure hw) hfc

/-- *A subsingleton cluster set is an honest limit.* If {lean}`f` maps {lean}`U` into a compact set
and the cluster set at {lean}`w ∈ closure U` has at most one element, then {lean}`f` converges along
$`\mathcal{N}[U] w`.

The compactness hypothesis is what makes this a genuine converse to
{name}`TauCeti.clusterSetOn_eq_singleton_of_tendsto` rather than a vacuous one: it forces the
cluster set to be nonempty, by {name}`TauCeti.clusterSetOn_nonempty`, and a filter with values in a
compact set and a unique cluster point converges to it. -/
theorem exists_tendsto_of_clusterSetOn_subsingleton (hK : IsCompact K) (hfK : MapsTo f U K)
    (hw : w ∈ closure U) (hsub : (clusterSetOn f U w).Subsingleton) :
    ∃ v, Tendsto f (𝓝[U] w) (𝓝 v) := by
  have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  obtain ⟨v, hv⟩ := clusterSetOn_nonempty hK hfK hw
  exact ⟨v, hK.tendsto_nhds_of_unique_mapClusterPt
    (mem_of_superset self_mem_nhdsWithin hfK) fun _ _ hu => hsub hu hv⟩

/-- *Off the frontier of a set the cluster set is a subsingleton.* At a point of the interior of
{lean}`U` it is the single value {lean}`f w` by continuity, and at a point outside {lean}`closure U`
it is empty. -/
theorem _root_.ContinuousOn.subsingleton_clusterSetOn_of_notMem_frontier [T2Space Y]
    (hfc : ContinuousOn f U) (hw : w ∉ frontier U) : (clusterSetOn f U w).Subsingleton := by
  by_cases hwU : w ∈ U
  · rw [clusterSetOn_eq_singleton_of_continuousWithinAt hwU (hfc w hwU)]
    exact subsingleton_singleton
  · rw [clusterSetOn_eq_empty_of_notMem_closure fun hc =>
      hw ⟨hc, fun hi => hwU (interior_subset hi)⟩]
    exact subsingleton_empty

/-! ## The cluster sets cover the closure of the image -/

/-- *Every adherent value of the image is a cluster value at some point of {lean}`closure U`*,
provided {lean}`closure U` is compact.

Aggregated over $`w`, this is the converse of {name}`TauCeti.clusterSetOn_subset_closure_image`, and
it is where compactness of the _domain_ side enters. That hypothesis cannot be dropped: on
{forward_lean}`U = Set.Ici (0 : ℝ)`, whose closure is not compact, the map $`f(x) = 1 / (1 + x)` has
image {lean}`Set.Ioc 0 1` and so has $`0` adherent to it, yet $`0` is a cluster value of {lean}`f`
at no point at all — the approach points have escaped to infinity.

No continuity is needed, and the proof is pure filter theory. The filter {lean}`comap f (𝓝 v) ⊓ 𝓟 U`
— "inside {lean}`U`, with image near {lean}`v`" — is nontrivial _because_ {lean}`v` is adherent to
$`f '' U`, and it is carried by {lean}`𝓟 (closure U)`; compactness supplies a cluster point $`w` of
it, and the witnessing filter
$`\mathcal{N}(w) \sqcap (\operatorname{comap}(f, \mathcal{N}(v)) \sqcap \mathcal{P}(U))` is a
nontrivial filter refining $`\mathcal{N}[U] w` whose image under {lean}`f` refines {lean}`𝓝 v`,
which is exactly what $`v \in \operatorname{clusterSetOn}(f, U, w)` asserts. -/
theorem exists_mem_closure_mem_clusterSetOn (hU : IsCompact (closure U))
    (hv : v ∈ closure (f '' U)) : ∃ w ∈ closure U, v ∈ clusterSetOn f U w := by
  have : (comap f (𝓝 v) ⊓ 𝓟 U).NeBot := by
    refine Filter.inf_principal_neBot_iff.mpr fun t ht => ?_
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨y, hys, z, hzU, rfl⟩ := mem_closure_iff_nhds.mp hv s hs
    exact ⟨z, hst hys, hzU⟩
  have hle : comap f (𝓝 v) ⊓ 𝓟 U ≤ 𝓟 (closure U) :=
    inf_le_right.trans (principal_mono.mpr subset_closure)
  obtain ⟨w, hw, hcp⟩ := hU.exists_clusterPt hle
  refine ⟨w, hw, ?_⟩
  have hnb : (𝓝 w ⊓ (comap f (𝓝 v) ⊓ 𝓟 U)).NeBot := hcp
  have hv' : map f (𝓝 w ⊓ (comap f (𝓝 v) ⊓ 𝓟 U)) ≤ 𝓝 v :=
    (map_mono (inf_le_right.trans inf_le_left)).trans map_comap_le
  have hw' : 𝓝 w ⊓ (comap f (𝓝 v) ⊓ 𝓟 U) ≤ 𝓝[U] w :=
    le_inf inf_le_left (inf_le_right.trans inf_le_right)
  exact (hnb.map f).mono (le_inf hv' (map_mono hw'))

/-- *An unattained adherent value of the image is a cluster value at a boundary point.* The
sharpening of {name}`TauCeti.exists_mem_closure_mem_clusterSetOn` that puts the witness on
{lean}`frontier U` rather than merely on {lean}`closure U`, for a {lean}`f` continuous on {lean}`U`:
a witness inside {lean}`U` would have the single cluster value $`f(w)`, by
{name}`TauCeti.clusterSetOn_eq_singleton_of_continuousWithinAt`, and {lean}`v` is assumed not to be
a value of {lean}`f` on {lean}`U`.

Neither openness of {lean}`U` nor any hypothesis on {lean}`frontier U` is needed. -/
theorem exists_mem_frontier_mem_clusterSetOn_of_notMem_image [T2Space Y]
    (hU : IsCompact (closure U)) (hfc : ContinuousOn f U) (hvc : v ∈ closure (f '' U))
    (hvn : v ∉ f '' U) : ∃ w ∈ frontier U, v ∈ clusterSetOn f U w := by
  obtain ⟨w, hw, hvw⟩ := exists_mem_closure_mem_clusterSetOn hU hvc
  have hwU : w ∉ U := fun hwU => by
    rw [clusterSetOn_eq_singleton_of_continuousWithinAt hwU (hfc w hwU), mem_singleton_iff] at hvw
    exact hvn (hvw ▸ mem_image_of_mem f hwU)
  refine ⟨w, ?_, hvw⟩
  rw [← closure_sdiff_interior]
  exact ⟨hw, fun hwi => hwU (interior_subset hwi)⟩

/-- *The cluster sets cover the closure of the image.* For a compact {lean}`closure U`, the closure
of $`f '' U` is exactly the union of the cluster sets of {lean}`f` on {lean}`U` over the points of
{lean}`closure U`.

Both inclusions have already been recorded: {name}`TauCeti.clusterSetOn_subset_closure_image` gives
one and {name}`TauCeti.exists_mem_closure_mem_clusterSetOn` the other. -/
theorem closure_image_eq_biUnion_clusterSetOn (hU : IsCompact (closure U)) :
    closure (f '' U) = ⋃ w ∈ closure U, clusterSetOn f U w :=
  subset_antisymm
    (fun _ hv => by
      obtain ⟨w, hw, hvw⟩ := exists_mem_closure_mem_clusterSetOn hU hv
      exact mem_biUnion hw hvw)
    (iUnion₂_subset fun _ _ => clusterSetOn_subset_closure_image)

/-- *The closure of the image is the image together with the boundary cluster values.* The
refinement of {name}`TauCeti.closure_image_eq_biUnion_clusterSetOn` for a continuous {lean}`f`: the
points of {lean}`U` contribute only the values $`f(w)` themselves, by
{name}`TauCeti.clusterSetOn_eq_singleton_of_continuousWithinAt`, so the whole of the new material
sits over {lean}`frontier U`.

This is the form in which the covering is used: subtracting $`f '' U` from both sides identifies
{lean}`closure (f '' U) \ f '' U` with the union of the boundary cluster sets, as soon as one knows
that the boundary cluster values avoid $`f '' U`. That difference is the _frontier_ of the image
only when $`f '' U` is open — which is an extra hypothesis, not part of this theorem, and is what
conformality supplies in
{name (scope := "TauCeti.Analysis.Complex.Conformal.ClusterSet")}`TauCeti.biUnion_clusterSetOn_eq_frontier_image`.
-/
theorem closure_image_eq_image_union_biUnion_clusterSetOn [T2Space Y] (hU : IsCompact (closure U))
    (hfc : ContinuousOn f U) :
    closure (f '' U) = f '' U ∪ ⋃ w ∈ frontier U, clusterSetOn f U w := by
  have hint : ⋃ w ∈ U, clusterSetOn f U w = f '' U := by
    ext v
    simp only [mem_iUnion₂, mem_image]
    refine ⟨fun ⟨w, hw, hv⟩ => ⟨w, hw, ?_⟩, fun ⟨w, hw, hv⟩ => ⟨w, hw, ?_⟩⟩
    · rw [clusterSetOn_eq_singleton_of_continuousWithinAt hw (hfc w hw),
        mem_singleton_iff] at hv
      exact hv.symm
    · rw [clusterSetOn_eq_singleton_of_continuousWithinAt hw (hfc w hw), mem_singleton_iff]
      exact hv.symm
  rw [closure_image_eq_biUnion_clusterSetOn hU, closure_eq_self_union_frontier, biUnion_union,
    hint]

end TopologicalSpace

/-! ## The metric picture -/

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {U : Set X} {f : X → Y}
  {v : Y} {w : X}

/-- The $`\varepsilon`-$`\delta` form of membership in the cluster set: {lean}`f` takes values
arbitrarily close to {lean}`v` at points of {lean}`U` arbitrarily close to {lean}`w`. -/
lemma mem_clusterSetOn_iff_forall_exists :
    v ∈ clusterSetOn f U w ↔ ∀ ε > 0, ∀ δ > 0, ∃ z ∈ U, dist z w < δ ∧ dist (f z) v < ε := by
  rw [mem_clusterSetOn_iff_frequently]
  constructor
  · intro h ε hε δ hδ
    obtain ⟨z, hz, hzU, hzd⟩ :=
      ((h _ (ball_mem_nhds v hε)).and_eventually
        (inter_mem_nhdsWithin U (ball_mem_nhds w hδ))).exists
    exact ⟨z, hzU, mem_ball.mp hzd, mem_ball.mp hz⟩
  · intro h s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [(nhdsWithin_basis_ball (x := w) (s := U)).frequently_iff]
    intro δ hδ
    obtain ⟨z, hzU, hzd, hfz⟩ := h ε hε δ hδ
    exact ⟨z, ⟨mem_ball.mpr hzd, hzU⟩, hball (mem_ball.mpr hfz)⟩

end PseudoMetricSpace

/-! ## The Cauchy criterion for a subsingleton cluster set -/

section MetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] {U : Set X} {f : X → Y} {w : X}

/-- *A uniformly small oscillation on the approach regions makes the cluster set a subsingleton.*
If, for every $`\varepsilon > 0`, the values of {lean}`f` on
$`U \cap \operatorname{ball}(w, \delta)` are within $`\varepsilon` of one another for some
$`\delta > 0`, then {lean}`f` has at most one cluster value at {lean}`w` along {lean}`U`.

This is the Cauchy criterion in cluster-set form, and it is how a _quantitative_ boundary estimate
is turned into the hypothesis of {name}`TauCeti.exists_tendsto_of_clusterSetOn_subsingleton` and of
{forward}`TauCeti.exists_continuousOn_closure_eqOn`: two cluster values are approached at points of
{lean}`U` arbitrarily close to {lean}`w`, hence at two points of a single approach region, where the
hypothesis holds them within $`\varepsilon` of each other.

Nothing is claimed about _existence_ of a cluster value, which is a compactness matter; the
codomain is a genuine metric space rather than a pseudometric one because the conclusion is an
equality of points. -/
theorem subsingleton_clusterSetOn_of_forall_exists
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U ∩ Metric.ball w δ, ∀ y ∈ U ∩ Metric.ball w δ,
      dist (f x) (f y) ≤ ε) :
    (clusterSetOn f U w).Subsingleton := by
  intro v₁ h₁ v₂ h₂
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, hosc⟩ := h (ε / 3) (by positivity)
  obtain ⟨x, hxU, hxd, hx⟩ := mem_clusterSetOn_iff_forall_exists.mp h₁ (ε / 3) (by positivity) δ hδ
  obtain ⟨y, hyU, hyd, hy⟩ := mem_clusterSetOn_iff_forall_exists.mp h₂ (ε / 3) (by positivity) δ hδ
  have hxy := hosc x ⟨hxU, Metric.mem_ball.mpr hxd⟩ y ⟨hyU, Metric.mem_ball.mpr hyd⟩
  have h₁' : dist v₁ (f x) < ε / 3 := by rwa [dist_comm]
  calc dist v₁ v₂ ≤ dist v₁ (f x) + dist (f x) (f y) + dist (f y) v₂ := dist_triangle4 _ _ _ _
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h₁'.le hxy) hy.le
    _ = ε := by ring

end MetricSpace

section CompleteSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [CompleteSpace Y] {U : Set X}
  {f : X → Y} {w : X}

/-- *A uniformly small oscillation on the approach regions gives a limit in a complete space.* If,
for every $`\varepsilon > 0`, the values of {lean}`f` on $`U \cap \operatorname{ball}(w, \delta)`
are within $`\varepsilon` of one another for some $`\delta > 0`, and the codomain is complete, then
{lean}`f` has a limit at {lean}`w` along {lean}`U`.

This is the Cauchy criterion: the hypothesis says that {lean}`f` maps $`\mathcal{N}[U] w` to a
Cauchy filter. Unlike {name}`TauCeti.exists_tendsto_of_clusterSetOn_subsingleton`, no compact set
containing the values of {lean}`f` is needed, and {lean}`w` need not lie in {lean}`closure U`, the
filter $`\mathcal{N}[U] w` being trivial otherwise. -/
theorem exists_tendsto_of_forall_exists
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U ∩ Metric.ball w δ, ∀ y ∈ U ∩ Metric.ball w δ,
      dist (f x) (f y) ≤ ε) :
    ∃ v, Tendsto f (𝓝[U] w) (𝓝 v) := by
  rcases (𝓝[U] w).eq_or_neBot with hbot | hne
  · exact ⟨f w, hbot ▸ tendsto_bot⟩
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨hne.map f, fun ε hε => ?_⟩)
  obtain ⟨δ, hδ, hosc⟩ := h (ε / 2) (by positivity)
  refine ⟨f '' (U ∩ ball w δ), image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds w hδ)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  linarith [hosc x hx y hy]

end CompleteSpace

/-! ## The extension criterion -/

section RegularExtension

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y] {U : Set X}
  {f : X → Y}

/-- A function continuous on {lean}`U` with a limit along $`\mathcal{N}[U] w` at every point $`w` of
{lean}`frontier U` extends continuously to {lean}`closure U`: $`\operatorname{extendFrom}(U, f)` is
continuous on {lean}`closure U`. {lean}`U` need not be open: a point of {lean}`closure U` outside
{lean}`U` lies in {lean}`frontier U`, and at a point of {lean}`U` continuity supplies the limit that
Mathlib's {name}`continuousOn_extendFrom` asks for. -/
theorem _root_.ContinuousOn.continuousOn_extendFrom_closure (hfc : ContinuousOn f U)
    (hlim : ∀ w ∈ frontier U, ∃ v, Tendsto f (𝓝[U] w) (𝓝 v)) :
    ContinuousOn (extendFrom U f) (closure U) := by
  refine continuousOn_extendFrom subset_rfl fun w hw => ?_
  by_cases hwU : w ∈ U
  · exact ⟨f w, hfc w hwU⟩
  · exact hlim w ⟨hw, fun hwi => hwU (interior_subset hwi)⟩

end RegularExtension

section Extension

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y] {U : Set X}
  {K : Set Y} {f : X → Y}

/-- *The extension criterion.* A continuous function on {lean}`U`, taking values in a compact set
and whose cluster set at each boundary point has at most one element, extends continuously to
{lean}`closure U`. {lean}`U` need not be open: a point of {lean}`closure U` outside {lean}`U` lies
in {lean}`frontier U`.

The compactness is what {name}`TauCeti.exists_tendsto_of_clusterSetOn_subsingleton` consumes to turn
each subsingleton boundary cluster set into a limit. Having a limit at every point of
{lean}`frontier U`, the map extends by Mathlib's {name}`extendFrom`, which is continuous on
{lean}`closure U` by {name}`ContinuousOn.continuousOn_extendFrom_closure` and agrees with {lean}`f`
on {lean}`U` by {name}`extendFrom_extends`.
{forward}`TauCeti.exists_continuousOn_closure_eqOn_of_isBounded` is the common special case of a
bounded-image map into a proper metric space.

This is the form in which a boundary-correspondence theorem is applied: whatever geometric
hypothesis one places on {lean}`frontier U`, it is used only to check that the boundary cluster sets
are singletons, and this theorem converts that check into a continuous extension. No cluster-set
hypothesis is needed at the _interior_ points of {lean}`U`, where continuity already makes the
cluster set the singleton $`\{f(w)\}`.

The conclusion is exactly a continuous extension: $`F` is continuous on {lean}`closure U` and agrees
with {lean}`f` on {lean}`U`. Nothing is claimed about injectivity of $`F` on {lean}`closure U`; that
is an independent matter, requiring a separate proof that $`F` is injective on {lean}`frontier U`.
-/
theorem exists_continuousOn_closure_eqOn (hfc : ContinuousOn f U)
    (hK : IsCompact K) (hfK : MapsTo f U K)
    (hsub : ∀ w ∈ frontier U, (clusterSetOn f U w).Subsingleton) :
    ∃ F : X → Y, ContinuousOn F (closure U) ∧ EqOn F f U := by
  exact ⟨extendFrom U f, hfc.continuousOn_extendFrom_closure fun w hw =>
    exists_tendsto_of_clusterSetOn_subsingleton hK hfK (frontier_subset_closure hw) (hsub w hw),
    extendFrom_extends hfc⟩

end Extension

section ProperExtension

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [ProperSpace Y] {U : Set X} {f : X → Y}

/-- *The extension criterion for a bounded map into a proper metric space.* The special case of
{name}`TauCeti.exists_continuousOn_closure_eqOn` in which the compact set containing the values of
{lean}`f` is the closure of a bounded image, properness of the codomain being what makes that
closure compact. -/
theorem exists_continuousOn_closure_eqOn_of_isBounded (hfc : ContinuousOn f U)
    (hfb : Bornology.IsBounded (f '' U))
    (hsub : ∀ w ∈ frontier U, (clusterSetOn f U w).Subsingleton) :
    ∃ F : X → Y, ContinuousOn F (closure U) ∧ EqOn F f U :=
  exists_continuousOn_closure_eqOn hfc hfb.isCompact_closure
    (fun z hz => subset_closure ⟨z, hz, rfl⟩) hsub

end ProperExtension

section CompleteExtension

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y] {U : Set X}
  {f : X → Y}

/-- *The extension criterion for a complete metric codomain.* A continuous function on {lean}`U`
whose oscillation on the approach regions $`U \cap \operatorname{ball}(w, \delta)` tends to zero at
every boundary point $`w` extends continuously to {lean}`closure U`.

The limits at the boundary points come from the Cauchy criterion
{name}`TauCeti.exists_tendsto_of_forall_exists`, so, unlike
{name}`TauCeti.exists_continuousOn_closure_eqOn`, no compact set containing the values of {lean}`f`
is needed. Neither theorem assumes {lean}`U` open. -/
theorem exists_continuousOn_closure_eqOn_of_forall_exists (hfc : ContinuousOn f U)
    (h : ∀ w ∈ frontier U, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U ∩ Metric.ball w δ,
      ∀ y ∈ U ∩ Metric.ball w δ, dist (f x) (f y) ≤ ε) :
    ∃ F : X → Y, ContinuousOn F (closure U) ∧ EqOn F f U :=
  ⟨extendFrom U f, hfc.continuousOn_extendFrom_closure fun w hw =>
    exists_tendsto_of_forall_exists (h w hw), extendFrom_extends hfc⟩

end CompleteExtension

/-! ### Preconnected approach regions -/

section ApproachRegions

variable {X : Type*} [TopologicalSpace X]

/-- A set has *preconnected approach regions at {lean}`a`* if every
neighbourhood of {lean}`a` contains a smaller neighbourhood whose trace on
the set is preconnected.  This is the exact local input in the
cluster-set continuum theorem ({forward}`TauCeti.isPreconnected_clusterSetOn`). -/
def IsPreconnectedApproachAt (U : Set X) (a : X) : Prop :=
  ∀ s ∈ nhds a, ∃ t ∈ nhds a, t ⊆ s ∧ IsPreconnected (U ∩ t)

/-- {name}`TauCeti.IsPreconnectedApproachAt` restated as an {name}`Iff`, so that it can be
established and consumed in its neighbourhood-basis form without unfolding the definition — which
downstream modules cannot do, the definition being public but not exposed. -/
theorem isPreconnectedApproachAt_def {U : Set X} {a : X} :
    IsPreconnectedApproachAt U a ↔
      ∀ s ∈ 𝓝 a, ∃ t ∈ 𝓝 a, t ⊆ s ∧ IsPreconnected (U ∩ t) :=
  Iff.rfl

/-- *Local connectedness gives preconnected approach regions.* If for every $`\varepsilon > 0` some
preconnected $`C \subseteq U \cap \operatorname{ball}(a, \varepsilon)` contains
$`U \cap \operatorname{ball}(a, \delta)` for a $`\delta > 0`, then {lean}`U` has preconnected
approach regions at {lean}`a`. -/
theorem isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset
    {Y : Type*} [PseudoMetricSpace Y] {U : Set Y} {a : Y}
    (h : ∀ ε > 0, ∃ δ > 0, ∃ C ⊆ U ∩ ball a ε,
      IsPreconnected C ∧ U ∩ ball a δ ⊆ C) :
    IsPreconnectedApproachAt U a := by
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨δ, hδ, C, hCU, hCpre, hsub⟩ := h ε hε
  refine ⟨ball a (min δ ε) ∪ C,
    mem_of_superset (ball_mem_nhds a (lt_min hδ hε)) subset_union_left, ?_, ?_⟩
  · exact union_subset ((ball_subset_ball (min_le_right δ ε)).trans hεs)
      ((hCU.trans inter_subset_right).trans hεs)
  · have heq : U ∩ (ball a (min δ ε) ∪ C) = C := by
      apply subset_antisymm
      · rintro z ⟨hzU, hz | hz⟩
        · exact hsub ⟨hzU, ball_subset_ball (min_le_left δ ε) hz⟩
        · exact hz
      · exact fun z hz => ⟨(hCU hz).1, Or.inr hz⟩
    rw [heq]
    exact hCpre

/-- A set with preconnected traces on the balls $`\operatorname{ball}(a, \delta)`,
$`0 < \delta \le \rho`, has preconnected approach regions at {lean}`a`. -/
theorem isPreconnectedApproachAt_of_isPreconnected_inter_ball {Y : Type*} [PseudoMetricSpace Y]
    {U : Set Y} {a : Y} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ δ, 0 < δ → δ ≤ ρ → IsPreconnected (U ∩ ball a δ)) :
    IsPreconnectedApproachAt U a :=
  isPreconnectedApproachAt_of_forall_exists_isPreconnected_superset fun ε hε =>
    ⟨min ε ρ, lt_min hε hρ, U ∩ ball a (min ε ρ),
      inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _)),
      h _ (lt_min hε hρ) (min_le_right _ _), subset_rfl⟩

/-- *Preconnected approach regions are carried along a map with a continuous left inverse.* Let
{lean}`φ` be continuous on {lean}`U` and at {lean}`a`, and let {lean}`κ` be a left inverse of
{lean}`φ` on {lean}`U` which is continuous at {lean}`φ a` and sends it back to {lean}`a`. If
{lean}`U` has preconnected approach regions at {lean}`a`, then $`\varphi '' U` has preconnected
approach regions at {lean}`φ a`. -/
theorem IsPreconnectedApproachAt.image {Y : Type*} [TopologicalSpace Y] {U : Set X} {a : X}
    {φ : X → Y} {κ : Y → X} (h : IsPreconnectedApproachAt U a) (hφa : ContinuousAt φ a)
    (hφU : ContinuousOn φ U) (hκ : ContinuousAt κ (φ a)) (hκa : κ (φ a) = a)
    (hκφ : LeftInvOn κ φ U) : IsPreconnectedApproachAt (φ '' U) (φ a) := by
  intro s hs
  obtain ⟨t, ht, hts, htU⟩ := h _ (hφa.preimage_mem_nhds hs)
  refine ⟨κ ⁻¹' t ∩ s, inter_mem (hκ.preimage_mem_nhds (by rwa [hκa])) hs, inter_subset_right,
    ?_⟩
  have heq : φ '' U ∩ (κ ⁻¹' t ∩ s) = φ '' (U ∩ t) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxt, -⟩
      exact ⟨x, ⟨hx, by rwa [mem_preimage, hκφ hx] at hxt⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
      exact ⟨mem_image_of_mem φ hx, by rwa [mem_preimage, hκφ hx], hts hxt⟩
  rw [heq]
  exact htU.image _ (hφU.mono inter_subset_left)

/-- Off the closure of {lean}`U`, a neighbourhood disjoint from {lean}`U` witnesses preconnected
approach regions trivially. -/
theorem isPreconnectedApproachAt_of_notMem_closure {U : Set X} {a : X} (ha : a ∉ closure U) :
    IsPreconnectedApproachAt U a := by
  refine fun s hs =>
    ⟨s ∩ (closure U)ᶜ, inter_mem hs (isClosed_closure.isOpen_compl.mem_nhds ha),
      inter_subset_left, ?_⟩
  have heq : U ∩ (s ∩ (closure U)ᶜ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxU, _, hxc⟩ => hxc (subset_closure hxU)
  rw [heq]
  exact isPreconnected_empty

/-- Preconnected approach regions depend only on the set germ at the approach point. -/
theorem IsPreconnectedApproachAt.congr {U V : Set X} {a : X}
    (h : IsPreconnectedApproachAt U a) (hUV : U =ᶠ[𝓝 a] V) :
    IsPreconnectedApproachAt V a := by
  have hW : {x | x ∈ U ↔ x ∈ V} ∈ 𝓝 a := eventuallyEqSet_iff.mp hUV
  intro s hs
  obtain ⟨t, ht, hts, htp⟩ := h (s ∩ {x | x ∈ U ↔ x ∈ V}) (inter_mem hs hW)
  refine ⟨t, ht, hts.trans inter_subset_left, ?_⟩
  have heq : V ∩ t = U ∩ t := by
    ext x
    exact ⟨fun ⟨hxV, hxt⟩ => ⟨(hts hxt).2.mpr hxV, hxt⟩,
      fun ⟨hxU, hxt⟩ => ⟨(hts hxt).2.mp hxU, hxt⟩⟩
  rwa [heq]

/-- Germ-equivalent sets at {lean}`a` have the same preconnected-approach property at {lean}`a`. -/
theorem isPreconnectedApproachAt_congr {U V : Set X} {a : X} (hUV : U =ᶠ[𝓝 a] V) :
    IsPreconnectedApproachAt U a ↔ IsPreconnectedApproachAt V a :=
  ⟨fun h => h.congr hUV, fun h => h.congr hUV.symm⟩

/-- Cutting the set down by a neighbourhood of {lean}`a` leaves {name}`IsPreconnectedApproachAt`
unchanged, parallel to {name}`TauCeti.clusterSetOn_inter_of_mem_nhds`. -/
@[simp]
theorem isPreconnectedApproachAt_inter_of_mem_nhds {U V : Set X} {a : X} (hV : V ∈ 𝓝 a) :
    IsPreconnectedApproachAt (U ∩ V) a ↔ IsPreconnectedApproachAt U a :=
  isPreconnectedApproachAt_congr <|
    eventuallyEqSet_iff.mpr <| by
      filter_upwards [hV] with x hxV
      exact ⟨fun h => h.1, fun hxU => ⟨hxU, hxV⟩⟩

end ApproachRegions

/-! ## The cluster set as a continuum -/

section Continuum

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {U : Set X}
  {K : Set Y} {f : X → Y} {w : X}

/-- The cluster set of a map into a Hausdorff space is connected if the approach regions in
{lean}`U` at {lean}`w` are preconnected, {lean}`w ∈ closure U`, and {lean}`f` is continuous on
{lean}`U` and maps it into a compact set. The closure hypothesis ensures the cluster set is
nonempty. Together with {name}`TauCeti.isCompact_clusterSetOn` this gives the classical continuum
statement of Collingwood–Lohwater. -/
theorem isConnected_clusterSetOn (hK : IsCompact K) (hfK : MapsTo f U K) (hfc : ContinuousOn f U)
    (hw : w ∈ closure U)
    (hconn : IsPreconnectedApproachAt U w) :
    IsConnected (clusterSetOn f U w) := by
  have hp : ∀ s ∈ 𝓝 w, ∃ t, (t ∈ 𝓝 w ∧ IsPreconnected (t ∩ U)) ∧ t ⊆ s := by
    intro s hs
    obtain ⟨t, htw, hts, htp⟩ := hconn s hs
    exact ⟨t, ⟨htw, by rwa [inter_comm]⟩, hts⟩
  have hbasis : (𝓝 w).HasBasis (fun t => t ∈ 𝓝 w ∧ IsPreconnected (t ∩ U)) (fun t => t) :=
    ⟨fun s => ⟨hp s, fun ⟨t, ht, hts⟩ => mem_of_superset ht.1 hts⟩⟩
  have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  exact (nhdsWithin_hasBasis hbasis U).isConnected_setOf_mapClusterPt
    (fun _ ht ↦ ht.2) (fun _ _ ↦ hfc.mono inter_subset_right) hK
    (eventually_mem_nhdsWithin.mono hfK)

/-- *The cluster set is preconnected when the approach regions are.* If {lean}`f` is continuous on
{lean}`U` with values in a compact set, and {lean}`w` has a neighbourhood basis of sets $`t` whose
trace $`U \cap t` on {lean}`U` is preconnected, then the cluster set of {lean}`f` on {lean}`U` at
{lean}`w` is preconnected.

The basis hypothesis is what a domain contributes: it holds at every point of the closure of a
convex {lean}`U`, and more generally whenever {lean}`U` is locally connected along its boundary. It
cannot be dropped — the cluster set of a map on a disconnected {lean}`U` is a union of the cluster
sets along the pieces, which have no reason to meet. -/
theorem isPreconnected_clusterSetOn (hK : IsCompact K) (hfK : MapsTo f U K)
    (hfc : ContinuousOn f U)
    (hconn : IsPreconnectedApproachAt U w) :
    IsPreconnected (clusterSetOn f U w) := by
  by_cases hw : w ∈ closure U
  · exact (isConnected_clusterSetOn hK hfK hfc hw hconn).isPreconnected
  · rw [clusterSetOn_eq_empty_of_notMem_closure hw]
    exact isPreconnected_empty

end Continuum

section ProperContinuum

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [ProperSpace Y] {U : Set X}
  {f : X → Y} {w : X}

/-- The cluster set of a map with bounded image into a proper metric space is compact: the special
case of {name}`TauCeti.isCompact_clusterSetOn` in which the compact set containing the values is the
closure of the bounded image. -/
lemma isCompact_clusterSetOn_of_isBounded (hfb : Bornology.IsBounded (f '' U)) :
    IsCompact (clusterSetOn f U w) :=
  isCompact_clusterSetOn hfb.isCompact_closure fun z hz => subset_closure ⟨z, hz, rfl⟩

/-- *The continuum form for a bounded map into a proper metric space*, the special case of
{name}`TauCeti.isConnected_clusterSetOn` in which the compact set containing the values is the
closure of the bounded image. -/
theorem isConnected_clusterSetOn_of_isBounded (hfc : ContinuousOn f U)
    (hfb : Bornology.IsBounded (f '' U)) (hw : w ∈ closure U)
    (hconn : IsPreconnectedApproachAt U w) :
    IsConnected (clusterSetOn f U w) :=
  isConnected_clusterSetOn hfb.isCompact_closure (fun z hz => subset_closure ⟨z, hz, rfl⟩) hfc hw
    hconn

end ProperContinuum

end TauCeti
