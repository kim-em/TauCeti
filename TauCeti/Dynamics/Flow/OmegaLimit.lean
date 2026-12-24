/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Topology.MapClusterPt
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Order.Filter.AtTopBot.Map
import TauCeti.Dynamics.OmegaLimit
import scripts.DocRoles

set_option doc.verso true

/-!
# ω-limit sets of flows and maximal invariant subsets

Let $`\phi` be a flow of an additive monoid $`\tau`, $`f` a filter on $`\tau` invariant under
translations (such as {name}`Filter.atTop` for $`\tau = \mathbb{R}`) and $`P` a closed set. The
ω-limit set with respect to $`f` of any set whose images under $`\phi t` lie in $`P` for
$`f`-eventually all $`t` is contained in the maximal invariant subset
$`\operatorname{Inv}(P) = \{x \mid \forall t,\ \phi(t, x) \in P\}`
({forward}`Flow.omegaLimit_subset_setOf_forall_apply_mem`). When $`P` is compact and the space is
Hausdorff, Mathlib's ω-limit absorption theorem then shows that such a set is eventually carried
into every open neighbourhood of $`\operatorname{Inv}(P)`
({forward}`Flow.eventually_mapsTo_of_isCompact_of_isOpen`).

For a point $`x`, the limit set $`\omega(f, \phi, \{x\})` is the set of cluster points of the
trajectory $`t \mapsto \phi t x` along $`f`; with $`f` = {name}`Filter.atTop` it is the ω-limit set
of $`x`, and for a flow of a group with $`f` = {name}`Filter.atBot` it is the α-limit set. The
second part of the file develops the limit set of a point for a flow of an arbitrary topological
additive monoid, with two conditions on $`f`, each assumed where it is needed:

* _translation invariance_, $`\forall t,\ \operatorname{Tendsto}(t + \cdot, f, f)`, under which
  Mathlib's {name}`Flow.isInvariant_omegaLimit` makes limit sets invariant;
* _translation surjectivity_, $`\forall t,\ f \le \operatorname{map}(t + \cdot, f)`: a set $`A` of
  times belongs to $`f` as soon as $`t + s \in A` for $`f`-eventually all $`s`.

The filters {name}`Filter.atTop` on $`\mathbb{R}`, $`\mathbb{Z}`, $`\mathbb{N}` and on the
nonnegative reals, and {name}`Filter.atBot` on $`\mathbb{R}` and $`\mathbb{Z}`, are fixed by every
translation $`(\cdot + t)` of their monoid of times (Mathlib's
{name (scope := "Mathlib.Order.Filter.AtTopBot.Archimedean")}`Filter.map_add_atTop_eq` and
{name}`Filter.map_add_atTop_eq_nat`, Tau Ceti's
{name (scope := "TauCeti.Order.Filter.AtTopBot.Group")}`TauCeti.map_add_atBot_eq` and
{name (scope := "TauCeti.Order.Filter.AtTopBot.Group")}`TauCeti.map_add_atTop_nonneg_eq`), and so
satisfy both conditions. {forward}`Flow.omegaLimit_subset_of_subset_omegaLimit` allows the two limit
sets in Mathlib's {name}`Flow.omegaLimit_omegaLimit` inclusion to use different time filters, even
for a monoid of times.

These results, with the compactness of limit sets in {module}`TauCeti.Dynamics.OmegaLimit`, are the
basic properties of ω-limit sets used in the Poincaré–Bendixson theory of flows on surfaces, where
the limit set of a trajectory confined to a compact set is a nonempty compact connected set on
which the flow acts by surjections.

## Main results

* {forward}`Flow.isFixedPt_of_tendsto_of_tendsto_add`: the limit of a convergent trajectory is fixed
  by each time map whose left translation tends to the time filter along itself. It uses the
  cluster-point characterizations in {module}`TauCeti.Topology.MapClusterPt`; the limit set of a
  convergent trajectory, {name}`TauCeti.omegaLimit_singleton_eq_singleton_of_tendsto`, and the
  compactness of the limit set of an eventually compactly confined trajectory,
  {name}`TauCeti.isCompact_omegaLimit_of_eventually_mem`, are in
  {module}`TauCeti.Dynamics.OmegaLimit`.

* {forward}`Flow.isConnected_omegaLimit_of_hasBasis`: the ω-limit set of an eventually compactly
  confined orbit in a Hausdorff space is connected along a nontrivial time filter with a
  preconnected basis.
* {forward}`Flow.image_omegaLimit_eq_of_eventually_mem`: a time map is onto the limit set of an
  eventually compactly confined orbit when translation by that time preserves the time filter.

* {forward}`Flow.isClosed_setOf_forall_apply_mem`: the maximal invariant subset of a closed set is
  closed.
* {forward}`Flow.isInvariant_setOf_forall_apply_mem`, {forward}`Flow.setOf_forall_apply_mem_subset`:
  the maximal invariant subset of $`P` is invariant and contained in $`P`.
* {forward}`Flow.omegaLimit_subset_setOf_forall_apply_mem`: ω-limit sets of sets eventually mapped
  into a closed set $`P` lie in the maximal invariant subset of $`P`.
* {forward}`Flow.eventually_mapsTo_of_isCompact_of_isOpen`: for compact $`P`, such sets are
  eventually carried into every open neighbourhood of the maximal invariant subset of $`P`.
* {forward}`Flow.omegaLimit_subset_of_subset_omegaLimit`: the limit set of a subset of
  $`\omega f \phi s` along any filter lies in $`\omega f \phi s` if $`f` is translation invariant.
* {forward}`Flow.omegaLimit_atBot_subset_omegaLimit_atTop_of_mem_omegaLimit`: if the time group has
  a left-translation-invariant preorder, the α-limit set of any point in the ω-limit set of $`x`
  lies in the ω-limit set of $`x`.

## References

* G. Teschl, _Ordinary Differential Equations and Dynamical Systems_, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.3, Lemmas 6.5, 6.6 and 6.7.
-/

public section

open Filter Set Topology
open scoped omegaLimit

namespace Flow

/-- If left translation by {lean}`t` preserves the time filter, then the time-{lean}`t` map takes
the limit set of an eventually compactly confined orbit in a Hausdorff space onto itself. The two
filter inequalities express preservation of the filter in each direction. -/
theorem image_omegaLimit_eq_of_eventually_mem {τ X : Type*} [TopologicalSpace τ]
    [AddZero τ] [TopologicalSpace X] [T2Space X] (φ : Flow τ X)
    {f : Filter τ} {x : X} {K : Set X} {t : τ} (hK : IsCompact K)
    (hx : ∀ᶠ s in f, φ s x ∈ K) (hinv : Tendsto (t + ·) f f) (hsurj : f ≤ map (t + ·) f) :
    φ t '' omegaLimit f φ {x} = omegaLimit f φ {x} := by
  let u : τ → X := fun s ↦ φ s x
  have hc := φ.continuous_toFun t
  have hcomp : φ t ∘ u = u ∘ (t + ·) := funext fun s ↦ (φ.map_add t s x).symm
  have htranslate (y : X) :
      MapClusterPt y f (φ t ∘ u) ↔ MapClusterPt y (map (t + ·) f) u := by
    rw [hcomp, mapClusterPt_comp]
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    exact ((htranslate _).mp (hz.continuousAt_comp hc.continuousAt)).mono hinv
  · intro hy
    have hy' := (htranslate y).mpr (hy.mono hsurj)
    obtain ⟨z, _, hz, rfl⟩ := hK.exists_mapClusterPt_of_comp hx hc.continuousOn hy'
    exact ⟨z, (mem_omegaLimit_singleton_iff_mapClusterPt f φ x z).mpr hz, rfl⟩

/-- If the trajectory of {lean}`x` converges to {lean}`p` along the nontrivial filter {lean}`f` in a
Hausdorff space, then {lean}`p` is fixed by the time map at {lean}`t` whenever left translation by
{lean}`t` tends to {lean}`f` along {lean}`f`. -/
theorem isFixedPt_of_tendsto_of_tendsto_add {τ X : Type*}
    [TopologicalSpace τ] [AddZero τ] [TopologicalSpace X] [T2Space X]
    (ϕ : Flow τ X) {f : Filter τ} [NeBot f] {x p : X}
    (h : Tendsto (fun s ↦ ϕ s x) f (𝓝 p)) {t : τ} (ht : Tendsto (t + ·) f f) :
    Function.IsFixedPt (ϕ t) p := by
  have hc : ContinuousAt (ϕ t) p := (ϕ.continuous_toFun t).continuousAt
  have hshift : MapClusterPt (ϕ t p) f (fun s ↦ ϕ (t + s) x) := by
    simp only [ϕ.map_add]
    exact h.mapClusterPt.continuousAt_comp hc
  exact h.mapClusterPt_iff_eq.mp (hshift.of_comp ht)

/-- The {name}`omegaLimit` of an orbit in a Hausdorff phase space is connected if the nontrivial
time filter has a preconnected basis and the orbit is eventually contained in a compact set. For
compactly confined forward orbits in Euclidean space, see Teschl, _Ordinary Differential Equations
and Dynamical Systems_, AMS Graduate Studies in Mathematics 140, 2012, Lemma 6.6. -/
theorem isConnected_omegaLimit_of_hasBasis {τ X ι : Type*} [TopologicalSpace τ]
    [AddZero τ] [TopologicalSpace X] [T2Space X] (φ : Flow τ X) {f : Filter τ} [NeBot f]
    {p : ι → Prop} {s : ι → Set τ} {x : X} {K : Set X}
    (hb : f.HasBasis p s) (hp : ∀ i, p i → IsPreconnected (s i))
    (hK : IsCompact K) (h : ∀ᶠ t in f, φ t x ∈ K) :
    IsConnected (omegaLimit f φ {x}) := by
  have horbit : Continuous (fun t ↦ φ t x) := φ.continuous continuous_id continuous_const
  have heq : omegaLimit f φ {x} = {y | MapClusterPt y f fun t ↦ φ t x} := by
    ext y
    exact mem_omegaLimit_singleton_iff_mapClusterPt (f := f) (ϕ := φ) x y
  rw [heq]
  exact hb.isConnected_setOf_mapClusterPt hp (fun _ _ ↦ horbit.continuousOn) hK h

variable {τ : Type*} [TopologicalSpace τ] [AddMonoid τ] {α : Type*} [TopologicalSpace α]
  {ϕ : Flow τ α} {f : Filter τ} {P s : Set α}

/-- The maximal invariant subset {lean}`{x | ∀ t, ϕ t x ∈ P}` of a closed set {lean}`P` is closed.
-/
theorem isClosed_setOf_forall_apply_mem (hP : IsClosed P) : IsClosed {x | ∀ t, ϕ t x ∈ P} := by
  rw [ofPred_forall]
  exact isClosed_iInter fun t ↦ hP.preimage (ϕ.continuous_toFun t)

/-- The maximal invariant subset {lean}`{x | ∀ t, ϕ t x ∈ P}` of {lean}`P` is invariant under the
flow. -/
theorem isInvariant_setOf_forall_apply_mem : IsInvariant ϕ {x | ∀ t, ϕ t x ∈ P} :=
  fun t x hx s ↦ by
    rw [← map_add]
    exact hx (s + t)

/-- The maximal invariant subset {lean}`{x | ∀ t, ϕ t x ∈ P}` of {lean}`P` is contained in
{lean}`P`. -/
theorem setOf_forall_apply_mem_subset : {x | ∀ t, ϕ t x ∈ P} ⊆ P :=
  fun x hx ↦ by simpa using hx 0

/-- The ω-limit set, with respect to a translation-invariant filter {lean}`f`, of a set whose images
eventually lie in a closed set {lean}`P` is contained in the maximal invariant subset of {lean}`P`,
the set of points whose whole orbit lies in {lean}`P`. -/
theorem omegaLimit_subset_setOf_forall_apply_mem (hf : ∀ t, Tendsto (t + ·) f f)
    (hP : IsClosed P) (hs : ∀ᶠ t in f, MapsTo (ϕ t) s P) : ω f ϕ s ⊆ {x | ∀ t, ϕ t x ∈ P} :=
  fun _ hy t ↦ TauCeti.omegaLimit_subset_of_isClosed_absorbing hP hs
    (isInvariant_omegaLimit f ϕ s hf t hy)

/-- *Attraction to the maximal invariant subset.* If {lean}`P` is compact in a Hausdorff space and
{lean}`f` is a translation-invariant filter, a set whose images eventually lie in {lean}`P` is
eventually carried by the flow into every open neighbourhood of the maximal invariant subset of
{lean}`P`. -/
theorem eventually_mapsTo_of_isCompact_of_isOpen [T2Space α] (hf : ∀ t, Tendsto (t + ·) f f)
    (hP : IsCompact P) (hs : ∀ᶠ t in f, MapsTo (ϕ t) s P) {U : Set α} (hU : IsOpen U)
    (hPU : {x | ∀ t, ϕ t x ∈ P} ⊆ U) : ∀ᶠ t in f, MapsTo (ϕ t) s U :=
  eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset _ _ _ hP hs hU
    ((omegaLimit_subset_setOf_forall_apply_mem hf hP.isClosed hs).trans hPU)

/-- If the time filter {lean}`f` is translation invariant, the limit set of any subset {lean}`A` of
{lean}`ω f ϕ s` along any filter {lean}`g` is contained in {lean}`ω f ϕ s`. -/
theorem omegaLimit_subset_of_subset_omegaLimit {g : Filter τ} (hf : ∀ t, Tendsto (t + ·) f f)
    {A : Set α} (hA : A ⊆ ω f ϕ s) : ω g ϕ A ⊆ ω f ϕ s := by
  have hInv : IsInvariant ϕ (ω f ϕ s) := isInvariant_omegaLimit f ϕ s hf
  exact TauCeti.omegaLimit_subset_of_isClosed_absorbing (isClosed_omegaLimit f ϕ s)
    (Eventually.of_forall fun t ↦ (hInv t).mono_left hA)

/-- For a flow {lean}`ϕ` whose time group has a left-translation-invariant preorder, if {lean}`y` is
in the ω-limit set of {lean}`x`, then the α-limit set of {lean}`y` is contained in the ω-limit set
of {lean}`x`. -/
theorem omegaLimit_atBot_subset_omegaLimit_atTop_of_mem_omegaLimit {T : Type*}
    [TopologicalSpace T] [AddGroup T] [Preorder T] [AddLeftMono T]
    {ϕ : Flow T α} {x y : α}
    (hy : y ∈ ω atTop ϕ {x}) : ω atBot ϕ {y} ⊆ ω atTop ϕ {x} := by
  have hA : {y} ⊆ ω atTop ϕ {x} := singleton_subset_iff.mpr hy
  exact omegaLimit_subset_of_subset_omegaLimit
    (fun t ↦ (OrderIso.addLeft t).tendsto_atTop) hA

end Flow
