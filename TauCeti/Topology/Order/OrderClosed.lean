/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Order.Cofinal
import Mathlib.Topology.Order.LiminfLimsup
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds in ordered topological spaces

An estimate proved by a limiting argument typically arrives with an error term attached: one shows
$`v \le K + e i` for every $`i` far enough along a filter, where $`e(i)` vanishes in the limit.  The
result below discharges that error term in one step, turning the eventual approximate bound into
the exact bound $`v \le K`, so that a proof need not repeat the limit argument at each estimate it
establishes.

In a linearly ordered space with closed lower (or upper) rays, clamping a convergent family
$`g \to a` against a family escaping to {name (full := Filter.atBot)}`atBot` via {name}`max` (or to
{name (full := Filter.atTop)}`atTop` via {name}`min`) leaves the limit unchanged, since the escaping
branch is eventually dominated by the convergent one.

The upper closure of a compact set is closed when the order relation is closed.

## Main results

* {forward}`IsCompact.isClosed_upperClosure`: the upper closure of a compact set is closed when the
  order relation is closed.
* {forward}`Filter.Tendsto.le_of_eventually_le_add`: if $`v \le K + e i` eventually along $`l` and
  $`e` tends to $`0` along $`l`, then $`v \le K`.
* {forward}`TauCeti.le_of_forall_pos_le_add_smul`: $`a \le u + \delta \cdot z` for every scalar
  $`\delta > 0` forces $`a \le u`, when scalar multiplication is continuous and $`0` is approached
  from the right.
* {forward}`ContinuousWithinAt.le_of_forall_gt_le`: a lower bound $`X \le g \zeta` holding for every
  $`\zeta > a` passes to $`\zeta = a` when $`g` is continuous from the right at $`a`.
* {forward}`Filter.Tendsto.exists_forall_le_of_le`: a function tending to $`b` along
  {forward_lean (ns := Filter.Tendsto)}`cofinite` that is at least $`b` somewhere attains its
  supremum.
* {forward}`Filter.Tendsto.atBot_max` and {forward}`Filter.Tendsto.max_atBot`: if one branch tends
  to {name (full := Filter.atBot)}`atBot` and the other tends to $`\mathcal{N} a`, their pointwise
  {name}`max` tends to $`\mathcal{N} a` (with dual versions {forward}`Filter.Tendsto.atTop_min` and
  {forward}`Filter.Tendsto.min_atTop`).
* {forward}`MapClusterPt.ge_of_monotone_atTop` and {forward}`MapClusterPt.le_of_monotone_atBot`: a
  monotone family is bounded above by its cluster points at {name (full := Filter.atTop)}`atTop` and
  below by its cluster points at {name (full := Filter.atBot)}`atBot`.
* {forward}`ContinuousAt.mem_interior_strict_epigraph`: above a point where $`g` is continuous, the
  strict epigraph $`\{p \mid g(p_1) < p_2\}` is a neighbourhood.
* {forward}`TauCeti.eq_of_tendsto_section`, {forward}`TauCeti.monotone_of_tendsto_section`:
  uniqueness and monotonicity of an index map matching boundary limits of sections on $`C` along a
  set $`B` meeting $`\operatorname{closure}(C)` to pointwise distinct or strictly monotone boundary
  sections on $`B`.
* {forward}`TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range`: a family whose values are dense in
  a nonempty open interval of a densely ordered space takes a value in it.
* {forward}`TauCeti.not_tendsto_nhds_of_forall_exists_le`: an unbounded-above sequence
  $`\mathbb{N} \to \alpha` converges to no limit in $`\alpha`.
* {forward}`TauCeti.not_tendsto_nhds_of_continuousAt_comp_eq`: a sequence $`\mathbb{N} \to \beta`
  whose image under a continuous map $`\beta \to \alpha` is unbounded above converges to no limit in
  $`\beta`.
* {forward}`TauCeti.isOpen_setOf_mem_Ioo_add`: the window $`\{(a, b) \mid a < b < a + c\}` is open.
* {forward}`TauCeti.inter_closure_subset_setOf_le`: if, inside an open set $`U`, a set $`\Omega` is
  the strict sublevel set $`\{z \mid f(z) < g(z)\}` of two functions continuous on $`U`, then inside
  $`U` the closure of $`\Omega` lies in $`\{z \mid f(z) \le g(z)\}`. This is the local form of
  Mathlib's {name}`closure_lt_subset_le`.
* {forward}`TauCeti.frontier_iInter_lt_subset_iUnion_eq`: the frontier of a finite intersection of
  strict sublevel sets $`\{x \mid f(j, x) < g(j, x)\}` of continuous functions lies in the union of
  the level sets $`\{x \mid f(j, x) = g(j, x)\}`. This is the finite-intersection form of Mathlib's
  {name}`frontier_lt_subset_eq`.
* {forward}`TauCeti.isOpen_lt_add_const`, {forward}`TauCeti.isClosed_le_add_const`: in a linearly
  ordered additive group with an order-closed topology, $`\{p \mid p_1 < p_2 + d\}` is open and
  $`\{p \mid p_1 \le p_2 + d\}` is closed, without continuity of translation.
-/

public section

open Filter Topology

/-- *A bound holding up to a vanishing correction holds outright.*  If $`v \le K + e i` for all $`i`
in some set of the filter {lean}`l`, and {lean}`e` tends to $`0` along {lean}`l`, then $`v \le K`.

No sign condition on {lean}`v`, {lean}`K` or {lean}`e` is required, and addition need only be
continuous in each argument separately. -/
theorem Filter.Tendsto.le_of_eventually_le_add {ι α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIciTopology α] [AddZeroClass α] [SeparatelyContinuousAdd α] {l : Filter ι} [l.NeBot]
    {e : ι → α}
    (he : Tendsto e l (𝓝 0)) {v K : α} (h : ∀ᶠ i in l, v ≤ K + e i) : v ≤ K :=
  ge_of_tendsto (by simpa using he.const_add K) h

/-- A lower bound $`X \le g \zeta` holding for every $`\zeta > a` passes to $`\zeta = a` when
{lean}`g` is continuous from the right at {lean}`a` and {lean}`a` is approached from the right. -/
theorem ContinuousWithinAt.le_of_forall_gt_le {α β : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIciTopology α] [TopologicalSpace β] [Preorder β] {a : β} [(𝓝[>] a).NeBot] {X : α}
    {g : β → α} (hg : ContinuousWithinAt g (Set.Ioi a) a) (h : ∀ ζ, a < ζ → X ≤ g ζ) :
    X ≤ g a :=
  ge_of_tendsto hg (eventually_nhdsWithin_of_forall h)

/-- A function to a linearly ordered topological space that tends to {lean}`b` along
{name}`cofinite` and is at least {lean}`b` somewhere attains its supremum. -/
theorem Filter.Tendsto.exists_forall_le_of_le {α β : Type*} [LinearOrder β] [TopologicalSpace β]
    [ClosedIciTopology β] {v : α → β} {b : β} (hv : Tendsto v cofinite (𝓝 b)) {a : α}
    (ha : b ≤ v a) : ∃ t, ∀ s, v s ≤ v t := by
  by_cases h : ∀ s, v s ≤ v a
  · exact ⟨a, h⟩
  obtain ⟨s₁, hs₁⟩ := not_forall.mp h
  have hfin : {s | v s₁ ≤ v s}.Finite := by
    simpa [eventually_cofinite] using
      hv.eventually (eventually_lt_nhds (ha.trans_lt (not_le.mp hs₁)))
  obtain ⟨t, ht, htmax⟩ := hfin.toFinset.exists_max_image v ⟨s₁, by simp⟩
  refine ⟨t, fun s ↦ ?_⟩
  by_cases hs : v s₁ ≤ v s
  · exact htmax s (by simpa using hs)
  · exact (not_le.mp hs).le.trans (by simpa using ht)

/-- If {lean}`f` tends to {name}`atBot` and {lean}`g` tends to {lean}`𝓝 a`, then
{lean}`fun i ↦ max (f i) (g i)` tends to {lean}`𝓝 a`. -/
@[to_dual /-- If {lean}`f` tends to {name}`atTop` and {lean}`g` tends to {lean}`𝓝 a`, then
{lean}`fun i ↦ min (f i) (g i)` tends to {lean}`𝓝 a`. -/]
theorem Filter.Tendsto.atBot_max {ι β : Type*} [LinearOrder β] [TopologicalSpace β]
    [ClosedIicTopology β] {l : Filter ι} {f g : ι → β} {a : β} (hf : Tendsto f l atBot)
    (hg : Tendsto g l (𝓝 a)) : Tendsto (fun i ↦ max (f i) (g i)) l (𝓝 a) := by
  refine hg.congr' ?_
  by_cases hbot : ∃ b, b < a
  · obtain ⟨b, hba⟩ := hbot
    filter_upwards [hf.eventually_le_atBot b, hg.eventually_const_lt hba] with i hfi hgi
    exact (max_eq_right (hfi.trans hgi.le)).symm
  · filter_upwards [hf.eventually_le_atBot a] with i hfi
    exact (max_eq_right (hfi.trans (not_lt.1 fun hgi ↦ hbot ⟨g i, hgi⟩))).symm

/-- If {lean}`f` tends to {lean}`𝓝 a` and {lean}`g` tends to {name}`atBot`, then
{lean}`fun i ↦ max (f i) (g i)` tends to {lean}`𝓝 a`. -/
@[to_dual /-- If {lean}`f` tends to {lean}`𝓝 a` and {lean}`g` tends to {name}`atTop`, then
{lean}`fun i ↦ min (f i) (g i)` tends to {lean}`𝓝 a`. -/]
theorem Filter.Tendsto.max_atBot {ι β : Type*} [LinearOrder β] [TopologicalSpace β]
    [ClosedIicTopology β] {l : Filter ι} {f g : ι → β} {a : β} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l atBot) : Tendsto (fun i ↦ max (f i) (g i)) l (𝓝 a) := by
  simp_rw [max_comm (f _) (g _)]
  exact hg.atBot_max hf

/-- *A monotone family lies below its cluster points at {name}`atTop`.* If {lean}`f` is monotone and
{lean}`a` is a cluster point of {lean}`f` along {name}`atTop`, then {lean}`f i ≤ a` for every
{lean}`i`. This is
{name (scope := "Mathlib.Topology.Order.MonotoneConvergence")}`Monotone.ge_of_tendsto` for a cluster
point instead of a limit. -/
theorem MapClusterPt.ge_of_monotone_atTop {ι α : Type*} [Preorder ι] [TopologicalSpace α]
    [Preorder α] [ClosedIciTopology α] {f : ι → α} {a : α} (ha : MapClusterPt a atTop f)
    (hf : Monotone f) (i : ι) : f i ≤ a :=
  isClosed_Ici.mem_of_mapClusterPt ha <| (eventually_ge_atTop i).mono fun _ hj ↦ hf hj

/-- *A monotone family lies above its cluster points at {name}`atBot`.* If {lean}`f` is monotone and
{lean}`a` is a cluster point of {lean}`f` along {name}`atBot`, then {lean}`a ≤ f i` for every
{lean}`i`. This is
{name (scope := "Mathlib.Topology.Order.MonotoneConvergence")}`Monotone.le_of_tendsto` for a cluster
point instead of a limit. -/
theorem MapClusterPt.le_of_monotone_atBot {ι α : Type*} [Preorder ι] [TopologicalSpace α]
    [Preorder α] [ClosedIicTopology α] {f : ι → α} {a : α} (ha : MapClusterPt a atBot f)
    (hf : Monotone f) (i : ι) : a ≤ f i :=
  isClosed_Iic.mem_of_mapClusterPt ha <| (eventually_le_atBot i).mono fun _ hj ↦ hf hj

/-- *The strict epigraph is open above a point of continuity.* If {lean}`g` is continuous at
{lean}`x₀` and {lean}`g x₀ < t`, then $`(x_0, t)` is an interior point of the strict epigraph
$`\{p \mid g(p_1) < p_2\}`. -/
theorem ContinuousAt.mem_interior_strict_epigraph {X α : Type*} [TopologicalSpace X]
    [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α] {g : X → α} {x₀ : X}
    (hg : ContinuousAt g x₀) {t : α} (ht : g x₀ < t) :
    (x₀, t) ∈ interior {p : X × α | g p.1 < p.2} :=
  mem_interior_iff_mem_nhds.2 <|
    (hg.comp continuousAt_fst).eventually_lt continuousAt_snd ht

namespace TauCeti

section BoundarySection

variable {X α ι κ : Type*} [TopologicalSpace X] [TopologicalSpace α]
  {C B : Set X} {θ : ι → C → α} {η : κ → B → α} {σ σ' : ι → κ}

/-- Over a boundary set {lean}`B` meeting {lean}`closure C` on which the sections {lean}`η` are
pointwise distinct, at most one index map {lean}`σ` can match the limits of {lean}`θ` along
{lean}`C` to {lean}`η`. -/
theorem eq_of_tendsto_section [T2Space α] (hBC : (B ∩ closure C).Nonempty)
    (hη : ∀ x : B, Function.Injective fun l ↦ η l x)
    (hσ : ∀ i (x : B), Tendsto (θ i) (comap Subtype.val (𝓝 x.val)) (𝓝 (η (σ i) x)))
    (hσ' : ∀ i (x : B), Tendsto (θ i) (comap Subtype.val (𝓝 x.val)) (𝓝 (η (σ' i) x))) :
    σ = σ' := by
  obtain ⟨x₀, hx₀B, hx₀C⟩ := hBC
  have : (comap (Subtype.val : C → X) (𝓝 x₀)).NeBot :=
    mem_closure_iff_comap_neBot.mp hx₀C
  funext i
  exact hη ⟨x₀, hx₀B⟩ (tendsto_nhds_unique (hσ i ⟨x₀, hx₀B⟩) (hσ' i ⟨x₀, hx₀B⟩))

/-- If pointwise monotone sections {lean}`θ` on {lean}`C` converge along {lean}`C` at a set
{lean}`B` meeting {lean}`closure C` to pointwise strictly monotone sections {lean}`η` on {lean}`B`,
the matching index map {lean}`σ` is monotone. -/
theorem monotone_of_tendsto_section [Preorder ι] [LinearOrder κ] [Preorder α]
    [OrderClosedTopology α] (hBC : (B ∩ closure C).Nonempty)
    (hθ : ∀ y : C, Monotone fun i ↦ θ i y) (hη : ∀ x : B, StrictMono fun l ↦ η l x)
    (hlim : ∀ i (x : B), Tendsto (θ i) (comap Subtype.val (𝓝 x.val)) (𝓝 (η (σ i) x))) :
    Monotone σ := by
  obtain ⟨x₀, hx₀B, hx₀C⟩ := hBC
  have : (comap (Subtype.val : C → X) (𝓝 x₀)).NeBot :=
    mem_closure_iff_comap_neBot.mp hx₀C
  intro i j hij
  exact (hη ⟨x₀, hx₀B⟩).le_iff_le.mp <|
    le_of_tendsto_of_tendsto (hlim i ⟨x₀, hx₀B⟩) (hlim j ⟨x₀, hx₀B⟩)
      (Eventually.of_forall fun y ↦ hθ y hij)

end BoundarySection

/-- *The archimedean form of closedness.* If scalar multiplication is continuous and the scalar $`0`
is approached from the right, then $`a \le u + \delta \cdot z` for every scalar $`\delta > 0` forces
$`a \le u`. -/
theorem le_of_forall_pos_le_add_smul {𝕜 E : Type*} [Zero 𝕜] [Preorder 𝕜] [TopologicalSpace 𝕜]
    [(𝓝[>] (0 : 𝕜)).NeBot] [AddZeroClass E] [SMulWithZero 𝕜 E] [TopologicalSpace E]
    [SeparatelyContinuousAdd E] [ContinuousSMul 𝕜 E] [Preorder E] [ClosedIciTopology E]
    {a u z : E} (h : ∀ δ : 𝕜, 0 < δ → a ≤ u + δ • z) : a ≤ u := by
  have he : Tendsto (fun δ : 𝕜 ↦ δ • z) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun δ : 𝕜 ↦ δ • z := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact he.le_of_eventually_le_add (eventually_nhdsWithin_of_forall h)

/-- A family whose values are dense in a nonempty open interval of a densely ordered space takes a
value in that interval. -/
theorem exists_mem_Ioo_of_Ioo_subset_closure_range {α ι : Type*} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderClosedTopology α] {c : ι → α} {a b : α} (hab : a < b)
    (h : Set.Ioo a b ⊆ closure (Set.range c)) : ∃ i, c i ∈ Set.Ioo a b := by
  obtain ⟨y, hy⟩ := Set.nonempty_Ioo.2 hab
  obtain ⟨_, hy', i, rfl⟩ := mem_closure_iff.1 (h hy) _ isOpen_Ioo hy
  exact ⟨i, hy'⟩

/-- An unbounded-above sequence $`\mathbb{N} \to \alpha` converges to no limit in {lean}`α`. -/
theorem not_tendsto_nhds_of_forall_exists_le {α : Type*} [LinearOrder α] [NoMaxOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] {u : ℕ → α}
    (hu : ∀ B : α, ∃ n : ℕ, B ≤ u n) (a : α) : ¬ Tendsto u atTop (𝓝 a) := by
  intro h
  have hc : IsCofinal (Set.range u) := fun B ↦ by
    obtain ⟨n, hn⟩ := hu B
    exact ⟨u n, ⟨n, rfl⟩, hn⟩
  exact hc.not_bddAbove h.bddAbove_range

/-- If $`g : \beta \to \alpha` is continuous at {lean}`b` and {lean}`∀ n, g (v n) = u n` is
unbounded above in {lean}`α`, then {lean}`v` converges to no limit {lean}`b` in {lean}`β`. -/
theorem not_tendsto_nhds_of_continuousAt_comp_eq {α β : Type*}
    [LinearOrder α] [NoMaxOrder α] [TopologicalSpace α] [ClosedIciTopology α]
    [TopologicalSpace β] {g : β → α} {b : β} (hg : ContinuousAt g b) {v : ℕ → β} {u : ℕ → α}
    (huv : ∀ n, g (v n) = u n) (hu : ∀ B : α, ∃ n : ℕ, B ≤ u n) :
    ¬ Tendsto v atTop (𝓝 b) :=
  fun h ↦ not_tendsto_nhds_of_forall_exists_le hu (g b) ((hg.tendsto.comp h).congr huv)

/-- The window $`\{(a, b) \mid a < b < a + c\}` of pairs whose second entry lies in the open
interval of length {lean}`c` above the first is open. -/
theorem isOpen_setOf_mem_Ioo_add {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [Add α] [ContinuousAdd α] (c : α) :
    IsOpen {p : α × α | p.2 ∈ Set.Ioo p.1 (p.1 + c)} :=
  (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))

/-- If {lean}`Ω` agrees with {lean}`{z | f z < g z}` on an open set {lean}`U` where {lean}`f` and
{lean}`g` are continuous, then the points of {lean}`U` in the closure of {lean}`Ω` satisfy
$`f z \le g z`. This is the local form of Mathlib's {name}`closure_lt_subset_le`, as used for a
domain described near a boundary point by a defining inequality. -/
theorem inter_closure_subset_setOf_le {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [Preorder α] [OrderClosedTopology α] {U Ω : Set X} {f g : X → α} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hΩ : U ∩ Ω = U ∩ {z | f z < g z}) :
    U ∩ closure Ω ⊆ {z | f z ≤ g z} := fun y hy => by
  have hcl : y ∈ closure (U ∩ {z | f z < g z}) := hΩ ▸ hU.inter_closure hy
  exact ((hf y hy.1).mono Set.inter_subset_left).closure_le hcl
    ((hg y hy.1).mono Set.inter_subset_left) fun z hz => le_of_lt hz.2

/-- The frontier of a finite intersection of strict sublevel sets $`\{x \mid f(j, x) < g(j, x)\}` of
continuous functions lies in the union of the level sets $`\{x \mid f(j, x) = g(j, x)\}`. This is
the finite-intersection form of Mathlib's {name}`frontier_lt_subset_eq`. -/
theorem frontier_iInter_lt_subset_iUnion_eq {X α ι : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [Finite ι] {f g : ι → X → α}
    (hf : ∀ j, Continuous (f j)) (hg : ∀ j, Continuous (g j)) :
    frontier (⋂ j, {x | f j x < g j x}) ⊆ ⋃ j, {x | f j x = g j x} := by
  intro x hx
  rw [(isOpen_iInter_of_finite fun j ↦ isOpen_lt (hf j) (hg j)).frontier_eq] at hx
  have hle (j : ι) : f j x ≤ g j x :=
    closure_lt_subset_le (hf j) (hg j) (closure_mono (Set.iInter_subset _ j) hx.1)
  have hn : ¬ ∀ j, f j x < g j x := fun h ↦ hx.2 (Set.mem_iInter.2 h)
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  exact Set.mem_iUnion.2 ⟨j, (hle j).antisymm hj⟩

section OrderedAddGroup

variable {α : Type*} [AddGroup α] [LinearOrder α] [AddRightStrictMono α] [TopologicalSpace α]
  [OrderClosedTopology α]

/-- In a linearly ordered additive group with an order-closed topology, $`a < b + d` is an open
condition on $`(a, b)`. Translation by {lean}`d` need not be continuous, so this is not a case of
Mathlib's {name}`isOpen_lt`. -/
theorem isOpen_lt_add_const (d : α) : IsOpen {p : α × α | p.1 < p.2 + d} := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  by_cases hm : ∃ m, p.1 < m ∧ m < p.2 + d
  · obtain ⟨m, hm₁, hm₂⟩ := hm
    filter_upwards [prod_mem_nhds (Iio_mem_nhds hm₁) (Ioi_mem_nhds (sub_lt_iff_lt_add.2 hm₂))]
      with q ⟨hq₁, hq₂⟩
    exact lt_trans hq₁ (sub_lt_iff_lt_add.1 hq₂)
  · filter_upwards [prod_mem_nhds (Iio_mem_nhds hp) (Ioi_mem_nhds (sub_lt_iff_lt_add.2 hp))]
      with q ⟨hq₁, hq₂⟩
    exact (not_lt.1 fun h ↦ hm ⟨q.1, h, hq₁⟩).trans_lt (sub_lt_iff_lt_add.1 hq₂)

/-- In a linearly ordered additive group with an order-closed topology, $`a \le b + d` is a closed
condition on $`(a, b)`, even when translation by {lean}`d` is not continuous. -/
theorem isClosed_le_add_const (d : α) : IsClosed {p : α × α | p.1 ≤ p.2 + d} := by
  have hcompl : {p : α × α | p.1 ≤ p.2 + d}ᶜ = Prod.swap ⁻¹' {p | p.1 < p.2 + -d} := by
    ext p
    exact not_le.trans lt_add_neg_iff_add_lt.symm
  rw [← isOpen_compl_iff, hcompl]
  exact (isOpen_lt_add_const (-d)).preimage continuous_swap

end OrderedAddGroup

end TauCeti

/-- The upper closure of a compact set is closed in a space with closed order relation. -/
theorem IsCompact.isClosed_upperClosure {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] {K : Set α} (hK : IsCompact K) :
    IsClosed (upperClosure K : Set α) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : IsClosed {p : K × α | (p.1 : α) ≤ p.2} :=
    isClosed_le (continuous_subtypeVal.comp continuous_fst) continuous_snd
  have heq : Prod.snd '' {p : K × α | (p.1 : α) ≤ p.2} =
      (upperClosure K : Set α) := by
    ext y
    constructor
    · rintro ⟨⟨x, z⟩, hxz, rfl⟩
      exact mem_upperClosure.mpr ⟨x, x.property, hxz⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := mem_upperClosure.mp hy
      exact ⟨(⟨x, hx⟩, y), hxy, rfl⟩
  exact heq ▸ isClosedMap_snd_of_compactSpace _ hc
