/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Separation.Regular
public import TauCeti.Topology.Sets.KuratowskiLimit
import TauCeti.Logic.Function.Extend
import TauCeti.Order.Filter.Cofinite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Outer and inner limits of families of sets

For a family of sets {forward_lean (ns := TauCeti)}`(C : ι → Set X)` in a topological space, indexed
along a filter $`l`, the _outer limit_ is the set of points every neighbourhood of which frequently
meets $`C(i)` along $`l`, and the _inner limit_ is the set of points every neighbourhood of which
eventually meets $`C(i)`. For a sequence {forward_lean (ns := TauCeti)}`(C : ℕ → Set X)` along
{name (full := Filter.atTop)}`atTop` these are the points every neighbourhood of which meets $`C(n)`
for infinitely many $`n`, respectively for all large $`n`. The family converges to $`D` in the
Painlevé–Kuratowski sense, {forward}`TauCeti.IsKuratowskiLimit` of $`l`, $`C`, $`D`, exactly when
the outer limit lies in $`D` and $`D` in the inner limit
({forward}`TauCeti.isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit`); since along a
nontrivial filter the inner limit lies in the outer limit, both limits are then $`D`.

This is the convergence of sets under which variational analysis takes its limits: epigraphs of
functions (epi-convergence), graphs of set-valued maps such as subdifferentials (graphical
convergence), and regular normals (limiting normal cones) are all compared through outer and inner
limits. The limits are defined through neighbourhoods, so that they make sense in every topological
space; in a space where the neighbourhoods of the point are countably generated they are described
by sequences, which is the form in which Rockafellar and Wets define them in $`\mathbb{R}^n`.

Mathlib's ω-limit $`\operatorname{omegaLimit}(l, \phi, s)` of a family of maps is the outer limit of
the images $`\phi i '' s` (compare
{name (scope := "Mathlib.Dynamics.OmegaLimit")}`mem_omegaLimit_iff_frequently₂`); here the sets
$`C(i)` are arbitrary, possibly empty, and need not be images of one set.

## Main definitions

* {forward}`TauCeti.outerLimit` and {forward}`TauCeti.innerLimit` of $`l` and $`C`: the outer
  and inner limits of $`C` along $`l`.

## Main results

* {forward}`TauCeti.outerLimit_eq_iInter_closure_iUnion`,
  {forward}`TauCeti.outerLimit_atTop_eq_iInter_closure_iUnion`: the outer limit is
  $`\bigcap_{s \in l} \operatorname{closure}\left(\bigcup_{i \in s} C(i)\right)`, and along
  {name (full := Filter.atTop)}`atTop` it is
  $`\bigcap_{N} \operatorname{closure}\left(\bigcup_{n \ge N} C(n)\right)`.
* {forward}`TauCeti.isClosed_outerLimit`, {forward}`TauCeti.isClosed_innerLimit`: both limits are
  closed.
* {forward}`TauCeti.innerLimit_subset_outerLimit`: along a nontrivial filter the inner limit lies in
  the outer limit.
* {forward}`TauCeti.outerLimit_closure`, {forward}`TauCeti.innerLimit_closure`: neither limit
  changes when every $`C(i)` is replaced by its closure.
* {forward}`TauCeti.mem_outerLimit_iff_exists_seq`,
  {forward}`TauCeti.mem_innerLimit_iff_exists_seq`: when the neighbourhood filter of $`x` is
  countably generated, $`x` is in the outer limit of a sequence exactly when it is the limit of
  points $`u(k) \in C(\varphi(k))` along a strictly increasing $`\varphi`, and in the inner limit
  exactly when it is the limit of points $`u n \in C n` for all large $`n`.
* {forward}`TauCeti.continuousOn_of_tendsto_on_innerLimit` gives continuity of the limit of a
  sequence of maps on varying domains when their values converge along all converging choices of
  points.
* {forward}`TauCeti.isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit`,
  {forward}`TauCeti.IsKuratowskiLimit.outerLimit_eq`,
  {forward}`TauCeti.IsKuratowskiLimit.innerLimit_eq`: a family converges to $`D` in the sense of
  Kuratowski exactly when its outer limit lies in $`D` and $`D` in its inner limit, and then, along
  a nontrivial filter, both limits equal $`D`.
* {forward}`Monotone.isKuratowskiLimit_closure_iUnion`,
  {forward}`Antitone.isKuratowskiLimit_iInter_closure`: an increasing family of sets indexed by a
  preorder converges along {name (full := Filter.atTop)}`atTop` to the closure of its union, and a
  decreasing one to the intersection of the closures.

Closedness and uniqueness of the limit, its stability under subsequences, and the compactness
of the convergence in second-countable spaces are proved for {name}`TauCeti.IsKuratowskiLimit` in
{module}`TauCeti.Topology.Sets.KuratowskiLimit`.

## References

* R. T. Rockafellar and R. J.-B. Wets, _Variational Analysis_, Grundlehren 317, Springer, 1998,
  Chapter 4: Definition 4.1 (p. 109), Exercise 4.3 (p. 111) and Proposition 4.4 (p. 111).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X ι κ : Type*} [TopologicalSpace X] {l : Filter ι} {C C' : ι → Set X} {D : Set X}
  {x : X}

/-- The _outer limit_ of a family of sets along a filter {lean}`l`: the points every neighbourhood
of which frequently meets $`C(i)` along {lean}`l`. -/
def outerLimit (l : Filter ι) (C : ι → Set X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ᶠ i in l, (C i ∩ U).Nonempty}

/-- The _inner limit_ of a family of sets along a filter {lean}`l`: the points every neighbourhood
of which eventually meets $`C(i)` along {lean}`l`. -/
def innerLimit (l : Filter ι) (C : ι → Set X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∀ᶠ i in l, (C i ∩ U).Nonempty}

theorem mem_outerLimit_iff : x ∈ outerLimit l C ↔ ∀ U ∈ 𝓝 x, ∃ᶠ i in l, (C i ∩ U).Nonempty :=
  Iff.rfl

theorem mem_innerLimit_iff : x ∈ innerLimit l C ↔ ∀ U ∈ 𝓝 x, ∀ᶠ i in l, (C i ∩ U).Nonempty :=
  Iff.rfl

/-- Membership in the outer limit may be tested on any basis of the neighbourhood filter. -/
theorem _root_.Filter.HasBasis.mem_outerLimit_iff {ι' : Sort*} {p : ι' → Prop} {s : ι' → Set X}
    (h : (𝓝 x).HasBasis p s) :
    x ∈ outerLimit l C ↔ ∀ j, p j → ∃ᶠ i in l, (C i ∩ s j).Nonempty := by
  refine ⟨fun hx j hj => hx _ (h.mem_of_mem hj), fun hx U hU => ?_⟩
  obtain ⟨j, hj, hjU⟩ := h.mem_iff.1 hU
  exact (hx j hj).mono fun _ hi => hi.mono (inter_subset_inter_right _ hjU)

/-- Membership in the inner limit may be tested on any basis of the neighbourhood filter. -/
theorem _root_.Filter.HasBasis.mem_innerLimit_iff {ι' : Sort*} {p : ι' → Prop} {s : ι' → Set X}
    (h : (𝓝 x).HasBasis p s) :
    x ∈ innerLimit l C ↔ ∀ j, p j → ∀ᶠ i in l, (C i ∩ s j).Nonempty := by
  refine ⟨fun hx j hj => hx _ (h.mem_of_mem hj), fun hx U hU => ?_⟩
  obtain ⟨j, hj, hjU⟩ := h.mem_iff.1 hU
  exact (hx j hj).mono fun _ hi => hi.mono (inter_subset_inter_right _ hjU)

/-- Given a basis {lean}`s` of the filter {lean}`l`, the outer limit of {lean}`C` along {lean}`l` is
the intersection over the basis sets $`s(j)` of the closures of $`\bigcup i \in s j, C i`. -/
theorem _root_.Filter.HasBasis.outerLimit_eq_iInter_closure_iUnion {ι' : Sort*} {p : ι' → Prop}
    {s : ι' → Set ι} (hl : l.HasBasis p s) (C : ι → Set X) :
    outerLimit l C = ⋂ (j) (_ : p j), closure (⋃ i ∈ s j, C i) := by
  ext x
  simp only [mem_outerLimit_iff, hl.frequently_iff, mem_iInter, mem_closure_iff_nhds,
    inter_iUnion₂, nonempty_iUnion, inter_comm _ (C _), exists_prop]
  exact ⟨fun h j hj U hU => h U hU j hj, fun h U hU j hj => h j hj U hU⟩

/-- The outer limit of {lean}`C` along {lean}`l` is the intersection over $`s \in l` of the closures
of $`\bigcup i \in s, C i`. -/
theorem outerLimit_eq_iInter_closure_iUnion (l : Filter ι) (C : ι → Set X) :
    outerLimit l C = ⋂ s ∈ l, closure (⋃ i ∈ s, C i) :=
  l.basis_sets.outerLimit_eq_iInter_closure_iUnion C

/-- The outer limit of {lean}`C` along {name}`atTop` is the intersection over $`N` of the closures
of the tails $`\bigcup n \ge N, C n`. -/
theorem outerLimit_atTop_eq_iInter_closure_iUnion [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (C : ι → Set X) : outerLimit atTop C = ⋂ N, closure (⋃ n ≥ N, C n) := by
  simp only [atTop_basis.outerLimit_eq_iInter_closure_iUnion, mem_Ici, iInter_true, ge_iff_le]

/-- The outer limit of any family of sets is closed. -/
theorem isClosed_outerLimit (l : Filter ι) (C : ι → Set X) : IsClosed (outerLimit l C) := by
  rw [outerLimit_eq_iInter_closure_iUnion]
  exact isClosed_biInter fun _ _ => isClosed_closure

/-- The inner limit of any family of sets is closed. -/
theorem isClosed_innerLimit (l : Filter ι) (C : ι → Set X) : IsClosed (innerLimit l C) := by
  refine isClosed_of_closure_subset fun x hx U hU => ?_
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx V hVo hxV
  exact (hy V (hVo.mem_nhds hyV)).mono fun _ hi => hi.mono (inter_subset_inter_right _ hVU)

/-- Along a nontrivial filter, the inner limit is contained in the outer limit. -/
theorem innerLimit_subset_outerLimit [l.NeBot] (C : ι → Set X) :
    innerLimit l C ⊆ outerLimit l C :=
  fun _ hx U hU => (hx U hU).frequently

theorem outerLimit_mono (h : ∀ i, C i ⊆ C' i) : outerLimit l C ⊆ outerLimit l C' :=
  fun _ hx U hU => (hx U hU).mono fun i hi => hi.mono (inter_subset_inter_left _ (h i))

theorem innerLimit_mono (h : ∀ i, C i ⊆ C' i) : innerLimit l C ⊆ innerLimit l C' :=
  fun _ hx U hU => (hx U hU).mono fun i hi => hi.mono (inter_subset_inter_left _ (h i))

/-- The outer limit does not change when every set is replaced by its closure. -/
@[simp]
theorem outerLimit_closure (l : Filter ι) (C : ι → Set X) :
    outerLimit l (fun i => closure (C i)) = outerLimit l C := by
  ext x
  simp only [(nhds_basis_opens x).mem_outerLimit_iff, and_imp]
  exact forall₂_congr fun U _ => forall_congr' fun hU => by
    simp only [closure_inter_open_nonempty_iff hU]

/-- The inner limit does not change when every set is replaced by its closure. -/
@[simp]
theorem innerLimit_closure (l : Filter ι) (C : ι → Set X) :
    innerLimit l (fun i => closure (C i)) = innerLimit l C := by
  ext x
  simp only [(nhds_basis_opens x).mem_innerLimit_iff, and_imp]
  exact forall₂_congr fun U _ => forall_congr' fun hU => by
    simp only [closure_inter_open_nonempty_iff hU]

/-- Reindexing along a map tending to the filter, in particular passing to a subsequence, can only
shrink the outer limit. -/
theorem outerLimit_comp_subset (C : ι → Set X) {l' : Filter κ} {φ : κ → ι}
    (hφ : Tendsto φ l' l) : outerLimit l' (C ∘ φ) ⊆ outerLimit l C :=
  fun _ hx U hU => hφ.frequently (hx U hU)

/-- Reindexing along a map tending to the filter, in particular passing to a subsequence, can only
enlarge the inner limit. -/
theorem innerLimit_subset_innerLimit_comp (C : ι → Set X) {l' : Filter κ} {φ : κ → ι}
    (hφ : Tendsto φ l' l) : innerLimit l C ⊆ innerLimit l' (C ∘ φ) :=
  fun _ hx U hU => hφ.eventually (hx U hU)

/-! ### Sequential description -/

/-- The limit along {lean}`l` of points $`u i \in C i`, for $`i` eventually in {lean}`l`, is in the
inner limit of {lean}`C`. -/
theorem mem_innerLimit_of_tendsto {u : ι → X} (hu : ∀ᶠ i in l, u i ∈ C i)
    (hux : Tendsto u l (𝓝 x)) : x ∈ innerLimit l C :=
  fun _ hU => (hu.and (hux hU)).mono fun i hi => ⟨u i, hi⟩

/-- The limit along a nontrivial filter {lean}`l'` of points $`u(k) \in C(\varphi(k))`, for $`k`
eventually in {lean}`l'`, along a reindexing {lean}`φ` tending to {lean}`l` is in the outer limit of
{lean}`C` along {lean}`l`. -/
theorem mem_outerLimit_of_tendsto {l' : Filter κ} [l'.NeBot] {φ : κ → ι} (hφ : Tendsto φ l' l)
    {u : κ → X} (hu : ∀ᶠ k in l', u k ∈ C (φ k)) (hux : Tendsto u l' (𝓝 x)) :
    x ∈ outerLimit l C :=
  outerLimit_comp_subset C hφ <|
    innerLimit_subset_outerLimit _ (mem_innerLimit_of_tendsto (C := C ∘ φ) hu hux)

/-- *Sequential description of the outer limit.* When the neighbourhood filter of {lean}`x` is
countably generated, {lean}`x` is in the outer limit of a sequence {lean}`C` exactly when it is the
limit of points $`u(k) \in C(\varphi(k))` along a strictly increasing $`\varphi`. -/
theorem mem_outerLimit_iff_exists_seq {C : ℕ → Set X} [(𝓝 x).IsCountablyGenerated] :
    x ∈ outerLimit atTop C ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ u : ℕ → X, (∀ k, u k ∈ C (φ k)) ∧ Tendsto u atTop (𝓝 x) := by
  refine ⟨fun hx => ?_, fun ⟨φ, hφ, u, hu, hux⟩ =>
    mem_outerLimit_of_tendsto hφ.tendsto_atTop (.of_forall hu) hux⟩
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨φ, hφ, hφU⟩ := extraction_forall_of_frequently fun k => hx (U k) (hU.mem k)
  choose u hu using hφU
  exact ⟨φ, hφ, u, fun k => (hu k).1, hU.tendsto fun k => (hu k).2⟩

/-- *Sequential description of the inner limit.* When the neighbourhood filter of {lean}`x` is
countably generated, {lean}`x` is in the inner limit of a sequence {lean}`C` exactly when it is the
limit of points $`u n \in C n` for all large $`n`. -/
theorem mem_innerLimit_iff_exists_seq {C : ℕ → Set X} [(𝓝 x).IsCountablyGenerated] :
    x ∈ innerLimit atTop C ↔
      ∃ u : ℕ → X, (∀ᶠ n in atTop, u n ∈ C n) ∧ Tendsto u atTop (𝓝 x) := by
  refine ⟨fun hx => ?_, fun ⟨u, hu, hux⟩ => mem_innerLimit_of_tendsto hu hux⟩
  classical
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  have hev (k : ℕ) : ∀ᶠ n in atTop, (C n ∩ U k).Nonempty := hx _ (hU.mem k)
  -- As in `LowerHemicontinuousAt.exists_seq_tendsto`: `m n` is the largest `k ≤ n` for which
  -- `C n` meets `U k`, and `u n` is a point of `C n ∩ U (m n)`; then `m n → ∞`, so `u n → x`.
  let m : ℕ → ℕ := fun n => Nat.findGreatest (fun k => (C n ∩ U k).Nonempty) n
  have hm {n k : ℕ} (hkn : k ≤ n) (hk : (C n ∩ U k).Nonempty) : (C n ∩ U (m n)).Nonempty :=
    Nat.findGreatest_spec (P := fun k => (C n ∩ U k).Nonempty) hkn hk
  let u : ℕ → X := fun n => if h : (C n ∩ U (m n)).Nonempty then h.some else x
  have hu {n : ℕ} (h : (C n ∩ U (m n)).Nonempty) : u n ∈ C n ∩ U (m n) := by
    simpa only [u, dite_eq_left h] using h.some_mem
  refine ⟨u, (hev 0).mono fun n hn => (hu (hm n.zero_le hn)).1,
    hU.toHasBasis.tendsto_right_iff.2 fun k _ => ?_⟩
  filter_upwards [hev k, eventually_ge_atTop k] with n hk hkn
  exact hU.antitone (Nat.le_findGreatest hkn hk) (hu (hm hkn hk)).2

/-! ### Limits of maps on varying domains -/

section Mapping

variable {Y : Type*} [TopologicalSpace Y] {A : ℕ → Set X} {g : ℕ → X → Y}

/-- For nonempty sets, a point of the inner limit can be approximated by a sequence belonging
to the sets at every index, including the initial terms. -/
theorem exists_seq_of_mem_innerLimit [(𝓝 x).IsCountablyGenerated]
    (hne : ∀ n, (A n).Nonempty) (hx : x ∈ innerLimit atTop A) :
    ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x) := by
  classical
  obtain ⟨u, hu, hux⟩ := mem_innerLimit_iff_exists_seq.1 hx
  refine ⟨fun n ↦ if u n ∈ A n then u n else (hne n).some, fun n ↦ ?_, hux.congr' ?_⟩
  · dsimp only
    split
    · assumption
    · exact (hne n).some_mem
  · filter_upwards [hu] with n hn using (ite_eq_left hn).symm

/-- Suppose every sequence of points in the varying domains converging to {lean}`x` has images
converging to {lean}`y`. If {lean}`x` is in the inner limit of the domains and in the outer limit of
the preimages of a closed set, then {lean}`y` belongs to that closed set. -/
theorem mem_of_mem_outerLimit_inter_preimage [(𝓝 x).IsCountablyGenerated]
    (hne : ∀ n, (A n).Nonempty) (hx : x ∈ innerLimit atTop A) {y : Y}
    (hg : ∀ u : ℕ → X, (∀ n, u n ∈ A n) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n ↦ g n (u n)) atTop (𝓝 y))
    {B : Set Y} (hB : IsClosed B)
    (h : x ∈ outerLimit atTop (fun n ↦ A n ∩ g n ⁻¹' B)) : y ∈ B := by
  obtain ⟨φ, hφ, u, hu, hux⟩ := mem_outerLimit_iff_exists_seq.1 h
  -- Fill the gaps between the selected indices with an approximating sequence from the domains.
  obtain ⟨v, hv, hvx⟩ := exists_seq_of_mem_innerLimit hne hx
  have hw := Function.extend_mem φ (fun k ↦ (hu k).1) hv
  have hwx : Tendsto (Function.extend φ u v) atTop (𝓝 x) := by
    rw [← Nat.cofinite_eq_atTop] at hux hvx ⊢
    exact hux.extend_cofinite_of_tendsto φ hvx
  refine hB.mem_of_tendsto ((hg _ hw hwx).comp hφ.tendsto_atTop) (.of_forall fun k ↦ ?_)
  rw [Function.comp_apply, hφ.injective.extend_apply]
  exact (hu k).2

/-- A sequential limit of maps on varying domains is continuous on any part of the inner
limit where the convergence holds along every convergent choice of points. -/
theorem continuousOn_of_tendsto_on_innerLimit [FirstCountableTopology X] [RegularSpace Y]
    (hne : ∀ n, (A n).Nonempty) (hD : D ⊆ innerLimit atTop A) {f : X → Y}
    (hg : ∀ x ∈ D, ∀ u : ℕ → X, (∀ n, u n ∈ A n) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n ↦ g n (u n)) atTop (𝓝 (f x))) :
    ContinuousOn f D := by
  intro x hx
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun B hB ↦ ?_
  -- Outside B, approximating sequences eventually miss its interior.
  let C := fun n ↦ A n ∩ g n ⁻¹' (interior B)ᶜ
  have hmiss : x ∉ outerLimit atTop C := fun h ↦
    mem_of_mem_outerLimit_inter_preimage hne (hD hx) (hg x hx)
      isOpen_interior.isClosed_compl h (mem_interior_iff_mem_nhds.2 hB.1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((isClosed_outerLimit atTop C).isOpen_compl.mem_nhds hmiss), self_mem_nhdsWithin] with z hz hzD
  by_contra hzB
  obtain ⟨u, hu, huz⟩ := exists_seq_of_mem_innerLimit hne (hD hzD)
  have hout := (hg z hzD u hu huz).eventually (hB.2.isOpen_compl.eventually_mem hzB)
  exact hz (innerLimit_subset_outerLimit C (mem_innerLimit_of_tendsto
    (hout.mono fun n hn ↦ ⟨hu n, fun h ↦ hn (interior_subset h)⟩) huz))

end Mapping

/-! ### Kuratowski convergence through outer and inner limits -/

/-- Along a nontrivial filter, a Kuratowski limit of a family of sets is its outer limit. -/
theorem IsKuratowskiLimit.outerLimit_eq [l.NeBot] (h : IsKuratowskiLimit l C D) :
    outerLimit l C = D :=
  (Set.ext fun _ => h.mem_iff_frequently).symm

/-- Along a nontrivial filter, a Kuratowski limit of a family of sets is its inner limit. -/
theorem IsKuratowskiLimit.innerLimit_eq [l.NeBot] (h : IsKuratowskiLimit l C D) :
    innerLimit l C = D :=
  (Set.ext fun _ => h.mem_iff_eventually).symm

/-- A family of sets converges to {lean}`D` in the sense of Kuratowski exactly when its outer limit
is contained in {lean}`D` and {lean}`D` in its inner limit. -/
theorem isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit :
    IsKuratowskiLimit l C D ↔ outerLimit l C ⊆ D ∧ D ⊆ innerLimit l C := by
  refine ⟨fun h => ⟨fun x hx => ?_, fun x hx => h.eventually_inter_nonempty x hx⟩,
    fun ⟨hout, hin⟩ => ⟨fun x hx => hin hx, fun x hx => ?_⟩⟩
  · by_contra hxD
    obtain ⟨U, hU, hCU⟩ := h.exists_mem_nhds_eventually_disjoint x hxD
    obtain ⟨i, hi, hi'⟩ := ((hx U hU).and_eventually hCU).exists
    exact hi.ne_empty (disjoint_iff_inter_eq_empty.1 hi')
  obtain ⟨U, hU, hCU⟩ : ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ¬(C i ∩ U).Nonempty := by
    simpa only [mem_outerLimit_iff, not_forall, not_frequently, exists_prop] using
      mt (@hout x) hx
  exact ⟨U, hU, hCU.mono fun _ hi => disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hi)⟩

/-- Along a nontrivial filter, a family of sets converges to {lean}`D` exactly when its outer and
inner limits are both {lean}`D`. -/
theorem isKuratowskiLimit_iff_outerLimit_eq_and_innerLimit_eq [l.NeBot] :
    IsKuratowskiLimit l C D ↔ outerLimit l C = D ∧ innerLimit l C = D :=
  ⟨fun h => ⟨h.outerLimit_eq, h.innerLimit_eq⟩, fun h =>
    isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit.2
      ⟨h.1.subset, h.2.symm.subset⟩⟩

/-- A family of sets converges to its inner limit exactly when its outer limit is contained in its
inner limit. -/
theorem isKuratowskiLimit_innerLimit_iff :
    IsKuratowskiLimit l C (innerLimit l C) ↔ outerLimit l C ⊆ innerLimit l C := by
  simp only [isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit, subset_rfl, and_true]

/-- Kuratowski convergence of a family of sets does not change when every set is replaced by its
closure. -/
@[simp]
theorem isKuratowskiLimit_closure_iff :
    IsKuratowskiLimit l (fun i => closure (C i)) D ↔ IsKuratowskiLimit l C D := by
  simp only [isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit, outerLimit_closure,
    innerLimit_closure]

/-- Along a nontrivial filter, the outer limit of a constant family is the closure of its
value. -/
@[simp]
theorem outerLimit_const [l.NeBot] (s : Set X) : outerLimit l (fun _ => s) = closure s :=
  (isKuratowskiLimit_const l s).outerLimit_eq

/-- Along a nontrivial filter, the inner limit of a constant family is the closure of its
value. -/
@[simp]
theorem innerLimit_const [l.NeBot] (s : Set X) : innerLimit l (fun _ => s) = closure s :=
  (isKuratowskiLimit_const l s).innerLimit_eq

/-! ### Monotone families -/

/-- An increasing family of sets indexed by a preorder converges along {name}`atTop` to the closure
of its union. -/
theorem _root_.Monotone.isKuratowskiLimit_closure_iUnion [Preorder ι] (hC : Monotone C) :
    IsKuratowskiLimit atTop C (closure (⋃ i, C i)) := by
  refine isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit.2
    ⟨fun x hx => mem_closure_iff_nhds.2 fun U hU => ?_, fun x hx U hU => ?_⟩
  · obtain ⟨n, y, hy⟩ := (hx U hU).exists
    exact ⟨y, hy.2, mem_iUnion.2 ⟨n, hy.1⟩⟩
  · obtain ⟨y, hyU, hy⟩ := mem_closure_iff_nhds.1 hx U hU
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    exact (eventually_ge_atTop m).mono fun n hn => ⟨y, hC hn hm, hyU⟩

/-- A decreasing family of sets indexed by a preorder converges along {name}`atTop` to the
intersection of the closures of its members. -/
theorem _root_.Antitone.isKuratowskiLimit_iInter_closure [Preorder ι] (hC : Antitone C) :
    IsKuratowskiLimit atTop C (⋂ i, closure (C i)) := by
  refine isKuratowskiLimit_iff_outerLimit_subset_and_subset_innerLimit.2 ⟨fun x hx =>
    mem_iInter.2 fun m => mem_closure_iff_nhds.2 fun U hU => ?_,
    fun x hx U hU => .of_forall fun n => ?_⟩
  · obtain ⟨n, ⟨y, hy⟩, hmn⟩ := ((hx U hU).and_eventually (eventually_ge_atTop m)).exists
    exact ⟨y, hy.2, hC hmn hy.1⟩
  · obtain ⟨y, hyU, hy⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hx n) U hU
    exact ⟨y, hy, hyU⟩

end TauCeti
