/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.FilledHull
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Topology.ConnectedComponents
import scripts.DocRoles

set_option doc.verso true

/-!
# Sets filled in an open set

A set $`K` is _filled in_ a set $`\Omega` ({forward}`TauCeti.IsFilledIn` applied to $`K` and
$`\Omega`) if no connected component of $`\Omega \setminus K` is relatively compact in $`\Omega`,
that is, has compact closure contained in $`\Omega`.
This is the topological hypothesis of Runge-type approximation theorems, under which functions
holomorphic, or harmonic, near a compact set $`K \subseteq \Omega` are uniform limits on $`K` of
functions holomorphic, or harmonic, on all of $`\Omega`.

In a proper, locally connected metric space,
{forward}`TauCeti.isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset`
recasts the condition through the bounded components of $`K^c`, which make up the filled hull
$`\operatorname{filledHull}(K) \setminus K` ({name}`TauCeti.filledHull`): for closed
$`K \subseteq \Omega`, the set $`K` is filled in $`\Omega` exactly when every bounded connected
component of $`K^c` meets $`\Omega^c`. This is the form in which the condition enters
unique-continuation arguments on the complement of $`K`: each component of $`K^c` is unbounded or
reaches a point outside $`\Omega`. For $`\Omega` the whole space, being filled in it
means being equal to the filled hull ({forward}`TauCeti.isFilledIn_univ_iff`).

Filled compact exhaustions of open sets in proper real normed spaces are constructed in
{module -checked}`TauCeti.Analysis.Normed.Module.Exhaustion`.

## Main declarations

* {forward}`TauCeti.IsFilledIn`: no connected component of $`\Omega \setminus K` is relatively
  compact in $`\Omega`.
* {forward}`TauCeti.IsFilledIn.compl_inter_connectedComponentIn_nonempty`: every bounded connected
  component of $`K^c` meets $`\Omega^c` (without closedness, openness, or local connectedness).
* {forward}`TauCeti.isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset`: the
  same condition through the bounded components of $`K^c`.
* {forward}`TauCeti.isFilledIn_univ_iff`: a closed set is filled in the whole space exactly when it
  equals its filled hull.
* {forward}`TauCeti.fillIn`: the closure operator on {forward_lean}`Set X` sending $`K` to $`K`
  together with all connected components of $`\Omega \setminus K` having compact closure contained
  in $`\Omega`.
  Its closed sets are the sets filled in $`\Omega` ({forward}`TauCeti.isClosed_fillIn_iff`), so
  extensivity, monotonicity, idempotence and minimality among filled-in supersets are the generic
  {name}`ClosureOperator` API
  ({name (full := ClosureOperator.le_closure)}`le_closure`,
  {name (full := ClosureOperator.monotone)}`monotone`,
  {name (full := ClosureOperator.idempotent)}`idempotent`,
  {name (full := ClosureOperator.closure_min)}`closure_min`). See also
  {forward}`TauCeti.isFilledIn_fillIn`, {forward}`TauCeti.fillIn_eq_self_iff_isFilledIn`,
  {forward}`TauCeti.fillIn_univ`, {forward}`TauCeti.fillIn_subset_filledHull`, and
  {forward}`IsClosed.fillIn`.
* {forward}`TauCeti.frontier_connectedComponentIn_sdiff_subset` and
  {forward}`TauCeti.connectedComponentIn_sdiff_eq_of_closure_subset`: when $`\Omega \setminus K` is
  open, a connected component of $`\Omega \setminus K` whose closure lies in $`\Omega` has frontier
  in $`K` and coincides with the connected component in $`K^c`.

## References

* W. Rudin, _Real and Complex Analysis_, 3rd ed., Theorem 13.3.
* L. Hörmander, _An Introduction to Complex Analysis in Several Variables_, 3rd ed., Theorem 1.3.9.
-/

public section

open Bornology Metric Set

namespace TauCeti

section Topology

variable {X : Type*} [TopologicalSpace X] {K Ω : Set X}

/-- A set {lean}`K` is *filled in* a set {lean}`Ω` if no connected component of {lean}`Ω \ K` is
relatively compact in {lean}`Ω`: the closure of each such component is noncompact or leaves
{lean}`Ω`. -/
def IsFilledIn (K Ω : Set X) : Prop :=
  ∀ x ∈ Ω \ K,
    ¬ (IsCompact (closure (connectedComponentIn (Ω \ K) x)) ∧
      closure (connectedComponentIn (Ω \ K) x) ⊆ Ω)

/-- Unfolding {name}`TauCeti.IsFilledIn`. -/
theorem isFilledIn_iff :
    IsFilledIn K Ω ↔ ∀ x ∈ Ω \ K,
      ¬ (IsCompact (closure (connectedComponentIn (Ω \ K) x)) ∧
        closure (connectedComponentIn (Ω \ K) x) ⊆ Ω) :=
  (Iff.rfl)

/-- The domain-relative filling in {lean}`Ω`, as a closure operator on {lean}`Set X`: it sends $`K`
to $`K` together with all connected components of $`\Omega \setminus K` whose closures are compact
subsets of {lean}`Ω`. Its closed sets are the sets filled in {lean}`Ω`
({forward}`TauCeti.isClosed_fillIn_iff`), and $`\operatorname{fillIn}(\Omega, K)` is the least set
containing $`K` that is filled in {lean}`Ω` ({name}`ClosureOperator.closure_min`). -/
noncomputable def fillIn (Ω : Set X) : ClosureOperator (Set X) :=
  .ofPred
    (fun K ↦ K ∪ {z | z ∈ Ω \ K ∧
      IsCompact (closure (connectedComponentIn (Ω \ K) z)) ∧
      closure (connectedComponentIn (Ω \ K) z) ⊆ Ω})
    (IsFilledIn · Ω)
    (fun _ ↦ subset_union_left)
    (fun K ↦ by
      set F : Set X := K ∪ {z | z ∈ Ω \ K ∧
        IsCompact (closure (connectedComponentIn (Ω \ K) z)) ∧
        closure (connectedComponentIn (Ω \ K) z) ⊆ Ω}
      show IsFilledIn F Ω
      rintro x hx ⟨hcpt, hsub⟩
      have hxΩK : x ∈ Ω \ K := ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
      -- The component of `x` in `Ω \ K` avoids the filled part, so it lies in `Ω \ F`.
      have hC : connectedComponentIn (Ω \ K) x ⊆ connectedComponentIn (Ω \ F) x := by
        refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hxΩK) fun y hy => ⟨(connectedComponentIn_subset _ _ hy).1, ?_⟩
        rintro (hyK | ⟨-, hycpt, hysub⟩)
        · exact (connectedComponentIn_subset _ _ hy).2 hyK
        · have hxy : connectedComponentIn (Ω \ K) y = connectedComponentIn (Ω \ K) x :=
            (connectedComponentIn_eq hy).symm
          exact hx.2 (Or.inr ⟨hxΩK, hxy ▸ hycpt, hxy ▸ hysub⟩)
      exact hx.2 (Or.inr ⟨hxΩK, hcpt.of_isClosed_subset isClosed_closure (closure_mono hC),
        (closure_mono hC).trans hsub⟩))
    (fun K L hKL hL ↦ by
      rintro z (hzK | ⟨hzΩK, hcpt, hsub⟩)
      · exact hKL hzK
      by_contra hzL
      have hC : connectedComponentIn (Ω \ L) z ⊆ connectedComponentIn (Ω \ K) z :=
        connectedComponentIn_mono z (sdiff_subset_sdiff Subset.rfl hKL)
      exact hL z ⟨hzΩK.1, hzL⟩ ⟨hcpt.of_isClosed_subset isClosed_closure (closure_mono hC),
        (closure_mono hC).trans hsub⟩)

/-- Unfolding {name}`TauCeti.fillIn`. -/
theorem fillIn_def (Ω K : Set X) :
    fillIn Ω K = K ∪ {z | z ∈ Ω \ K ∧
      IsCompact (closure (connectedComponentIn (Ω \ K) z)) ∧
      closure (connectedComponentIn (Ω \ K) z) ⊆ Ω} :=
  (rfl)

/-- Membership in {name}`TauCeti.fillIn`. -/
theorem mem_fillIn_iff {z : X} :
    z ∈ fillIn Ω K ↔ z ∈ K ∨ z ∈ Ω \ K ∧
      IsCompact (closure (connectedComponentIn (Ω \ K) z)) ∧
      closure (connectedComponentIn (Ω \ K) z) ⊆ Ω :=
  (Iff.rfl)

/-- The closed sets of {lean}`TauCeti.fillIn Ω` are the sets filled in {lean}`Ω`. -/
@[simp]
theorem isClosed_fillIn_iff : (fillIn Ω).IsClosed K ↔ IsFilledIn K Ω :=
  (Iff.rfl)

/-- When $`K \subseteq \Omega`, {lean}`TauCeti.fillIn Ω K` is contained in {lean}`Ω`. -/
theorem fillIn_subset (hKΩ : K ⊆ Ω) : fillIn Ω K ⊆ Ω := by
  rw [fillIn_def]
  exact union_subset hKΩ fun _ hz => hz.1.1

/-- {lean}`TauCeti.fillIn Ω K` is always filled in {lean}`Ω`. -/
@[simp]
theorem isFilledIn_fillIn (Ω K : Set X) : IsFilledIn (fillIn Ω K) Ω :=
  isClosed_fillIn_iff.mp ((fillIn Ω).isClosed_closure K)

/-- {lean}`TauCeti.fillIn Ω K` equals {lean}`K` if and only if {lean}`K` is filled in {lean}`Ω`. -/
theorem fillIn_eq_self_iff_isFilledIn : fillIn Ω K = K ↔ IsFilledIn K Ω :=
  (fillIn Ω).isClosed_iff.symm.trans isClosed_fillIn_iff

/-- Filling {lean}`K` in the empty ambient set leaves {lean}`K` unchanged. -/
@[simp]
theorem fillIn_empty_left (K : Set X) : fillIn ∅ K = K := by
  simp [fillIn_def]

/-- Filling {lean}`K` in itself leaves {lean}`K` unchanged. -/
@[simp]
theorem fillIn_self (K : Set X) : fillIn K K = K := by
  simp [fillIn_def]

/-- If {lean}`Ω \ K` is open in a locally connected space and a connected component of {lean}`Ω \ K`
has closure contained in {lean}`Ω`, then its frontier lies in {lean}`K`. -/
theorem frontier_connectedComponentIn_sdiff_subset [LocallyConnectedSpace X]
    (hΩK : IsOpen (Ω \ K)) {x : X} (hsub : closure (connectedComponentIn (Ω \ K) x) ⊆ Ω) :
    frontier (connectedComponentIn (Ω \ K) x) ⊆ K := fun y hy => by
  by_contra hyK
  exact frontier_connectedComponentIn_subset_compl hΩK x hy
    ⟨hsub (frontier_subset_closure hy), hyK⟩

/-- If {lean}`Ω \ K` is open in a locally connected space and the connected component of
{lean}`x ∈ Ω \ K` in {lean}`Ω \ K` has closure contained in {lean}`Ω`, then it coincides with the
connected component of {lean}`x` in $`K^c`. -/
theorem connectedComponentIn_sdiff_eq_of_closure_subset [LocallyConnectedSpace X]
    (hΩK : IsOpen (Ω \ K)) {x : X} (hx : x ∈ Ω \ K)
    (hsub : closure (connectedComponentIn (Ω \ K) x) ⊆ Ω) :
    connectedComponentIn (Ω \ K) x = connectedComponentIn Kᶜ x :=
  Subset.antisymm (connectedComponentIn_mono x (sdiff_subset_compl Ω K)) <|
    isPreconnected_connectedComponentIn.subset_connectedComponentIn_of_inter_closure_subset
      hΩK (mem_connectedComponentIn hx.2) hx
      fun _ hy => ⟨hsub hy.2, connectedComponentIn_subset _ _ hy.1⟩

end Topology

section MetricSpace

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {K Ω : Set X}

/-- If a set $`K \subseteq \Omega` is filled in {lean}`Ω`, then every bounded connected component of
$`K^c` meets $`\Omega^c` (without requiring {lean}`K` to be closed, {lean}`Ω` to be open, or
{lean}`X` to be locally connected). -/
theorem IsFilledIn.compl_inter_connectedComponentIn_nonempty (hfill : IsFilledIn K Ω)
    (hKΩ : K ⊆ Ω) {x : X} (hx : x ∈ filledHull K \ K) :
    (Ωᶜ ∩ connectedComponentIn Kᶜ x).Nonempty := by
  by_contra h
  rw [← sdiff_eq_compl_inter, sdiff_nonempty, not_not] at h
  have hCD : connectedComponentIn (Ω \ K) x ⊆ connectedComponentIn Kᶜ x :=
    connectedComponentIn_mono x (sdiff_subset_compl _ _)
  have hclD : closure (connectedComponentIn Kᶜ x) ⊆ Ω := fun y hy => by
    by_cases hyK : y ∈ K
    · exact hKΩ hyK
    · exact h ((closure_connectedComponentIn_inter_self Kᶜ x).subset ⟨hy, hyK⟩)
  exact hfill x ⟨h (mem_connectedComponentIn hx.2), hx.2⟩
    ⟨(mem_filledHull_iff.mp hx.1).isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono hCD), (closure_mono hCD).trans hclD⟩

variable [LocallyConnectedSpace X]

/-- *Filledness through the filled hull.* For a closed set {lean}`K` inside an open set {lean}`Ω` of
a proper, locally connected metric space, {lean}`K` is filled in {lean}`Ω` exactly when no bounded
connected component of $`K^c` lies in {lean}`Ω`, i.e. every bounded component of $`K^c` meets
$`\Omega^c`. -/
theorem isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset
    (hK : IsClosed K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    IsFilledIn K Ω ↔ ∀ x ∈ filledHull K \ K, ¬ connectedComponentIn Kᶜ x ⊆ Ω := by
  constructor
  · intro h x hx
    simpa only [← sdiff_nonempty, sdiff_eq_compl_inter, inter_comm] using
      h.compl_inter_connectedComponentIn_nonempty hKΩ hx
  · -- A relatively compact component of `Ω \ K` equals the component of `x` in `Kᶜ`.
    rintro h x hx ⟨hcpt, hsub⟩
    have hD : connectedComponentIn (Ω \ K) x = connectedComponentIn Kᶜ x :=
      connectedComponentIn_sdiff_eq_of_closure_subset (hΩ.sdiff hK) hx hsub
    exact h x ⟨mem_filledHull_iff.mpr (hD ▸ hcpt.isBounded.subset subset_closure), hx.2⟩
      (hD ▸ subset_closure.trans hsub)

/-- A closed set is filled in the whole space exactly when it equals its filled hull, i.e. its
complement has no bounded connected component. -/
theorem isFilledIn_univ_iff (hK : IsClosed K) : IsFilledIn K univ ↔ filledHull K = K := by
  rw [isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset hK isOpen_univ
    (subset_univ K)]
  exact ⟨fun h => Subset.antisymm
      (fun x hx => by_contra fun hxK => h x ⟨hx, hxK⟩ (subset_univ _)) subset_filledHull,
    fun h x hx _ => hx.2 (h ▸ hx.1)⟩

omit [LocallyConnectedSpace X] in
/-- Filling {lean}`K` in the whole space {name}`Set.univ` of a proper pseudometric space equals
{lean}`TauCeti.filledHull K`. -/
@[simp]
theorem fillIn_univ (K : Set X) : fillIn univ K = filledHull K := by
  ext z
  by_cases hzK : z ∈ K
  · exact ⟨fun _ => subset_filledHull hzK, fun _ => (fillIn univ).le_closure K hzK⟩
  · simp only [mem_fillIn_iff, ← compl_eq_univ_sdiff, mem_compl_iff, hzK, false_or,
      not_false_eq_true, true_and, subset_univ, and_true, mem_filledHull_iff]
    exact ⟨fun hcpt => hcpt.isBounded.subset subset_closure,
      fun hbdd => isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure⟩

omit [ProperSpace X] in
/-- When {lean}`Ω \ K` is open in a locally connected pseudometric space, {lean}`TauCeti.fillIn Ω K`
lies inside {lean}`TauCeti.filledHull K`. -/
theorem fillIn_subset_filledHull (hΩK : IsOpen (Ω \ K)) :
    fillIn Ω K ⊆ filledHull K := fun z hz ↦ by
  rcases mem_fillIn_iff.mp hz with hzK | ⟨hz, hcpt, hsub⟩
  · exact subset_filledHull hzK
  · exact subset_filledHull_of_frontier_subset (hcpt.isBounded.subset subset_closure)
      (frontier_connectedComponentIn_sdiff_subset hΩK hsub)
      (mem_connectedComponentIn hz)

omit [ProperSpace X] in
/-- For an open set {lean}`Ω` and closed {lean}`K` in a locally connected pseudometric space,
{lean}`TauCeti.fillIn Ω K` is closed. -/
protected theorem _root_.IsClosed.fillIn (hK : IsClosed K) (hΩ : IsOpen Ω) :
    IsClosed (TauCeti.fillIn Ω K) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  by_cases hzF : z ∈ filledHull K
  · have hzK : z ∉ K := fun h => hz ((fillIn Ω).le_closure K h)
    refine ⟨connectedComponentIn Kᶜ z, fun w hw hwK' => ?_,
      hK.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hzK⟩
    rcases mem_fillIn_iff.mp hwK' with hwK | ⟨hwΩK, hwcpt, hwsub⟩
    · exact connectedComponentIn_subset Kᶜ z hw hwK
    · have hD : connectedComponentIn (Ω \ K) w = connectedComponentIn Kᶜ z :=
        (connectedComponentIn_sdiff_eq_of_closure_subset (hΩ.sdiff hK) hwΩK hwsub).trans
          (connectedComponentIn_eq hw).symm
      have hzC : z ∈ connectedComponentIn (Ω \ K) w := hD.symm ▸ mem_connectedComponentIn hzK
      have hzC_eq : connectedComponentIn (Ω \ K) z = connectedComponentIn (Ω \ K) w :=
        (connectedComponentIn_eq hzC).symm
      exact hz (mem_fillIn_iff.mpr
        (Or.inr ⟨connectedComponentIn_subset _ _ hzC, hzC_eq ▸ hwcpt, hzC_eq ▸ hwsub⟩))
  · exact ⟨(filledHull K)ᶜ,
      compl_subset_compl.mpr (fillIn_subset_filledHull (hΩ.sdiff hK)),
      hK.isClosed_filledHull.isOpen_compl, hzF⟩

end MetricSpace

end TauCeti
