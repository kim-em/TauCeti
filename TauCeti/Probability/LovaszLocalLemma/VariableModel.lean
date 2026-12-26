/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.LovaszLocalLemma.DependencyDigraph
import scripts.DocRoles

set_option doc.verso true

/-!
# The dependency digraph of the variable model

In the _variable model_ of the Lovász local lemma, $`X : \forall v,\ \Omega \to \beta(v)` is a
family of mutually independent random variables, indexed by a type $`V` that need not be finite, and
every event $`A(i)` is determined by the variables $`X(v)` with $`v` in a finite set
$`\operatorname{vbl}(i)`, that is, $`A(i)` is measurable for the σ-algebra
{name}`TauCeti.Probability.blockSigma` of $`X` and $`\operatorname{vbl}(i)` that these variables
generate. Two events are then _adjacent_ when they share a variable. The resulting variable-sharing
digraph is a dependency digraph for the events, so the general and symmetric Lovász local lemmas of
{module}`TauCeti.Probability.LovaszLocalLemma.DependencyDigraph` apply to it. This is the setting of
the classical applications of the local lemma to two-colourings of hypergraphs, satisfiability of
formulas in conjunctive normal form, and lower bounds for Ramsey numbers, where the variables are
independent fair coins.

The digraph need not be the least dependency digraph: two events sharing a variable may still be
independent.

## Main definitions

* {forward}`TauCeti.Probability.dependencyNbhd` of $`\operatorname{vbl}` and $`i`: the indices
  $`j \ne i` whose variable set $`\operatorname{vbl}(j)` meets $`\operatorname{vbl}(i)`.

## Main results

* {forward}`TauCeti.Probability.mem_dependencyNbhd_comm`: the variable-sharing digraph is symmetric.
* {forward}`TauCeti.Probability.card_dependencyNbhd_eq_card_filter`: for events indexed by a finset,
  the dependency neighbourhood counts the other members whose variable sets meet.
* {forward}`TauCeti.Probability.isDependencyDigraph_dependencyNbhd`: for mutually independent
  measurable random variables, {forward}`TauCeti.Probability.dependencyNbhd` of
  $`\operatorname{vbl}` is a dependency digraph for events determined by the variables in
  $`\operatorname{vbl}`.
* {forward}`TauCeti.Probability.isDependencyDigraph_dependencyNbhd_pi`: the same for the coordinates
  of a finite product of probability measures, such as independent fair coins.
* {forward}`TauCeti.Probability.isDependencyDigraph_dependencyNbhd_infinitePi`: the same for the
  coordinates of a product of probability measures over an arbitrary index type.

## References

* Yufei Zhao, _Probabilistic Methods in Combinatorics_, MIT 18.226 lecture notes (2022),
  Setup 6.1.5.
* R. A. Moser and G. Tardos, _A constructive proof of the general Lovász local lemma_, J. ACM 57
  (2010), §1.
-/

public section

open MeasureTheory MeasurableSpace ProbabilityTheory Finset

namespace TauCeti.Probability

section dependencyNbhd

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V] {vbl : ι → Finset V} {i j : ι}

/-- The _dependency neighbourhood_ of {lean}`i` in the variable model with variable sets
{lean}`vbl`: the indices $`j \ne i` whose variable set $`\operatorname{vbl}(j)` meets {lean}`vbl i`.
-/
def dependencyNbhd (vbl : ι → Finset V) (i : ι) : Finset ι :=
  {j | j ≠ i ∧ ¬Disjoint (vbl i) (vbl j)}

/-- Membership in the dependency neighbourhood: $`j \ne i` and the variable sets of {lean}`i` and
{lean}`j` meet. -/
@[simp]
theorem mem_dependencyNbhd : j ∈ dependencyNbhd vbl i ↔ j ≠ i ∧ ¬Disjoint (vbl i) (vbl j) := by
  simp [dependencyNbhd]

/-- An index is not in its own dependency neighbourhood. -/
theorem notMem_dependencyNbhd_self : i ∉ dependencyNbhd vbl i := by
  simp

/-- The variable-sharing digraph is symmetric: {lean}`j` is a neighbour of {lean}`i` exactly when
{lean}`i` is a neighbour of {lean}`j`. -/
theorem mem_dependencyNbhd_comm : j ∈ dependencyNbhd vbl i ↔ i ∈ dependencyNbhd vbl j := by
  simp [ne_comm, disjoint_comm]

/-- An index $`j \ne i` outside the dependency neighbourhood of {lean}`i` has a variable set
disjoint from that of {lean}`i`. -/
theorem disjoint_of_notMem_dependencyNbhd (hji : j ≠ i) (hj : j ∉ dependencyNbhd vbl i) :
    Disjoint (vbl i) (vbl j) := by
  simpa [hji] using hj

/-- For events indexed by the elements of a finset {lean}`s`, with variable sets {lean}`f a`, the
dependency neighbourhood of {lean}`a` has as many elements as there are $`b \in s`, $`b \ne a`, with
$`f(b)` meeting {lean}`f a`. -/
theorem card_dependencyNbhd_eq_card_filter {α : Type*} [DecidableEq α] {s : Finset α}
    (f : α → Finset V) (a : s) :
    #(dependencyNbhd (fun b : s ↦ f b) a) =
      #{b ∈ s | b ≠ (a : α) ∧ ¬Disjoint (f a) (f b)} := by
  refine card_nbij Subtype.val (fun b hb ↦ ?_) Subtype.val_injective.injOn fun b hb ↦ ?_
  · rw [mem_coe, mem_dependencyNbhd] at hb
    exact mem_coe.2 <| mem_filter.2 ⟨b.property, Subtype.coe_injective.ne hb.1, hb.2⟩
  · obtain ⟨hbs, hba, hab⟩ := mem_filter.1 (mem_coe.1 hb)
    exact ⟨⟨b, hbs⟩, mem_coe.2 (mem_dependencyNbhd.2 ⟨fun h ↦ hba (congrArg Subtype.val h), hab⟩),
      rfl⟩

end dependencyNbhd

variable {Ω ι V : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [DecidableEq V]
  {β : V → Type*} [∀ v, MeasurableSpace (β v)]

/-- *The dependency digraph of the variable model.* Let the random variables $`X(v)` be measurable
and mutually independent, and let every event {lean}`A i` be measurable for the σ-algebra generated
by the variables $`X(v)` with $`v \in \operatorname{vbl}(i)`. Then the digraph joining {lean}`i` to
every other index whose variables meet those of {lean}`i` is a dependency digraph for the events
{lean}`A`. -/
theorem isDependencyDigraph_dependencyNbhd {μ : Measure Ω} {X : ∀ v, Ω → β v}
    (hX : ∀ v, Measurable (X v)) (hind : iIndepFun X μ) {vbl : ι → Finset V} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet[blockSigma X (vbl i)] (A i)) :
    IsDependencyDigraph μ A (dependencyNbhd vbl) := isDependencyDigraph_iff.2 fun i => by
  -- The variables of the events `A j` that `A i` must be independent of.
  let T : Set V := {v | ∃ j, j ≠ i ∧ j ∉ dependencyNbhd vbl i ∧ v ∈ vbl j}
  have hT : Disjoint (vbl i : Set V) T := Set.disjoint_left.2 fun v hvi ⟨j, hji, hj, hvj⟩ =>
    Finset.disjoint_left.1 (disjoint_of_notMem_dependencyNbhd hji hj) hvi hvj
  refine indep_of_indep_of_le (indep_blockSigma_of_disjoint hind hX hT)
    (generateFrom_le ?_) (generateFrom_le ?_)
  · rintro _ rfl
    exact hA i
  · rintro _ ⟨j, ⟨hji, hj⟩, rfl⟩
    exact blockSigma_mono (T := T) (fun v hv => ⟨j, hji, hj, hv⟩) _ (hA j)

/-- *The dependency digraph of a product space.* Under a finite product of probability
measures the coordinates are independent, so for events {lean}`A i` determined by the coordinates in
{lean}`vbl i`, the variable-sharing digraph {lean}`dependencyNbhd vbl` is a dependency digraph. -/
theorem isDependencyDigraph_dependencyNbhd_pi [Fintype V] {μ : ∀ v, Measure (β v)}
    [∀ v, IsProbabilityMeasure (μ v)] {vbl : ι → Finset V} {A : ι → Set (∀ v, β v)}
    (hA : ∀ i, MeasurableSet[blockSigma (fun v (ω : ∀ v, β v) => ω v) (vbl i)] (A i)) :
    IsDependencyDigraph (Measure.pi μ) A (dependencyNbhd vbl) :=
  isDependencyDigraph_dependencyNbhd measurable_pi_apply
    (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id) hA

/-- *The dependency digraph of an infinite product space.* Under a product of probability measures
over an arbitrary index type the coordinates are independent, so for events {lean}`A i` determined
by the coordinates in {lean}`vbl i`, the variable-sharing digraph {lean}`dependencyNbhd vbl` is a
dependency digraph. -/
theorem isDependencyDigraph_dependencyNbhd_infinitePi {μ : ∀ v, Measure (β v)}
    [∀ v, IsProbabilityMeasure (μ v)] {vbl : ι → Finset V} {A : ι → Set (∀ v, β v)}
    (hA : ∀ i, MeasurableSet[blockSigma (fun v (ω : ∀ v, β v) => ω v) (vbl i)] (A i)) :
    IsDependencyDigraph (Measure.infinitePi μ) A (dependencyNbhd vbl) :=
  isDependencyDigraph_dependencyNbhd measurable_pi_apply (iIndepFun_eval_infinitePi μ) hA

end TauCeti.Probability
