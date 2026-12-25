/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Logic.Propositional.Clause

import Mathlib.Order.Zorn
import scripts.DocRoles

set_option doc.verso true

/-!
# The implication relation of a clause set and the 2-SAT criterion

A clause $`\{\neg a, b\}` is read as the implication from the literal $`a` to the literal $`b`. For
a clause set $`S`, the relation $`\operatorname{Implies}(S, a, b)` holds when
$`\{\neg a, b\} \in S`, and a chain from $`a` to $`b` is an instance of
{name}`Relation.ReflTransGen` for the relation {forward}`TauCeti.Propositional.Implies` of $`S`,
from $`a` to $`b`. A clause $`\{l, k\}` with $`l \ne k` gives the two pairs $`(\neg l, k)` and
$`(\neg k, l)`, a unit clause $`\{l\}` gives the single pair $`(\neg l, l)`, and
clauses with no literal or with more than two literals give none.

For a clause set of width at most two, that is, each of whose clauses has at most two literals,
the chains decide satisfiability: such a set, finite or infinite, is satisfiable exactly when it
does not contain the empty clause and no literal is joined to its negation by chains in both
directions. They also decide which clauses of width at most two a satisfiable set of width at
most two entails.

## Main definitions

* {forward}`TauCeti.Propositional.Implies` applied to $`S`, $`a` and $`b`: the clause
  $`\{\neg a, b\}` belongs to $`S`.

## Main statements

* {forward}`TauCeti.Propositional.implies_negate_negate_iff`,
  {forward}`TauCeti.Propositional.reflTransGen_implies_negate_negate_iff`: contraposition, for one
  implication and for chains.
* {forward}`TauCeti.Propositional.Models.apply_eq_of_reflTransGen_implies`: soundness of chains: a
  model that makes the start of a chain true makes its end true.
* {forward}`TauCeti.Propositional.exists_models_forall_apply_eq`: for a clause set of width at most
  two without the empty clause and without a literal joined to its negation in both directions,
  every set of literals that is closed under chains and contains no literal together with its
  negation is made true by a model.
* {forward}`TauCeti.Propositional.satisfiable_iff_not_reflTransGen_implies`: the criterion of
  Aspvall, Plass and Tarjan.
* {forward}`TauCeti.Propositional.entails_pair_of_reflTransGen_implies`: the chain conditions for a
  clause $`\{\neg a, b\}` imply its entailment, for every clause set.
* {forward}`TauCeti.Propositional.Satisfiable.entails_pair_iff`,
  {forward}`TauCeti.Propositional.Satisfiable.entails_singleton_iff`: the clauses $`\{\neg a, b\}`
  and $`\{l\}` entailed by a satisfiable clause set of width at most two.

## Implementation notes

The proof of the criterion uses Zorn's lemma, which gives a maximal set $`M` of literals that is
closed under chains and contains no literal together with its negation. Maximality forces $`M` to
contain a literal of every variable, and the assignment that makes the literals of $`M` true is
then a model.

## References

* B. Aspvall, M. F. Plass and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified Boolean formulas*, Inform. Process. Lett. *8* (1979), 121–123.
-/

public section

open Relation

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {S : Set (Clause V)} {C : Clause V} {τ : V → Bool}
  {a b x : Literal V}

/-- The *implication relation* of a clause set: {lean}`a` implies {lean}`b` when the clause
$`\{\neg a, b\}` belongs to {lean}`S`. A unit clause {lean}`({b} : Clause V)` gives the single pair
$`(\neg b, b)`. -/
def Implies (S : Set (Clause V)) (a b : Literal V) : Prop :=
  ({a.negate, b} : Clause V) ∈ S

/-- {lean}`a` implies {lean}`b` exactly when the clause $`\{\neg a, b\}` belongs to {lean}`S`. -/
theorem implies_iff : Implies S a b ↔ ({a.negate, b} : Clause V) ∈ S := Iff.rfl

/-- The negation of {lean}`a` implies {lean}`b` exactly when the clause {lean}`({a, b} : Clause V)`
belongs to {lean}`S`. -/
theorem implies_negate_left_iff : Implies S a.negate b ↔ ({a, b} : Clause V) ∈ S := by
  rw [implies_iff, Literal.negate_negate]

/-- Contraposition: $`\neg a` implies $`\neg b` exactly when {lean}`b` implies {lean}`a`. -/
@[simp]
theorem implies_negate_negate_iff : Implies S a.negate b.negate ↔ Implies S b a := by
  rw [implies_negate_left_iff, implies_iff, Finset.pair_comm]

@[simp]
theorem not_implies_empty : ¬Implies (∅ : Set (Clause V)) a b :=
  Set.notMem_empty _

@[simp]
theorem implies_singleton : Implies {C} a b ↔ ({a.negate, b} : Clause V) = C :=
  Set.mem_singleton_iff

@[simp]
theorem implies_insert :
    Implies (insert C S) a b ↔ ({a.negate, b} : Clause V) = C ∨ Implies S a b :=
  Set.mem_insert_iff

@[simp]
theorem implies_union {T : Set (Clause V)} :
    Implies (S ∪ T) a b ↔ Implies S a b ∨ Implies T a b :=
  Set.mem_union _ _ _

/-- The implication relation is monotone in the clause set. -/
theorem Implies.mono {T : Set (Clause V)} (hST : S ⊆ T) (h : Implies S a b) : Implies T a b :=
  hST h

/-- Chains of implications are monotone in the clause set. -/
theorem reflTransGen_implies_mono {T : Set (Clause V)} (hST : S ⊆ T)
    (h : ReflTransGen (Implies S) a b) : ReflTransGen (Implies T) a b :=
  ReflTransGen.mono (fun _ _ ↦ Implies.mono hST) _ _ h

/-- Contraposition for chains: there is a chain from $`\neg a` to $`\neg b` exactly when there is a
chain from {lean}`b` to {lean}`a`. -/
@[simp]
theorem reflTransGen_implies_negate_negate_iff :
    ReflTransGen (Implies S) a.negate b.negate ↔ ReflTransGen (Implies S) b a := by
  have key : ∀ {a b : Literal V}, ReflTransGen (Implies S) a b →
      ReflTransGen (Implies S) b.negate a.negate := fun h ↦
    (reflTransGen_swap.2 h).lift Literal.negate fun _ _ hxy ↦ implies_negate_negate_iff.2 hxy
  exact ⟨fun h ↦ by simpa using key h, key⟩

/-- Soundness of an implication: if {lean}`a` implies {lean}`b`, a model of {lean}`S` that makes
{lean}`a` true makes {lean}`b` true. -/
theorem Models.apply_eq_of_implies (hτ : Models τ S) (h : Implies S a b) (ha : τ a.1 = a.2) :
    τ b.1 = b.2 := by
  rcases satisfies_insert.1 (hτ.satisfies (implies_iff.1 h)) with h' | h'
  · exact absurd ha (apply_negate_fst_eq_negate_snd_iff.1 h')
  · exact satisfies_singleton.1 h'

/-- Soundness of chains: if there is a chain from {lean}`a` to {lean}`b`, a model of {lean}`S` that
makes {lean}`a` true makes {lean}`b` true. -/
theorem Models.apply_eq_of_reflTransGen_implies (hτ : Models τ S)
    (h : ReflTransGen (Implies S) a b) (ha : τ a.1 = a.2) : τ b.1 = b.2 := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hτ.apply_eq_of_implies hbc ih

/-- If there is a chain from {lean}`a` to $`\neg a`, every model of {lean}`S` makes {lean}`a` false.
-/
theorem Models.apply_ne_of_reflTransGen_implies_negate (hτ : Models τ S)
    (h : ReflTransGen (Implies S) a a.negate) : τ a.1 ≠ a.2 := fun ha ↦
  apply_negate_fst_eq_negate_snd_iff.1 (hτ.apply_eq_of_reflTransGen_implies h ha) ha

/-- In a satisfiable clause set no literal is joined to its negation by chains in both
directions. -/
theorem Satisfiable.not_reflTransGen_implies_negate (h : Satisfiable S) (l : Literal V) :
    ¬(ReflTransGen (Implies S) l l.negate ∧ ReflTransGen (Implies S) l.negate l) := by
  obtain ⟨τ, hτ⟩ := satisfiable_iff.1 h
  rintro ⟨h₁, h₂⟩
  have hl := hτ.apply_ne_of_reflTransGen_implies_negate h₁
  exact hl (hτ.apply_eq_of_reflTransGen_implies h₂ (apply_negate_fst_eq_negate_snd_iff.2 hl))

/-- If a clause {lean}`C` of {lean}`S` has at most two literals, then for each literal {lean}`x` of
{lean}`C` the negation of {lean}`x` implies some literal of {lean}`C`: the other literal of
{lean}`C`, or {lean}`x` itself when {lean}`C` is the unit clause {lean}`({x} : Clause V)`. -/
theorem exists_mem_implies_negate_of_mem (hC : C ∈ S) (hC₂ : C.card ≤ 2) (hx : x ∈ C) :
    ∃ y ∈ C, Implies S x.negate y := by
  by_cases h : ∃ y ∈ C, y ≠ x
  · obtain ⟨y, hy, hyx⟩ := h
    have hxy : ({x, y} : Clause V) = C := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
      (by rwa [Finset.card_pair_eq_two_iff.2 hyx.symm])
    exact ⟨y, hy, implies_negate_left_iff.2 (by rwa [hxy])⟩
  · push Not at h
    have hCx : C = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, h⟩
    refine ⟨x, hx, implies_negate_left_iff.2 ?_⟩
    rwa [Finset.pair_eq_singleton, ← hCx]

/-- A set {lean}`M` of literals is closed under chains of {lean}`S` and contains no literal together
with its negation. -/
private structure IsClosedConsistent (S : Set (Clause V)) (M : Set (Literal V)) : Prop where
  closed : ∀ a ∈ M, ∀ b, ReflTransGen (Implies S) a b → b ∈ M
  consistent : ∀ a ∈ M, a.negate ∉ M

/-- Adjoining to a set {lean}`M` of literals, closed under chains of {lean}`S` and without a literal
together with its negation, all the literals reached by a chain from {lean}`j` keeps both
properties, provided {lean}`j.negate ∉ M` and there is no chain from {lean}`j` to {lean}`j.negate`.
-/
private theorem union_closed_consistent {M : Set (Literal V)}
    (hM : IsClosedConsistent S M) {j : Literal V} (hj : j.negate ∉ M)
    (hjj : ¬ReflTransGen (Implies S) j j.negate) :
    IsClosedConsistent S (M ∪ {k | ReflTransGen (Implies S) j k}) := by
  obtain ⟨hMc, hMn⟩ := hM
  -- No chain leads from `j` to the negation of a literal of `M`: by contraposition it would
  -- lead from that literal to `j.negate`, which would then belong to `M`.
  have hneg : ∀ a ∈ M, ¬ReflTransGen (Implies S) j a.negate := fun a ha hja ↦
    hj (hMc a ha _ (by simpa using reflTransGen_implies_negate_negate_iff.2 hja))
  refine ⟨?_, ?_⟩ <;> simp only [Set.mem_union, Set.mem_ofPred_eq]
  · rintro a (ha | ha) b hab
    · exact Or.inl (hMc a ha b hab)
    · exact Or.inr (ReflTransGen.trans ha hab)
  · rintro a (ha | ha) (hna | hna)
    · exact hMn a ha hna
    · exact hneg a ha hna
    · exact hneg a.negate hna (by simpa using ha)
    · exact hjj (ReflTransGen.trans ha
        (by simpa using reflTransGen_implies_negate_negate_iff.2 hna))

/-- A maximal set of literals that is closed under chains of {lean}`S` and contains no literal
together with its negation contains {lean}`k` or $`\neg k`, provided {lean}`k` and $`\neg k` are not
joined by chains in both directions. -/
private theorem mem_or_negate_mem_of_maximal {M : Set (Literal V)}
    (hM : Maximal (IsClosedConsistent S) M) {k : Literal V}
    (hk : ¬(ReflTransGen (Implies S) k k.negate ∧ ReflTransGen (Implies S) k.negate k)) :
    k ∈ M ∨ k.negate ∈ M := by
  -- A literal `j` with `j, j.negate ∉ M` has a chain to `j.negate`: otherwise the literals
  -- reached from `j` could be adjoined to `M`.
  have hext : ∀ j, j ∉ M → j.negate ∉ M → ReflTransGen (Implies S) j j.negate := by
    intro j hj hjn
    by_contra hjj
    have hjM : j ∈ M ∪ {k | ReflTransGen (Implies S) j k} :=
      Set.mem_union_right M (Set.mem_ofPred_eq.mpr .refl)
    rw [← hM.eq_of_subset (union_closed_consistent hM.prop hjn hjj) Set.subset_union_left]
      at hjM
    exact hj hjM
  by_contra! hk'
  exact hk ⟨hext k hk'.1 hk'.2, by simpa using hext k.negate hk'.2 (by simpa using hk'.1)⟩

/-- Let {lean}`S` have width at most two, not contain the empty clause, and join no literal to its
negation by chains in both directions. Then every set {lean}`T` of literals that is closed under
chains of {lean}`S` and contains no literal together with its negation is made true by some model of
{lean}`S`. -/
theorem exists_models_forall_apply_eq (hS : ∀ C ∈ S, C.card ≤ 2) (h₀ : ∅ ∉ S)
    (hl : ∀ l : Literal V,
      ¬(ReflTransGen (Implies S) l l.negate ∧ ReflTransGen (Implies S) l.negate l))
    {T : Set (Literal V)}
    (hT : (∀ a ∈ T, ∀ b, ReflTransGen (Implies S) a b → b ∈ T) ∧ ∀ a ∈ T, a.negate ∉ T) :
    ∃ τ : V → Bool, Models τ S ∧ ∀ a ∈ T, τ a.1 = a.2 := by
  let P : Set (Set (Literal V)) := {M | IsClosedConsistent S M}
  -- The union of a chain of members of `P` is a member of `P`.
  have hP : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    refine fun c hc hchain _ ↦ ⟨⋃₀ c, Set.mem_ofPred_eq ▸ ⟨?_, ?_⟩,
      fun _ hM ↦ Set.subset_sUnion_of_mem hM⟩
    · rintro a ⟨M, hM, ha⟩ b hab
      exact Set.mem_sUnion_of_mem ((hc hM).closed a ha b hab) hM
    · rintro a ⟨M, hM, ha⟩ ⟨N, hN, hna⟩
      rcases hchain.total hM hN with hMN | hNM
      · exact (hc hN).consistent a (hMN ha) hna
      · exact (hc hM).consistent a ha (hNM hna)
  obtain ⟨M, hTM, hM⟩ := zorn_subset_nonempty P hP T (Set.mem_ofPred_eq ▸ ⟨hT.1, hT.2⟩)
  simp only [P, Set.mem_ofPred_eq] at hM
  obtain ⟨hMc, hMn⟩ := hM.prop
  obtain ⟨τ, hlit⟩ := exists_assignment_of_negate_notMem hMn
  refine ⟨τ, models_iff.2 fun C hC ↦ ?_, fun a ha ↦ hlit a (hTM ha)⟩
  have hC₀ : C ≠ ∅ := by
    rintro rfl
    exact h₀ hC
  obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 hC₀
  by_cases hxM : x ∈ M
  · exact satisfies_of_mem hx (hlit x hxM)
  · obtain ⟨y, hy, hxy⟩ := exists_mem_implies_negate_of_mem hC (hS C hC) hx
    have hnx := (mem_or_negate_mem_of_maximal hM (hl x)).resolve_left hxM
    exact satisfies_of_mem hy (hlit y (hMc _ hnx _ (.single hxy)))

/-- *The theorem of Aspvall, Plass and Tarjan*: a set of clauses with at most two literals
each, finite or infinite, is satisfiable if and only if it does not contain the empty clause and
no literal is joined to its negation by chains of implications in both directions. -/
theorem satisfiable_iff_not_reflTransGen_implies (S : Set (Clause V))
    (hS : ∀ C ∈ S, C.card ≤ 2) :
    Satisfiable S ↔ ∅ ∉ S ∧ ∀ l : Literal V,
      ¬ (ReflTransGen (Implies S) l l.negate ∧ ReflTransGen (Implies S) l.negate l) := by
  refine ⟨fun h ↦ ⟨fun h₀ ↦ not_satisfiable_of_empty_mem h₀ h,
    h.not_reflTransGen_implies_negate⟩, fun ⟨h₀, hl⟩ ↦ ?_⟩
  obtain ⟨τ, hτ, -⟩ := exists_models_forall_apply_eq hS h₀ hl (T := ∅) (by simp)
  exact hτ.satisfiable

/-- Soundness of the chain conditions for a clause $`\{\neg a, b\}`: a clause set entails
$`\{\neg a, b\}` when there is a chain from {lean}`a` to {lean}`b`, from {lean}`a` to $`\neg a`, or
from $`\neg b` to {lean}`b`. -/
theorem entails_pair_of_reflTransGen_implies
    (hab : ReflTransGen (Implies S) a b ∨ ReflTransGen (Implies S) a a.negate ∨
      ReflTransGen (Implies S) b.negate b) :
    Entails S {a.negate, b} := by
  refine entails_iff.2 fun τ hτ ↦ ?_
  by_cases ha : τ a.1 = a.2
  · refine satisfies_insert.2 (Or.inr (satisfies_singleton.2 ?_))
    rcases hab with hab | haa | hbb
    · exact hτ.apply_eq_of_reflTransGen_implies hab ha
    · exact absurd ha (hτ.apply_ne_of_reflTransGen_implies_negate haa)
    · by_contra hb
      exact hb (hτ.apply_eq_of_reflTransGen_implies hbb
        (apply_negate_fst_eq_negate_snd_iff.2 hb))
  · exact satisfies_insert.2 (Or.inl (apply_negate_fst_eq_negate_snd_iff.2 ha))

/-- A satisfiable clause set {lean}`S` of width at most two entails the clause $`\{\neg a, b\}`
exactly when there is a chain from {lean}`a` to {lean}`b`, from {lean}`a` to $`\neg a`, or from
$`\neg b` to {lean}`b`. -/
theorem Satisfiable.entails_pair_iff (h : Satisfiable S) (hS : ∀ C ∈ S, C.card ≤ 2)
    (a b : Literal V) :
    Entails S {a.negate, b} ↔ ReflTransGen (Implies S) a b ∨
      ReflTransGen (Implies S) a a.negate ∨ ReflTransGen (Implies S) b.negate b := by
  refine ⟨fun hab ↦ ?_, entails_pair_of_reflTransGen_implies⟩
  by_contra! hne
  obtain ⟨h₁, h₂, h₃⟩ := hne
  -- The literals reached from `a` or from `¬b` form a consistent set closed under chains, so
  -- some model makes `a` and `¬b` true and falsifies `{¬a, b}`.
  have hT := union_closed_consistent (union_closed_consistent (M := ∅) (j := a)
    ⟨by simp, by simp⟩ (Set.notMem_empty _) h₂) (j := b.negate)
    (by simpa using h₁) (by simpa using h₃)
  have hrefl : ∀ j : Literal V, j ∈ {k | ReflTransGen (Implies S) j k} := fun j ↦
    Set.mem_ofPred_eq.mpr .refl
  obtain ⟨τ, hτ, hτT⟩ := exists_models_forall_apply_eq hS
    (fun h₀ ↦ not_satisfiable_of_empty_mem h₀ h) h.not_reflTransGen_implies_negate
    ⟨hT.closed, hT.consistent⟩
  have ha : τ a.1 = a.2 := hτT a (Set.mem_union_left _ (Set.mem_union_right _ (hrefl a)))
  have hb : τ b.negate.1 = b.negate.2 := hτT b.negate (Set.mem_union_right _ (hrefl b.negate))
  rcases satisfies_insert.1 (hab.satisfies hτ) with h' | h'
  · exact apply_negate_fst_eq_negate_snd_iff.1 h' ha
  · exact apply_negate_fst_eq_negate_snd_iff.1 hb (satisfies_singleton.1 h')

/-- A satisfiable clause set {lean}`S` of width at most two entails the unit clause $`\{l\}` exactly
when there is a chain from $`\neg l` to {lean}`l`. -/
theorem Satisfiable.entails_singleton_iff (h : Satisfiable S) (hS : ∀ C ∈ S, C.card ≤ 2)
    (l : Literal V) :
    Entails S {l} ↔ ReflTransGen (Implies S) l.negate l := by
  simpa [Finset.pair_eq_singleton] using h.entails_pair_iff hS l.negate l

end TauCeti.Propositional
