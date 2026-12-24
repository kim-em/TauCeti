/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Fintype.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Subsets with and without a given element

The finite sets of $`\alpha` split into those avoiding a given element $`a` and those containing it.
Both kinds are indexed by the finite sets $`S` of the other elements {forward_lean}`{b // b ≠ a}`:
the first by $`S` itself, read in $`\alpha`, and the second by $`S` with $`a` inserted. This splits
a cube indexed by {forward_lean}`Finset α` into its two faces in the direction of $`a`.

## Main definitions

* {forward}`Finset.subtypeNeSumEquiv` applied to $`a`: the equivalence
  $`\operatorname{Finset}\{b \mid b \ne a\} \oplus \operatorname{Finset}\{b \mid b \ne a\} \simeq \operatorname{Finset}(\alpha)`
  sending $`S` on the left to
  {forward_lean}`(S : Finset {b // b ≠ a}).map (Function.Embedding.subtype _)` and $`S` on the right
  to {forward_lean}`insert a ((S : Finset {b // b ≠ a}).map (Function.Embedding.subtype _))`.
* {forward}`Finset.insertMapSubtypeNeOrderEmbedding` applied to $`a`: the order embedding
  {forward_lean}`fun S : Finset {b // b ≠ a} ↦ insert a (S.map (Function.Embedding.subtype _))` of
  $`\operatorname{Finset}\{b \mid b \ne a\}` into {forward_lean}`Finset α`.
* {forward}`Finset.subtypeNeEquivErase` applied to $`hi`: for $`i \in s`, the equivalence
  $`\{j : s \mid j \ne \langle i, hi \rangle\} \simeq \operatorname{erase}(s, i)` between the
  elements of $`s` other than $`i` and the elements of $`\operatorname{erase}(s, i)`, evaluated by
  {forward}`Finset.subtypeNeEquivErase_apply_coe` and
  {forward}`Finset.subtypeNeEquivErase_symm_apply_coe`.

## Main results

* {forward}`Finset.insert_map_subtype_subset_insert_map_subtype_iff`,
  {forward}`Finset.map_subtype_subset_insert_map_subtype_iff`,
  {forward}`Finset.not_insert_map_subtype_subset_map_subtype`: inclusions between the two kinds of
  sets.
* {forward}`Finset.ordConnected_range_mapEmbedding_subtype_ne`,
  {forward}`Finset.ordConnected_range_insertMapSubtypeNeOrderEmbedding`: every finite set between
  two sets of the same kind is of that kind.
* {forward}`Fintype.prod_finset_eq_prod_map_subtype_mul_prod_insert`: a product over all finite sets
  of $`\alpha` is the product over the sets avoiding $`a` times the product over the sets containing
  $`a`.
-/

public section

open Function

namespace Finset

variable {α : Type*} [DecidableEq α] {a : α}

/-- Inserting {lean}`a` reflects inclusion of finite sets of the other elements. -/
theorem insert_map_subtype_subset_insert_map_subtype_iff {S T : Finset {b // b ≠ a}} :
    insert a (S.map (Embedding.subtype _)) ⊆ insert a (T.map (Embedding.subtype _)) ↔ S ⊆ T := by
  rw [insert_subset_insert_iff (S.notMem_map_subtype_of_not_property (not_not_intro rfl)),
    map_subset_map]

/-- A finite set of the other elements lies in {lean}`T` with {lean}`a` inserted exactly when it
lies in {lean}`T`. -/
@[simp]
theorem map_subtype_subset_insert_map_subtype_iff {S T : Finset {b // b ≠ a}} :
    S.map (Embedding.subtype _) ⊆ insert a (T.map (Embedding.subtype _)) ↔ S ⊆ T := by
  rw [subset_insert_iff_of_notMem (S.notMem_map_subtype_of_not_property (not_not_intro rfl)),
    map_subset_map]

/-- A finite set containing {lean}`a` never lies in a finite set of the other elements. -/
@[simp]
theorem not_insert_map_subtype_subset_map_subtype {S T : Finset {b // b ≠ a}} :
    ¬insert a (S.map (Embedding.subtype _)) ⊆ T.map (Embedding.subtype _) :=
  fun h ↦ T.notMem_map_subtype_of_not_property (not_not_intro rfl) (h (mem_insert_self a _))

variable (a)

/-- The finite sets $`S` of the other elements with {lean}`a` inserted, as an order embedding into
the finite sets of {lean}`α`. -/
-- The body is exposed so that a family of types indexed by `Finset α`, evaluated at
-- `insertMapSubtypeNeOrderEmbedding a S`, unfolds to the family at the set itself.
@[expose]
def insertMapSubtypeNeOrderEmbedding : Finset {b // b ≠ a} ↪o Finset α :=
  OrderEmbedding.ofMapLEIff (fun S ↦ insert a (S.map (Embedding.subtype _)))
    fun _ _ ↦ insert_map_subtype_subset_insert_map_subtype_iff

@[simp]
theorem insertMapSubtypeNeOrderEmbedding_apply (S : Finset {b // b ≠ a}) :
    insertMapSubtypeNeOrderEmbedding a S = insert a (S.map (Embedding.subtype _)) :=
  (rfl)

omit [DecidableEq α] in
/-- Every finite set between two finite sets avoiding {lean}`a` avoids {lean}`a`, so it is a finite
set of the other elements. -/
theorem ordConnected_range_mapEmbedding_subtype_ne :
    (Set.range (mapEmbedding (Embedding.subtype (· ≠ a)))).OrdConnected := by
  classical
  refine ⟨?_⟩
  rintro _ - _ ⟨T, rfl⟩ U ⟨-, hU⟩
  refine ⟨U.subtype (· ≠ a), ?_⟩
  have ha : a ∉ U := fun ha ↦ (mem_map.1 (hU ha)).elim fun b hb ↦ b.property hb.2
  rw [mapEmbedding_apply, subtype_map, filter_ne', erase_eq_of_notMem ha]

/-- Every finite set between two finite sets containing {lean}`a` contains {lean}`a`, so it is a
finite set of the other elements with {lean}`a` inserted. -/
theorem ordConnected_range_insertMapSubtypeNeOrderEmbedding :
    (Set.range (insertMapSubtypeNeOrderEmbedding a)).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨S, rfl⟩ _ - U ⟨hU, -⟩
  refine ⟨U.subtype (· ≠ a), ?_⟩
  have ha : a ∈ U := hU (mem_insert_self _ _)
  rw [insertMapSubtypeNeOrderEmbedding_apply, subtype_map, filter_ne', insert_erase ha]

/-- *Finite sets with and without {lean}`a`.* The finite sets of {lean}`α` are the finite sets $`S`
of the other elements, read in {lean}`α`, together with these sets with {lean}`a` inserted. -/
-- The body is exposed so that a family of types indexed by `Finset α`, evaluated at
-- `subtypeNeSumEquiv a (.inl S)` or `subtypeNeSumEquiv a (.inr S)`, unfolds to the family at the
-- set itself, as reindexing products of such families requires.
@[expose]
def subtypeNeSumEquiv : Finset {b // b ≠ a} ⊕ Finset {b // b ≠ a} ≃ Finset α where
  toFun := Sum.elim (fun S ↦ S.map (Embedding.subtype _))
    fun S ↦ insert a (S.map (Embedding.subtype _))
  invFun T := if a ∈ T then .inr (T.subtype (· ≠ a)) else .inl (T.subtype (· ≠ a))
  left_inv := by
    rintro (S | S) <;> simp only [Sum.elim_inl, Sum.elim_inr,
      S.notMem_map_subtype_of_not_property (not_not_intro rfl), mem_insert_self, ite_true,
      ite_false, Sum.inl.injEq, Sum.inr.injEq] <;>
      ext ⟨b, hb⟩ <;> simp [hb]
  right_inv T := by
    have hT : (T.subtype (· ≠ a)).map (Embedding.subtype _) = T.erase a := by
      rw [subtype_map, filter_ne']
    by_cases ha : a ∈ T <;> simp [ha, hT, erase_eq_of_notMem]

@[simp]
theorem subtypeNeSumEquiv_inl (S : Finset {b // b ≠ a}) :
    subtypeNeSumEquiv a (.inl S) = S.map (Embedding.subtype _) :=
  (rfl)

@[simp]
theorem subtypeNeSumEquiv_inr (S : Finset {b // b ≠ a}) :
    subtypeNeSumEquiv a (.inr S) = insert a (S.map (Embedding.subtype _)) :=
  (rfl)

/-- The inverse of {lean}`Finset.subtypeNeSumEquiv a` sends {lean}`T` to its elements other than
{lean}`a`, on the right if $`a \in T` and on the left otherwise. -/
theorem subtypeNeSumEquiv_symm_apply (T : Finset α) :
    (subtypeNeSumEquiv a).symm T =
      if a ∈ T then .inr (T.subtype (· ≠ a)) else .inl (T.subtype (· ≠ a)) :=
  (rfl)

section Erase

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}

/-- The elements of {lean}`s` other than $`i \in s` are the elements of {lean}`s.erase i`.

This is an {name (full := Lean.Parser.Command.abbrev)}`abbrev` so that
{name (scope := "Mathlib.MeasureTheory.MeasurableSpace.Embedding")}`MeasurableEquiv.piCongrLeft`
along it, whose domain is $`\forall b, \alpha(\operatorname{subtypeNeEquivErase}(hi)(b))`, matches
$`\forall j : \{j : s \mid j \ne \langle i, hi \rangle\}, \alpha(j)` at reducible transparency, as
{name (scope := "TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt")}`MeasurableEquiv.piFinsetSplitAt`
and {tactic}`simp` need. -/
abbrev subtypeNeEquivErase (hi : i ∈ s) : {j : s // j ≠ ⟨i, hi⟩} ≃ s.erase i where
  toFun j := ⟨j.val.val, Finset.mem_erase.2 ⟨fun h ↦ j.property (Subtype.ext h), j.val.property⟩⟩
  invFun j := ⟨⟨j.val, Finset.mem_of_mem_erase j.property⟩, fun h ↦
    Finset.ne_of_mem_erase j.property (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Not `@[simp]`: `simp` sees through the reducible `Finset.subtypeNeEquivErase` and closes these
-- two evaluations with `Equiv.coe_fn_mk` and `Equiv.symm_mk`.
/-- {lean}`Finset.subtypeNeEquivErase hi` keeps the underlying element of {lean}`ι`. -/
theorem subtypeNeEquivErase_apply_coe (hi : i ∈ s) (j : {j : s // j ≠ ⟨i, hi⟩}) :
    (subtypeNeEquivErase hi j : ι) = j :=
  (rfl)

/-- The inverse of {lean}`Finset.subtypeNeEquivErase hi` keeps the underlying element of {lean}`ι`.
-/
theorem subtypeNeEquivErase_symm_apply_coe (hi : i ∈ s) (j : s.erase i) :
    ((subtypeNeEquivErase hi).symm j : s) = ⟨j, Finset.mem_of_mem_erase j.property⟩ :=
  (rfl)

end Erase

end Finset

namespace Fintype

variable {α M : Type*} [DecidableEq α] [Fintype α] [CommMonoid M]

/-- A product over the finite sets of {lean}`α` is the product over the sets avoiding {lean}`a`,
which are the finite sets $`S` of the other elements, times the product over the sets containing
{lean}`a`, which are these sets $`S` with {lean}`a` inserted. -/
@[to_additive /-- A sum over the finite sets of {lean}`α` is the sum over the sets avoiding
{lean}`a`, which are the finite sets $`S` of the other elements, plus the sum over the sets
containing {lean}`a`, which are these sets $`S` with {lean}`a` inserted. -/]
theorem prod_finset_eq_prod_map_subtype_mul_prod_insert (a : α) (f : Finset α → M) :
    ∏ T, f T = (∏ S : Finset {b // b ≠ a}, f (S.map (Embedding.subtype _))) *
      ∏ S : Finset {b // b ≠ a}, f (insert a (S.map (Embedding.subtype _))) := by
  rw [← (Finset.subtypeNeSumEquiv a).prod_comp, prod_sum_type]
  simp

end Fintype
