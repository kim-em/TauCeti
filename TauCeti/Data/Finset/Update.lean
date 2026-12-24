/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Finset.Update
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Range
import Mathlib.Basic.Finite.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating a function updated on a finite set

Mathlib's {name}`Function.updateFinset` applied to $`x`, $`s` and $`y` replaces the values of $`x`
on the finite set $`s` by those of $`y`. This file evaluates it at a single index: inside $`s` it
takes the value of $`y` ({forward}`Function.updateFinset_apply_of_mem`), and outside $`s` the value
of $`x` ({forward}`Function.updateFinset_apply_of_notMem`). A function $`z` agreeing with $`x` off
$`s` is the update of $`x` on $`s` by its own restriction to $`s`
({forward}`Function.updateFinset_restrict_of_eqOn_compl`), and two functions agreeing off $`s` have
the same updates on $`s` ({forward}`Function.updateFinset_eq_of_eqOn_compl`). Updating commutes with
pointwise suprema and infima and preserves pointwise inequalities
({forward}`Function.updateFinset_sup`, {forward}`Function.updateFinset_inf`,
{forward}`Function.updateFinset_mono`). Updating a point of a pi-type closed interval by values in
the coordinate intervals stays in the interval ({forward}`Function.updateFinset_mem_Icc`). Hence,
over a finite codomain, the functions agreeing with a given one off a finite set $`s` form a finite
set, the range of the updates ({forward}`Finset.finite_setOf_forall_notMem_eq`), which only depends
on the given function off $`s` ({forward}`Finset.setOf_forall_notMem_eq_congr`), and sums over this
set are sums over the values placed in $`s` ({forward}`Finset.sum_toFinset_setOf_forall_notMem_eq`).
Updating {name}`Finset.piecewise` applied to $`s`, $`f` and $`g` at an index outside $`s` by its own
value changes nothing ({forward}`Finset.update_piecewise_self_of_notMem`). Changing the value at
$`i` from $`c` to $`d` maps the functions with value $`c` at $`i` bijectively onto those with value
$`d` at $`i` ({forward}`Finset.prod_filter_apply_eq_update`). Updating a function at $`i` to a
nonzero value removes $`i` from its zeros in a finset $`s` and leaves the other zeros unchanged
({forward}`Finset.filter_update_eq_zero`), the finset form of Mathlib's
{name (scope := "Mathlib.Algebra.Notation.Support")}`Function.support_update_of_ne_zero`. Updating
$`f` at a member $`i` of $`s` changes the multiset of its values on $`s` by trading the old value at
$`i` for the new one
({forward}`Finset.val_map_update_of_mem`). Over a finite index type, a map on dependent functions
that does not change under an update at one index is constant
({forward}`Function.apply_eq_apply_of_forall_update_eq`).
-/

public section

namespace Function

section Apply

variable {ι : Type*} {π : ι → Sort*} [DecidableEq ι] {x : ∀ i, π i} {s : Finset ι}
  {y : ∀ i : s, π i} {i : ι}

/-- Inside {lean}`s`, a function updated on {lean}`s` takes the new value. -/
@[simp]
theorem updateFinset_apply_of_mem (hi : i ∈ s) : updateFinset x s y i = y ⟨i, hi⟩ :=
  by simp [updateFinset_def, hi]

/-- Outside {lean}`s`, a function updated on {lean}`s` keeps its old value. -/
@[simp]
theorem updateFinset_apply_of_notMem (hi : i ∉ s) : updateFinset x s y i = x i :=
  by simp [updateFinset_def, hi]

/-- Updating a function in a pi-type closed interval {lean}`Set.Icc lo hi` on a finite set {lean}`s`
by values lying in the corresponding coordinate intervals keeps it in {lean}`Set.Icc lo hi`. -/
theorem updateFinset_mem_Icc {π : ι → Type*} [∀ i, Preorder (π i)] {lo hi x : ∀ i, π i}
    {y : ∀ i : s, π i} (hx : x ∈ Set.Icc lo hi) (hy : ∀ i : s, y i ∈ Set.Icc (lo i) (hi i)) :
    updateFinset x s y ∈ Set.Icc lo hi := by
  have hcoord (i : ι) : updateFinset x s y i ∈ Set.Icc (lo i) (hi i) := by
    by_cases hi : i ∈ s
    · rw [updateFinset_apply_of_mem hi]
      exact hy ⟨i, hi⟩
    · rw [updateFinset_apply_of_notMem hi]
      exact ⟨hx.1 i, hx.2 i⟩
  exact ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2⟩

end Apply

variable {I : Type*} {π : I → Type*} [DecidableEq I] (Λ : Finset I)

/-- Updating on a finite set commutes with pointwise suprema. -/
theorem updateFinset_sup [∀ i, SemilatticeSup (π i)]
    (ω η : ∀ i, π i) (a b : ∀ i : Λ, π i) :
    updateFinset (ω ⊔ η) Λ (a ⊔ b) = updateFinset ω Λ a ⊔ updateFinset η Λ b := by
  ext i
  by_cases hi : i ∈ Λ <;> simp [updateFinset, hi]

/-- Updating on a finite set commutes with pointwise infima. -/
theorem updateFinset_inf [∀ i, SemilatticeInf (π i)]
    (ω η : ∀ i, π i) (a b : ∀ i : Λ, π i) :
    updateFinset (ω ⊓ η) Λ (a ⊓ b) = updateFinset ω Λ a ⊓ updateFinset η Λ b := by
  ext i
  by_cases hi : i ∈ Λ <;> simp [updateFinset, hi]

/-- Updating on a finite set is monotone in the function and in the new values. -/
theorem updateFinset_mono [∀ i, Preorder (π i)]
    {ω η : ∀ i, π i} {a b : ∀ i : Λ, π i} (hω : ω ≤ η) (hab : a ≤ b) :
    updateFinset ω Λ a ≤ updateFinset η Λ b := by
  intro i
  by_cases hi : i ∈ Λ
  · simpa [updateFinset, hi] using hab ⟨i, hi⟩
  · simpa [updateFinset, hi] using hω i

variable {ι : Type*} {π : ι → Type*} [DecidableEq ι] {x z : ∀ i, π i} {s : Finset ι}

/-- A function {lean}`z` agreeing with {lean}`x` off {lean}`s` is the update of {lean}`x` on
{lean}`s` by the restriction of {lean}`z` to {lean}`s`. Mathlib's
{name}`Function.updateFinset_restrict` is the case $`z = x`. -/
theorem updateFinset_restrict_of_eqOn_compl (h : ∀ i ∉ s, z i = x i) :
    updateFinset x s (s.restrict z) = z := by
  ext i
  by_cases hi : i ∈ s
  · rw [updateFinset_apply_of_mem hi, Finset.restrict_def]
  · rw [updateFinset_apply_of_notMem hi, h i hi]

/-- The update of {lean}`x` on {lean}`s` does not see the values of {lean}`x` in {lean}`s`: two
functions agreeing off {lean}`s` have the same updates on {lean}`s`. -/
theorem updateFinset_eq_of_eqOn_compl (h : ∀ i ∉ s, x i = z i) :
    updateFinset x s = updateFinset z s := by
  ext y i
  by_cases hi : i ∈ s
  · rw [updateFinset_apply_of_mem hi, updateFinset_apply_of_mem hi]
  · rw [updateFinset_apply_of_notMem hi, updateFinset_apply_of_notMem hi, h i hi]

/-- On dependent functions with a finite domain, a map {lean}`F` whose value does not change under
an update at one point takes the same value at any two functions {lean}`x` and {lean}`z`. -/
theorem apply_eq_apply_of_forall_update_eq [Finite ι] {γ : Sort*} {F : (∀ i, π i) → γ}
    (h : ∀ x i y, F (update x i y) = F x) (x z : ∀ i, π i) : F x = F z := by
  cases nonempty_fintype ι
  -- Change the coordinates of `x` to those of `z` one index at a time.
  have hs (s : Finset ι) : F (s.piecewise z x) = F x := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i s _ ih => rw [Finset.piecewise_insert, h, ih]
  rw [← hs Finset.univ, Finset.piecewise_univ]

end Function

namespace Finset

variable {ι α : Type*}

/-- The set of functions agreeing with {lean}`ω` off {lean}`s` only depends on {lean}`ω` off
{lean}`s`. -/
theorem setOf_forall_notMem_eq_congr {s : Finset ι} {ω η : ι → α} (h : ∀ i ∉ s, ω i = η i) :
    {x : ι → α | ∀ i ∉ s, x i = ω i} = {x | ∀ i ∉ s, x i = η i} := by
  ext x
  exact forall₂_congr fun i hi ↦ by rw [h i hi]

/-- Updating {lean}`s.piecewise f g` at an index $`i \notin s` by its own value {lean}`g i` changes
nothing. -/
@[simp]
theorem update_piecewise_self_of_notMem {π : ι → Sort*} [DecidableEq ι] (s : Finset ι)
    [∀ j, Decidable (j ∈ s)] (f g : ∀ j, π j) {i : ι} (hi : i ∉ s) :
    Function.update (s.piecewise f g) i (g i) = s.piecewise f g := by
  rw [s.update_piecewise_of_notMem f g hi, Function.update_eq_self]

/-- Over a finite pi type,
{lean}`∏ x with x i = c, f (Function.update x i d) = ∏ x with x i = d, f x`: the map
{lean}`(Function.update · i d : (∀ j, π j) → ∀ j, π j)` is a bijection from the functions with
$`x(i) = c` onto those with $`x(i) = d`. -/
@[to_additive /-- Over a finite pi type,
$`\sum_{x,\ x(i) = c} f(\operatorname{update}(x, i, d)) = \sum_{x,\ x(i) = d} f(x)`: the map
{lean}`(Function.update · i d : (∀ j, π j) → ∀ j, π j)` is a bijection from the functions with
$`x(i) = c` onto those with $`x(i) = d`. -/]
theorem prod_filter_apply_eq_update {π : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (π j)] [∀ j, DecidableEq (π j)] {M : Type*} [CommMonoid M]
    (f : (∀ j, π j) → M) (i : ι) (c d : π i) :
    ∏ x with x i = c, f (Function.update x i d) = ∏ x with x i = d, f x := by
  refine prod_nbij' (Function.update · i d) (Function.update · i c) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro x _
    simp
  · intro x _
    simp
  · intro x hx
    rw [mem_filter] at hx
    rw [Function.update_idem, ← hx.2, Function.update_eq_self]
  · intro x hx
    rw [mem_filter] at hx
    rw [Function.update_idem, ← hx.2, Function.update_eq_self]

/-- Updating a function {lean}`f` at {lean}`i` to a nonzero value removes {lean}`i` from its zeros
in {lean}`s`. -/
theorem filter_update_eq_zero {M : Type*} [DecidableEq ι] [Zero M] [DecidableEq M] (s : Finset ι)
    (f : ι → M) (i : ι) {a : M} (ha : a ≠ 0) :
    {j ∈ s | Function.update f i a j = 0} = {j ∈ s | f j = 0}.erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [ha]
  · simp [hj]

/-- If $`i \in s`, the multiset of values on {lean}`s` after updating {lean}`f` at {lean}`i`
consists of the values on {lean}`s.erase i` together with one copy of the new value. -/
theorem val_map_update_of_mem [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (f : ι → α) (a : α) :
    s.val.map (Function.update f i a) = (s.erase i).val.map f + {a} := by
  rw [Multiset.add_comm, Multiset.singleton_add]
  refine (Multiset.map_eq_cons _ _ _ _).mp ⟨i, mem_val.mpr hi, Function.update_self .., ?_⟩
  exact Multiset.map_congr (erase_val _ _).symm fun j hj ↦
    Function.update_of_ne (mem_erase.mp (mem_val.mp hj)).1 _ _

variable [Finite α]

/-- Over a finite codomain, the functions agreeing with {lean}`ω` off a finite set {lean}`s` form a
finite set: each of them is the update of {lean}`ω` on {lean}`s` by its own restriction to
{lean}`s`. -/
theorem finite_setOf_forall_notMem_eq (s : Finset ι) (ω : ι → α) :
    {x : ι → α | ∀ i ∉ s, x i = ω i}.Finite := by
  classical
  exact (Set.finite_range (Function.updateFinset ω s)).subset fun x hx ↦
    ⟨s.restrict x, Function.updateFinset_restrict_of_eqOn_compl hx⟩

/-- A sum over the functions agreeing with {lean}`ω` off a finite set {lean}`s` is a sum over the
values $`y : s \to \alpha` placed in {lean}`s`, through the update {lean}`Function.updateFinset ω s`
applied to $`y`. -/
theorem sum_toFinset_setOf_forall_notMem_eq [Fintype α] [DecidableEq ι] {M : Type*}
    [AddCommMonoid M] (s : Finset ι) (ω : ι → α) (f : (ι → α) → M) :
    ∑ x ∈ (s.finite_setOf_forall_notMem_eq ω).toFinset, f x =
      ∑ y : s → α, f (Function.updateFinset ω s y) := by
  symm
  refine sum_nbij' (fun y ↦ Function.updateFinset ω s y) (fun x ↦ s.restrict x) ?_ ?_ ?_ ?_
    fun _ _ ↦ rfl
  · exact fun y _ ↦ (Set.Finite.mem_toFinset _).2 fun i hi ↦
      Function.updateFinset_apply_of_notMem hi
  · exact fun _ _ ↦ mem_univ _
  · exact fun y _ ↦ Function.restrict_updateFinset ω y
  · exact fun x hx ↦
      Function.updateFinset_restrict_of_eqOn_compl ((Set.Finite.mem_toFinset _).1 hx)

end Finset
