/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.InfWord.CDR
public import TauCeti.GroupTheory.InfWord.Int
public import TauCeti.GroupTheory.LyndonLength.FreeGroup
import Mathlib.Order.Int.LeastGreatest
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduced $`\mathbb{Z}`-words and the free group

For $`\Lambda = \mathbb{Z}`, infinite words are finite words ({name}`TauCeti.InfWord.equivList`).
Unlike over a non-Archimedean group, every bounded nonempty set of integers has a greatest element,
so the partial multiplication $`\ast` is defined on all pairs of reduced $`\mathbb{Z}`-words
({forward}`TauCeti.InfWord.exists_isMul_of_isReduced_int`) and every reduced $`\mathbb{Z}`-word
admits a cyclic decomposition ({forward}`TauCeti.InfWord.CDR_int_eq`).

Consequently, the set $`R(\mathbb{Z}, X)` of all reduced $`\mathbb{Z}`-words forms the top element
{forward_lean (ns := TauCeti.InfWord)}`(⊤ : TauCeti.InfWord.ReducedSubgroup ℤ X)`, and its group
structure under $`\ast` is canonically isomorphic to {forward_lean}`FreeGroup X`
({forward}`TauCeti.InfWord.equivFreeGroup`), matching word length with {name}`FreeGroup.norm` and
{name}`TauCeti.LyndonLength.freeGroupNorm`.

## Main definitions

* {forward}`TauCeti.InfWord.ReducedSubgroup.instTopInt`: $`R(\mathbb{Z}, X)` as the largest subgroup
  {forward_lean (ns := TauCeti.InfWord)}`(⊤ : ReducedSubgroup ℤ X)` of reduced $`\mathbb{Z}`-words.
* {forward}`TauCeti.InfWord.equivFreeGroup`: the group isomorphism
  {forward_lean (ns := TauCeti.InfWord.IsMul)}`(⊤ : ReducedSubgroup ℤ X) ≃* FreeGroup X` sending
  $`w` to {forward_lean (ns := TauCeti.InfWord)}`FreeGroup.mk (w : InfWord ℤ X).toList` and having
  inverse $`g \mapsto` {name}`TauCeti.InfWord.ofList` of {name}`FreeGroup.toWord` of $`g`.

## Main results

* {forward}`TauCeti.InfWord.isCyclicallyReduced_ofList`,
  {forward}`TauCeti.InfWord.isCyclicallyReduced_toList`: compatibility of
  {name (full := TauCeti.InfWord.IsCyclicallyReduced)}`InfWord.IsCyclicallyReduced` with
  {name}`FreeGroup.IsCyclicallyReduced`.
* {forward}`TauCeti.InfWord.CDR_int_eq`:
  {forward_lean (ns := TauCeti.InfWord.IsMul)}`CDR ℤ X = {w | w.IsReduced}`.
* {forward}`TauCeti.InfWord.exists_isMul_of_isReduced_int`,
  {forward}`TauCeti.InfWord.isMul_ofList_reduce`,
  {forward}`TauCeti.InfWord.ReducedSubgroup.coe_mul_top`: $`u * v` is defined for all reduced
  $`\mathbb{Z}`-words $`u`, $`v` and equals {name}`TauCeti.InfWord.ofList` applied to
  {name}`FreeGroup.reduce` of the concatenation of {name}`TauCeti.InfWord.toList` of $`u` and of
  $`v`.
* {forward}`TauCeti.InfWord.toWord_equivFreeGroup`,
  {forward}`TauCeti.InfWord.coe_equivFreeGroup_symm_apply`,
  {forward}`TauCeti.InfWord.natCast_norm_equivFreeGroup`,
  {forward}`TauCeti.InfWord.comap_freeGroupNorm_equivFreeGroup`:
  {forward (full := TauCeti.InfWord.equivFreeGroup)}`equivFreeGroup` matches reduced words and word
  length with {name}`FreeGroup.toWord`, {name}`FreeGroup.norm`, and
  {name (full := TauCeti.LyndonLength.freeGroupNorm)}`LyndonLength.freeGroupNorm`.
* {forward}`TauCeti.InfWord.ReducedSubgroup.isFree_lyndonLength_int`,
  {forward}`TauCeti.InfWord.ReducedSubgroup.isRegular_lyndonLength_top`: word length on
  $`R(\mathbb{Z}, X)` is free (on every subgroup) and regular.

## References

* A. Myasnikov, V. Remeslennikov, D. Serbin, *Regular free length functions on Lyndon's free
  $`\mathbb{Z}[t]`-group $`F^{\mathbb{Z}[t]}`*, Contemp. Math. 378 (2005), 37–77, §3.1–3.2 (Example
  3.5) and §4.
-/

public section

namespace TauCeti

namespace InfWord

variable {X : Type*}

/-! ### Cyclically reduced $`\mathbb{Z}`-words and $`\operatorname{CDR}(\mathbb{Z}, X)` -/

/-- A list of letters is cyclically reduced as a $`\mathbb{Z}`-word if and only if it is cyclically
reduced in the sense of {name}`FreeGroup.IsCyclicallyReduced`. -/
@[simp]
theorem isCyclicallyReduced_ofList {L : List (X × Bool)} :
    (ofList L).IsCyclicallyReduced ↔ FreeGroup.IsCyclicallyReduced L := by
  rw [isCyclicallyReduced_iff_isReduced_append_self, ← ofList_append, isReduced_ofList,
    FreeGroup.isCyclicallyReduced_iff, FreeGroup.IsReduced, FreeGroup.IsReduced,
    List.isChain_append, and_self_left]

/-- A $`\mathbb{Z}`-word is cyclically reduced if and only if its list of letters is cyclically
reduced. -/
@[simp]
theorem isCyclicallyReduced_toList {w : InfWord ℤ X} :
    FreeGroup.IsCyclicallyReduced w.toList ↔ w.IsCyclicallyReduced := by
  rw [← isCyclicallyReduced_ofList, ofList_toList]

/-- Over $`\Lambda = \mathbb{Z}`,
{lean}`FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator w.toList)` and
{lean}`FreeGroup.reduceCyclically w.toList` give a cyclic decomposition of any reduced word
{lean}`w`. -/
theorem isCyclicDecomposition_ofList_conjugator_reduceCyclically [DecidableEq X]
    {w : InfWord ℤ X} (hw : w.IsReduced) :
    IsCyclicDecomposition w
      (ofList (FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator w.toList)))
      (ofList (FreeGroup.reduceCyclically w.toList)) := by
  refine isCyclicDecomposition_iff.2 ⟨isCyclicallyReduced_ofList.2
    (FreeGroup.reduceCyclically.isCyclicallyReduced (isReduced_toList.2 hw)), hw, ?_⟩
  rw [← ofList_invRev, FreeGroup.invRev_invRev, ← ofList_append, ← ofList_append,
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, ofList_toList]

/-- In any cyclic decomposition {lean}`IsCyclicDecomposition w c v` of a $`\mathbb{Z}`-word
{lean}`w`, {lean}`c = ofList (FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator w.toList))`
and {lean}`v = ofList (FreeGroup.reduceCyclically w.toList)`. -/
theorem IsCyclicDecomposition.eq_ofList_conjugator_and_reduceCyclically [DecidableEq X]
    {w c v : InfWord ℤ X} (h : IsCyclicDecomposition w c v) :
    c = ofList (FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator w.toList)) ∧
      v = ofList (FreeGroup.reduceCyclically w.toList) :=
  h.unique (isCyclicDecomposition_ofList_conjugator_reduceCyclically h.isReduced)

/-- Over $`\Lambda = \mathbb{Z}`, every reduced word admits a cyclic decomposition:
$`\operatorname{CDR}(\mathbb{Z}, X) = R(\mathbb{Z}, X)`. -/
@[simp]
theorem CDR_int_eq (X : Type*) : CDR ℤ X = {w : InfWord ℤ X | w.IsReduced} := by
  classical
  ext w
  exact ⟨isReduced_of_mem_CDR,
    fun hw => (isCyclicDecomposition_ofList_conjugator_reduceCyclically hw).mem_CDR⟩

theorem mem_CDR_int_iff {w : InfWord ℤ X} : w ∈ CDR ℤ X ↔ w.IsReduced := by
  simp

/-! ### Total multiplication on reduced $`\mathbb{Z}`-words and
{forward_lean (ns := TauCeti.InfWord)}`(⊤ : ReducedSubgroup ℤ X)` -/

/-- Over $`\Lambda = \mathbb{Z}`, the partial product $`u * v` is defined for every pair of reduced
words {lean}`u`, {lean}`v`. -/
theorem exists_isMul_of_isReduced_int {u v : InfWord ℤ X} (hu : u.IsReduced) (hv : v.IsReduced) :
    ∃ w, IsMul u v w :=
  (exists_isMul_iff hu hv).2 <|
    Int.exists_greatest_of_bdd ⟨u.length, fun _ h => h.2.1⟩
      ⟨0, le_rfl, u.length_nonneg, v.length_nonneg, by simp⟩

theorem mul_dom_of_isReduced_int {u v : InfWord ℤ X} (hu : u.IsReduced) (hv : v.IsReduced) :
    (u.mul v).Dom :=
  mul_dom_iff.2 (exists_isMul_of_isReduced_int hu hv)

/-- For $`\mathbb{Z}`-words, {lean}`IsMul u v w` turns $`\ast` into multiplication in
{lean}`FreeGroup X`. -/
theorem IsMul.mk_toList_mul {u v w : InfWord ℤ X} (h : IsMul u v w) :
    FreeGroup.mk u.toList * FreeGroup.mk v.toList = FreeGroup.mk w.toList := by
  obtain ⟨-, -, a, b, c, rfl, rfl, rfl, -⟩ := isMul_iff.1 h
  rw [toList_append, toList_inv, toList_append, toList_append, ← FreeGroup.mul_mk,
    ← FreeGroup.inv_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_assoc, inv_mul_cancel_left]

/-- For reduced $`\mathbb{Z}`-words {lean}`u` and {lean}`v`, $`u * v` is the $`\mathbb{Z}`-word of
{lean}`FreeGroup.reduce (u.toList ++ v.toList)`. -/
theorem isMul_ofList_reduce [DecidableEq X] {u v : InfWord ℤ X}
    (hu : u.IsReduced) (hv : v.IsReduced) :
    IsMul u v (ofList (FreeGroup.reduce (u.toList ++ v.toList))) := by
  obtain ⟨w, hw⟩ := exists_isMul_of_isReduced_int hu hv
  have hmk : FreeGroup.mk w.toList = FreeGroup.mk (FreeGroup.reduce (u.toList ++ v.toList)) := by
    rw [← hw.mk_toList_mul, FreeGroup.mul_mk, FreeGroup.reduce.self]
  have heq : w.toList = FreeGroup.reduce (u.toList ++ v.toList) :=
    (isReduced_toList.2 hw.isReduced).eq_of_mk_eq (FreeGroup.IsReduced.of_reduce_eq (by simp)) hmk
  rwa [← heq, ofList_toList]

theorem mul_eq_some_ofList_reduce [DecidableEq X] {u v : InfWord ℤ X}
    (hu : u.IsReduced) (hv : v.IsReduced) :
    u.mul v = Part.some (ofList (FreeGroup.reduce (u.toList ++ v.toList))) :=
  mul_eq_some_iff.2 (isMul_ofList_reduce hu hv)

/-- For $`\Lambda = \mathbb{Z}`, the set $`R(\mathbb{Z}, X)` of _all_ reduced $`\mathbb{Z}`-words is
closed under $`\ast`, forming the top element of {lean}`ReducedSubgroup ℤ X`. -/
instance ReducedSubgroup.instTopInt : Top (ReducedSubgroup ℤ X) where
  top :=
    { carrier := {w | w.IsReduced}
      mul_mem' := fun hu hv =>
        let ⟨w, hw⟩ := exists_isMul_of_isReduced_int hu hv
        ⟨w, hw.isReduced, hw⟩
      empty_mem' := isReduced_empty
      inv_mem' := IsReduced.inv }

@[simp]
theorem ReducedSubgroup.mem_top {w : InfWord ℤ X} :
    w ∈ (⊤ : ReducedSubgroup ℤ X) ↔ w.IsReduced :=
  Iff.rfl

@[simp]
theorem ReducedSubgroup.coe_top (X : Type*) :
    ((⊤ : ReducedSubgroup ℤ X) : Set (InfWord ℤ X)) = {w | w.IsReduced} :=
  (rfl)

instance ReducedSubgroup.instOrderTopInt : OrderTop (ReducedSubgroup ℤ X) where
  le_top H _ hw := mem_top.2 (H.isReduced_of_mem hw)

instance ReducedSubgroup.instBoundedOrderInt : BoundedOrder (ReducedSubgroup ℤ X) where

/-- In {lean}`⊤ : ReducedSubgroup ℤ X`, the product of {lean}`u` and {lean}`v` is the
$`\mathbb{Z}`-word of
{lean}`FreeGroup.reduce ((u : InfWord ℤ X).toList ++ (v : InfWord ℤ X).toList)`. -/
theorem ReducedSubgroup.coe_mul_top [DecidableEq X] (u v : (⊤ : ReducedSubgroup ℤ X)) :
    ((u * v : (⊤ : ReducedSubgroup ℤ X)) : InfWord ℤ X) =
      ofList (FreeGroup.reduce ((u : InfWord ℤ X).toList ++ (v : InfWord ℤ X).toList)) :=
  ReducedSubgroup.coe_mul_eq_iff.2
    (isMul_ofList_reduce (ReducedSubgroup.isReduced_coe _ u) (ReducedSubgroup.isReduced_coe _ v))

/-- Over $`\Lambda = \mathbb{Z}`, word length is a free Lyndon length function on every subgroup of
reduced $`\mathbb{Z}`-words. -/
theorem ReducedSubgroup.isFree_lyndonLength_int (H : ReducedSubgroup ℤ X) :
    H.lyndonLength.IsFree :=
  H.isFree_lyndonLength fun _ hw => mem_CDR_int_iff.2 (H.isReduced_of_mem hw)

/-! ### Group isomorphism with {forward_lean}`FreeGroup X` -/

/-- The group {lean}`⊤ : ReducedSubgroup ℤ X` of all reduced $`\mathbb{Z}`-words under $`\ast` is
canonically isomorphic to {lean}`FreeGroup X`, sending $`w` to
{forward_lean (ns := TauCeti.InfWord)}`FreeGroup.mk (w : InfWord ℤ X).toList` and having inverse
$`g \mapsto` {name}`TauCeti.InfWord.ofList` of {name}`FreeGroup.toWord` of $`g`. -/
noncomputable def equivFreeGroup (X : Type*) :
    (⊤ : ReducedSubgroup ℤ X) ≃* FreeGroup X :=
  MulEquiv.ofBijective
    ({ toFun := fun u => FreeGroup.mk (u : InfWord ℤ X).toList
       map_one' := by simp [ReducedSubgroup.coe_one, FreeGroup.one_eq_mk]
       map_mul' := fun u v =>
         ((⊤ : ReducedSubgroup ℤ X).isMul_coe_mul u v).mk_toList_mul.symm } :
      (⊤ : ReducedSubgroup ℤ X) →* FreeGroup X)
    ⟨fun u v h => Subtype.ext <| toList_injective <|
        (isReduced_toList.2 (ReducedSubgroup.isReduced_coe _ u)).eq_of_mk_eq
          (isReduced_toList.2 (ReducedSubgroup.isReduced_coe _ v)) h,
      fun g => by
        classical
        exact ⟨⟨ofList g.toWord,
          ReducedSubgroup.mem_top.2 (isReduced_ofList.2 FreeGroup.isReduced_toWord)⟩,
          by simp [FreeGroup.mk_toWord]⟩⟩

@[simp]
theorem equivFreeGroup_apply (u : (⊤ : ReducedSubgroup ℤ X)) :
    equivFreeGroup X u = FreeGroup.mk (u : InfWord ℤ X).toList :=
  (rfl)

/-- Under {name}`equivFreeGroup`, the reduced word {name}`FreeGroup.toWord` of the image of
{lean}`u` is {lean}`(u : InfWord ℤ X).toList`. -/
theorem toWord_equivFreeGroup [DecidableEq X] (u : (⊤ : ReducedSubgroup ℤ X)) :
    (equivFreeGroup X u).toWord = (u : InfWord ℤ X).toList := by
  rw [equivFreeGroup_apply, FreeGroup.toWord_mk,
    (isReduced_toList.2 (ReducedSubgroup.isReduced_coe _ u)).reduce_eq]

/-- The inverse of {name}`equivFreeGroup` sends {lean}`g : FreeGroup X` to the reduced
$`\mathbb{Z}`-word {lean}`ofList g.toWord`. -/
@[simp]
theorem coe_equivFreeGroup_symm_apply [DecidableEq X] (g : FreeGroup X) :
    ((equivFreeGroup X).symm g : InfWord ℤ X) = ofList g.toWord := by
  apply toList_injective
  rw [← toWord_equivFreeGroup, MulEquiv.apply_symm_apply, toList_ofList]

/-- {name}`equivFreeGroup` identifies the word length of a reduced $`\mathbb{Z}`-word with
{name}`FreeGroup.norm`. -/
theorem norm_equivFreeGroup [DecidableEq X] (u : (⊤ : ReducedSubgroup ℤ X)) :
    (equivFreeGroup X u).norm = (u : InfWord ℤ X).length.toNat := by
  rw [FreeGroup.norm, toWord_equivFreeGroup, length_toList]

/-- {name}`equivFreeGroup` preserves word length in $`\mathbb{Z}`. -/
theorem natCast_norm_equivFreeGroup [DecidableEq X] (u : (⊤ : ReducedSubgroup ℤ X)) :
    ((equivFreeGroup X u).norm : ℤ) = (u : InfWord ℤ X).length := by
  rw [norm_equivFreeGroup, Int.toNat_of_nonneg (u : InfWord ℤ X).length_nonneg]

theorem length_coe_equivFreeGroup_symm [DecidableEq X] (g : FreeGroup X) :
    ((equivFreeGroup X).symm g : InfWord ℤ X).length = g.norm := by
  simp [FreeGroup.norm]

/-- Pulling back {name}`LyndonLength.freeGroupNorm` along {name}`equivFreeGroup` yields word length
on {lean}`⊤ : ReducedSubgroup ℤ X`. -/
@[simp]
theorem comap_freeGroupNorm_equivFreeGroup [DecidableEq X] :
    (LyndonLength.freeGroupNorm X).comap (equivFreeGroup X : (⊤ : ReducedSubgroup ℤ X) →* _) =
      (⊤ : ReducedSubgroup ℤ X).lyndonLength := by
  ext u
  simpa using natCast_norm_equivFreeGroup u

/-- Pulling back word length on {lean}`⊤ : ReducedSubgroup ℤ X` along
{lean}`(equivFreeGroup X).symm` yields {name}`LyndonLength.freeGroupNorm`. -/
@[simp]
theorem comap_lyndonLength_top_equivFreeGroup_symm [DecidableEq X] :
    (⊤ : ReducedSubgroup ℤ X).lyndonLength.comap ((equivFreeGroup X).symm : FreeGroup X →* _) =
      LyndonLength.freeGroupNorm X := by
  ext g
  simpa using length_coe_equivFreeGroup_symm g

/-- Word length on the full group {lean}`⊤ : ReducedSubgroup ℤ X` of reduced $`\mathbb{Z}`-words is
a regular Lyndon length function. -/
theorem ReducedSubgroup.isRegular_lyndonLength_top (X : Type*) :
    (⊤ : ReducedSubgroup ℤ X).lyndonLength.IsRegular := by
  classical
  rw [← comap_freeGroupNorm_equivFreeGroup]
  exact LyndonLength.isRegular_freeGroupNorm.comap (equivFreeGroup X).surjective

end InfWord

end TauCeti
