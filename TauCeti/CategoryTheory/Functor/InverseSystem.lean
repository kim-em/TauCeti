/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitions of inverse systems

An inverse system indexed by a preorder $`\iota` is a functor $`F : \iota^{\mathrm{op}} \to C`; for
$`i \le j` its transition is
$`F(\operatorname{homOfLE}(h)^{\mathrm{op}}) : F(\operatorname{op}(j)) \longrightarrow F(\operatorname{op}(i))`
(the image under $`F` of {name}`CategoryTheory.homOfLE`). Towers are the case $`\iota = \mathbb{N}`.
This file records two facts used to manipulate transitions without unfolding the index category:
composite transitions compose, and the transitions out of two equal terms of a product agree, which
absorbs index arithmetic such as $`n + 1 + k = n + (k + 1)`. For towers, it also names the composite
transitions $`F^{n+k} \longrightarrow F^n`, records that composite transitions of a tower with
epimorphic, monomorphic or invertible transitions are again of that kind, and shifts a tower by
dropping its first terms.

## Main declarations

* {forward}`CategoryTheory.Functor.map_homOfLE_op_comp_map_homOfLE_op`: transitions compose.
* {forward}`CategoryTheory.Functor.π_comp_map_homOfLE_op_congr`: a projection from the product of
  the terms followed by a transition depends only on the index of the projection, not on how it is
  written.
* {forward}`CategoryTheory.Functor.towerIter`: the composite transition
  $`F^{n+k} \longrightarrow F^n` of a tower.
* {forward}`CategoryTheory.Functor.map_homOfLE_op_mem`: a multiplicative morphism property
  containing the transitions of a tower contains its composite transitions.
* {forward}`CategoryTheory.Functor.epi_map_homOfLE_op`,
  {forward}`CategoryTheory.Functor.mono_map_homOfLE_op`,
  {forward}`CategoryTheory.Functor.isIso_map_homOfLE_op`: the composite transitions of a tower with
  epimorphic, monomorphic or invertible transitions are epimorphisms, monomorphisms or isomorphisms.
* {forward}`CategoryTheory.Functor.towerShift`, {forward}`CategoryTheory.Functor.towerShiftMap`: the
  shifted tower $`r \mapsto F^{s+r}`, and the morphism of shifted towers
  $`(r \mapsto F^{s+1+r}) \longrightarrow (r \mapsto F^{s+r})` given by the transitions.
-/

public section

namespace CategoryTheory

open Limits Opposite

namespace Functor

variable {C : Type*} [Category* C] {ι : Type*} [Preorder ι] (F : ιᵒᵖ ⥤ C)

/-- The transitions of an inverse system compose: for $`i \le j \le k`, the transition
$`F k \longrightarrow F j` followed by $`F j \longrightarrow F i` is the transition
$`F k \longrightarrow F i`. -/
@[reassoc]
lemma map_homOfLE_op_comp_map_homOfLE_op {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    F.map (homOfLE hjk).op ≫ F.map (homOfLE hij).op = F.map (homOfLE (hij.trans hjk)).op := by
  rw [← F.map_comp, ← op_comp, homOfLE_comp]

/-- Projections from the product of the terms of an inverse system to two equal terms, followed by
the transitions to a fixed term, agree. This absorbs index arithmetic such as
$`n + 1 + k = n + (k + 1)`, which does not hold definitionally. -/
lemma π_comp_map_homOfLE_op_congr [HasProduct fun i : ι ↦ F.obj (op i)] {n i j : ι} (h : i = j)
    (hi : n ≤ i) (hj : n ≤ j) :
    Pi.π (fun i : ι ↦ F.obj (op i)) i ≫ F.map (homOfLE hi).op =
      Pi.π (fun i : ι ↦ F.obj (op i)) j ≫ F.map (homOfLE hj).op := by
  subst h
  rfl

/-- If a multiplicative morphism property contains the transitions $`F^{m+1} \longrightarrow F^m` of
a tower for $`n \le m < k`, it contains the composite transition $`F^k \longrightarrow F^n`. -/
lemma map_homOfLE_op_mem {F : ℕᵒᵖ ⥤ C} (W : MorphismProperty C) [W.IsMultiplicative] {n k : ℕ}
    (h : n ≤ k) (hF : ∀ m, n ≤ m → m < k → W (F.map (homOfLE (Nat.le_succ m)).op)) :
    W (F.map (homOfLE h).op) := by
  induction k, h using Nat.le_induction with
  | base => simpa using W.id_mem (F.obj (op n))
  | succ k hnk ih =>
    rw [← F.map_homOfLE_op_comp_map_homOfLE_op hnk (Nat.le_succ k)]
    exact W.comp_mem _ _ (hF k hnk (Nat.lt_succ_self k))
      (ih fun m hnm hmk ↦ hF m hnm (hmk.trans (Nat.lt_succ_self k)))

/-- The composite transitions of a tower with epimorphic transitions are epimorphisms. -/
lemma epi_map_homOfLE_op {F : ℕᵒᵖ ⥤ C} (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op))
    {n k : ℕ} (h : n ≤ k) : Epi (F.map (homOfLE h).op) :=
  map_homOfLE_op_mem (MorphismProperty.epimorphisms C) h fun m _ _ ↦ hF m

/-- The composite transitions of a tower with monomorphic transitions are monomorphisms. -/
lemma mono_map_homOfLE_op {F : ℕᵒᵖ ⥤ C} (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_succ n)).op))
    {n k : ℕ} (h : n ≤ k) : Mono (F.map (homOfLE h).op) :=
  map_homOfLE_op_mem (MorphismProperty.monomorphisms C) h fun m _ _ ↦ hF m

/-- The composite transitions of a tower with invertible transitions are isomorphisms. -/
lemma isIso_map_homOfLE_op {F : ℕᵒᵖ ⥤ C} (hF : ∀ n, IsIso (F.map (homOfLE (Nat.le_succ n)).op))
    {n k : ℕ} (h : n ≤ k) : IsIso (F.map (homOfLE h).op) :=
  map_homOfLE_op_mem (MorphismProperty.isomorphisms C) h fun m _ _ ↦ hF m

/-- The composite transition $`i^r : A^{s+r} \longrightarrow A^s` of a tower. -/
abbrev towerIter (A : ℕᵒᵖ ⥤ C) (s r : ℕ) : A.obj (op (s + r)) ⟶ A.obj (op s) :=
  A.map (homOfLE (Nat.le_add_right s r)).op

/-- The composite $`A^{s+r+1} \longrightarrow A^{s+r} \longrightarrow A^s` is $`i^{r+1}`. -/
lemma towerIter_succ (A : ℕᵒᵖ ⥤ C) (s r : ℕ) :
    A.map (homOfLE (Nat.le_succ (s + r))).op ≫ A.towerIter s r = A.towerIter s (r + 1) :=
  A.map_homOfLE_op_comp_map_homOfLE_op _ _

/-- The tower $`r \mapsto A^{s+r}`: the tower {lean}`A` with its first {lean}`s` terms dropped. It
is reducible so that its terms are the $`A^{s+r}` for instance search and unification;
{tactic}`simp` puts its transitions in the form {lean}`A.map (homOfLE _).op`
({forward}`towerShift_map`). -/
abbrev towerShift (A : ℕᵒᵖ ⥤ C) (s : ℕ) : ℕᵒᵖ ⥤ C where
  obj r := A.obj (op (s + r.unop))
  map f := A.map (homOfLE (Nat.add_le_add_left (leOfHom f.unop) s)).op
  map_id _ := by simp
  map_comp _ _ := (A.map_homOfLE_op_comp_map_homOfLE_op _ _).symm

/-- The terms of the shifted tower are the terms $`A^{s+r}`. -/
@[simp]
lemma towerShift_obj (A : ℕᵒᵖ ⥤ C) (s : ℕ) (r : ℕᵒᵖ) :
    (A.towerShift s).obj r = A.obj (op (s + r.unop)) :=
  (rfl)

/-- The transitions of the shifted tower are the transitions $`A^{s+r'} \longrightarrow A^{s+r}`. -/
@[simp]
lemma towerShift_map (A : ℕᵒᵖ ⥤ C) (s : ℕ) {r r' : ℕᵒᵖ} (f : r ⟶ r') :
    (A.towerShift s).map f = A.map (homOfLE (Nat.add_le_add_left (leOfHom f.unop) s)).op :=
  (rfl)

/-- The morphism of towers $`(r \mapsto A^{s+1+r}) \longrightarrow (r \mapsto A^{s+r})` given by the
transitions of {lean}`A`. -/
def towerShiftMap (A : ℕᵒᵖ ⥤ C) (s : ℕ) : A.towerShift (s + 1) ⟶ A.towerShift s where
  app r := A.map (homOfLE (Nat.add_le_add_right (Nat.le_succ s) r.unop)).op
  naturality _ _ _ := (A.map_homOfLE_op_comp_map_homOfLE_op _ _).trans
    (A.map_homOfLE_op_comp_map_homOfLE_op _ _).symm

/-- The components of {name}`towerShiftMap` are the transitions
$`A^{s+1+r} \longrightarrow A^{s+r}`. -/
@[simp]
lemma towerShiftMap_app (A : ℕᵒᵖ ⥤ C) (s : ℕ) (r : ℕᵒᵖ) :
    (A.towerShiftMap s).app r =
      A.map (homOfLE (Nat.add_le_add_right (Nat.le_succ s) r.unop)).op :=
  (rfl)

end Functor

end CategoryTheory
