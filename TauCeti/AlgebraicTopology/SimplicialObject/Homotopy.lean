/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Equality transport, full-subcategory descent, and homotopy equivalences of simplicial objects

This file develops the categorical calculus around Fabian Odermatt's combinatorial simplicial
homotopy {name}`CategoryTheory.SimplicialObject.Homotopy` and introduces combinatorial simplicial
homotopy equivalences {forward}`CategoryTheory.SimplicialObject.HomotopyEquiv`.

Because a combinatorial simplicial homotopy $`H` from $`f` to $`g` (a
{name (full := CategoryTheory.SimplicialObject.Homotopy)}`Homotopy`) is given purely by morphisms
components $`h_i \colon X_{[n]} \to Y_{[n+1]}` of $`H` and simplicial identities, it is preserved by
whiskering with an arbitrary (not necessarily additive) functor $`F \colon C \to D`
({name (full := CategoryTheory.SimplicialObject.Homotopy.whiskerRight)}`Homotopy.whiskerRight`) and
descends along any fully faithful functor
({forward (full := CategoryTheory.SimplicialObject.Homotopy.ofFullyFaithful)}`Homotopy.ofFullyFaithful`).
When $`C` is preadditive, the simplicial homotopy identities are affine-linear, so
{forward (full := CategoryTheory.SimplicialObject.Homotopy.symm)}`Homotopy.symm`,
{forward (full := CategoryTheory.SimplicialObject.Homotopy.trans)}`Homotopy.trans`, and
{forward (full := CategoryTheory.SimplicialObject.HomotopyEquiv.trans)}`HomotopyEquiv.trans` hold
directly via $`\operatorname{refl}(f)_i + \operatorname{refl}(g)_i - h_i` and
$`(h_1)_i + (h_2)_i - \operatorname{refl}(f)_i` without finite coproducts or idempotent
completeness.

## Main definitions and results

* {forward (full := CategoryTheory.SimplicialObject.Homotopy.ofEq)}`Homotopy.ofEq`,
  {forward (full := CategoryTheory.SimplicialObject.Homotopy.congrLeft)}`Homotopy.congrLeft`,
  {forward (full := CategoryTheory.SimplicialObject.Homotopy.congrRight)}`Homotopy.congrRight`:
  equality transport for simplicial homotopies.
* {forward (full := CategoryTheory.SimplicialObject.Homotopy.ofFullyFaithful)}`Homotopy.ofFullyFaithful`,
  {forward (full := CategoryTheory.SimplicialObject.Homotopy.fullyFaithfulEquiv)}`Homotopy.fullyFaithfulEquiv`:
  descent along fully faithful functors.
* {forward (full := CategoryTheory.SimplicialObject.Homotopy.symm)}`Homotopy.symm`,
  {forward (full := CategoryTheory.SimplicialObject.Homotopy.trans)}`Homotopy.trans`: symmetry and
  transitivity in any preadditive category.
* {forward (full := CategoryTheory.SimplicialObject.HomotopyEquiv)}`HomotopyEquiv`: combinatorial
  simplicial homotopy equivalences, with {name}`refl`, {name}`symm`, {tactic}`trans` (when $`C` is
  preadditive), {forward (full := CategoryTheory.SimplicialObject.HomotopyEquiv.ofIso)}`ofIso`,
  {forward (full := CategoryTheory.SimplicialObject.HomotopyEquiv.whiskerRight)}`whiskerRight`, and
  {forward (full := CategoryTheory.SimplicialObject.HomotopyEquiv.ofFullyFaithful)}`ofFullyFaithful`.

## References

* A. Dold and D. Puppe, _Homologie nicht-additiver Funktoren. Anwendungen_, Ann. Inst. Fourier 11
  (1961), 201–312, §1.15.
-/

public noncomputable section

universe v u v' u'

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial

namespace CategoryTheory.SimplicialObject

namespace Homotopy

variable {C : Type u} [Category.{v} C] {X Y : SimplicialObject C}

/-- Equal morphisms of simplicial objects are combinatorially simplicially homotopic via the
constant homotopy. -/
def ofEq {f g : X ⟶ Y} (h : f = g) : Homotopy f g := h ▸ refl f

/-- The components of {name}`Homotopy.ofEq` are the degeneracies followed by {lean}`f`. -/
@[simp] lemma ofEq_h {f g : X ⟶ Y} (h : f = g) {n : ℕ} (i : Fin (n + 1)) :
    (ofEq h).h i = X.σ i ≫ f.app (op ⦋n + 1⦌) := by subst h; rfl

/-- At {name}`rfl`, {name}`Homotopy.ofEq` is {name}`Homotopy.refl`. -/
@[simp] lemma ofEq_rfl (f : X ⟶ Y) : ofEq (rfl : f = f) = refl f := (rfl)

/-- Replace the source morphism of a combinatorial simplicial homotopy along an equality. -/
def congrLeft {f f' g : X ⟶ Y} (H : Homotopy f g) (h : f = f') : Homotopy f' g := h ▸ H

/-- Replacing the source morphism along an equality does not change the homotopy components. -/
@[simp] lemma congrLeft_h {f f' g : X ⟶ Y} (H : Homotopy f g) (h : f = f') {n : ℕ}
    (i : Fin (n + 1)) : (H.congrLeft h).h i = H.h i := by subst h; rfl

/-- Replace the target morphism of a combinatorial simplicial homotopy along an equality. -/
def congrRight {f g g' : X ⟶ Y} (H : Homotopy f g) (h : g = g') : Homotopy f g' := h ▸ H

/-- Replacing the target morphism along an equality does not change the homotopy components. -/
@[simp] lemma congrRight_h {f g g' : X ⟶ Y} (H : Homotopy f g) (h : g = g') {n : ℕ}
    (i : Fin (n + 1)) : (H.congrRight h).h i = H.h i := by subst h; rfl

section FullyFaithful

variable {D : Type u'} [Category.{v'} D] (F : C ⥤ D) [F.Full] [F.Faithful] {f g : X ⟶ Y}

/-- A combinatorial simplicial homotopy between whiskered morphisms descends along a fully faithful
functor. -/
def ofFullyFaithful
    (H : Homotopy (((whiskering C D).obj F).map f) (((whiskering C D).obj F).map g)) :
    Homotopy f g where
  h i := F.preimage (H.h i)
  h_zero_comp_δ_zero n := F.map_injective <| by
    simp only [Functor.map_comp, F.map_preimage, ← whiskering_obj_obj_δ,
      ← Functor.whiskerRight_app, ← Functor.whiskeringRight_obj_map]; exact H.h_zero_comp_δ_zero n
  h_last_comp_δ_last n := F.map_injective <| by
    simp only [Functor.map_comp, F.map_preimage, ← whiskering_obj_obj_δ,
      ← Functor.whiskerRight_app, ← Functor.whiskeringRight_obj_map]; exact H.h_last_comp_δ_last n
  h_succ_comp_δ_castSucc_of_lt i j hij := F.map_injective <| by
    simp only [Functor.map_comp, F.map_preimage, ← whiskering_obj_obj_δ]
    exact H.h_succ_comp_δ_castSucc_of_lt i j hij
  h_succ_comp_δ_castSucc_succ j := F.map_injective <| by
    simp only [Functor.map_comp, F.map_preimage, ← whiskering_obj_obj_δ]
    exact H.h_succ_comp_δ_castSucc_succ j
  h_castSucc_comp_δ_succ_of_lt i j hji := F.map_injective <| by
    simp only [Functor.map_comp, F.map_preimage, ← whiskering_obj_obj_δ]
    exact H.h_castSucc_comp_δ_succ_of_lt i j hji
  h_comp_σ_castSucc_of_le i j hij := F.map_injective <| by
    simp only [Functor.map_comp, F.map_preimage, ← whiskering_obj_obj_σ]
    exact H.h_comp_σ_castSucc_of_le i j hij
  h_comp_σ_succ_of_lt i j hji := F.map_injective <| by
    simp only [Functor.map_comp, F.map_preimage, ← whiskering_obj_obj_σ]
    exact H.h_comp_σ_succ_of_lt i j hji

/-- Each component of {name}`Homotopy.ofFullyFaithful` is the {lean}`F`-preimage of the
corresponding component. -/
@[simp] lemma ofFullyFaithful_h
    (H : Homotopy (((whiskering C D).obj F).map f) (((whiskering C D).obj F).map g))
    {n : ℕ} (i : Fin (n + 1)) : (H.ofFullyFaithful F).h i = F.preimage (H.h i) := (rfl)

/-- Whiskering {name}`Homotopy.ofFullyFaithful` recovers the original homotopy. -/
@[simp] lemma whiskerRight_ofFullyFaithful
    (H : Homotopy (((whiskering C D).obj F).map f) (((whiskering C D).obj F).map g)) :
    (H.ofFullyFaithful F).whiskerRight F = H := by ext n i; simp

/-- Descending a whiskered homotopy along a fully faithful functor recovers the original
homotopy. -/
@[simp] lemma ofFullyFaithful_whiskerRight (H : Homotopy f g) :
    (H.whiskerRight F).ofFullyFaithful F = H := by ext n i; simp

/-- Whiskering with a fully faithful functor induces a bijection on combinatorial simplicial
homotopies. -/
def fullyFaithfulEquiv (f g : X ⟶ Y) :
    Homotopy f g ≃ Homotopy (Functor.whiskerRight f F) (Functor.whiskerRight g F) where
  toFun H := H.whiskerRight F
  invFun H := H.ofFullyFaithful F
  left_inv H := H.ofFullyFaithful_whiskerRight F
  right_inv H := H.whiskerRight_ofFullyFaithful F

@[simp] lemma fullyFaithfulEquiv_apply (H : Homotopy f g) :
    fullyFaithfulEquiv F f g H = H.whiskerRight F := (rfl)

@[simp] lemma fullyFaithfulEquiv_symm_apply
    (H : Homotopy (Functor.whiskerRight f F) (Functor.whiskerRight g F)) :
    (fullyFaithfulEquiv F f g).symm H = H.ofFullyFaithful F := (rfl)

end FullyFaithful

section Preadditive

open Preadditive

variable [Preadditive C]

/-- Symmetry of combinatorial simplicial homotopies in any preadditive category, with components
$`\operatorname{refl}(f)_i + \operatorname{refl}(g)_i - h_i`. -/
@[symm] def symm {f g : X ⟶ Y} (h : Homotopy f g) : Homotopy g f where
  h i := (refl f).h i + (refl g).h i - h.h i
  h_zero_comp_δ_zero _ := by simp [-refl_h, sub_comp, add_comp]
  h_last_comp_δ_last _ := by simp [-refl_h, sub_comp, add_comp]
  h_succ_comp_δ_castSucc_of_lt _ _ l := by simp [-refl_h, sub_comp, add_comp, comp_sub, comp_add, l]
  h_succ_comp_δ_castSucc_succ _ := by
    simp only [sub_comp, add_comp, (refl f).h_succ_comp_δ_castSucc_succ,
      (refl g).h_succ_comp_δ_castSucc_succ, h.h_succ_comp_δ_castSucc_succ]
  h_castSucc_comp_δ_succ_of_lt _ _ l := by simp [-refl_h, sub_comp, add_comp, comp_sub, comp_add, l]
  h_comp_σ_castSucc_of_le _ _ l := by simp [-refl_h, sub_comp, add_comp, comp_sub, comp_add, l]
  h_comp_σ_succ_of_lt _ _ l := by simp [-refl_h, sub_comp, add_comp, comp_sub, comp_add, l]

/-- Component formula for {name}`Homotopy.symm`. -/
@[simp] lemma symm_h {f g : X ⟶ Y} (h : Homotopy f g) {n : ℕ} (i : Fin (n + 1)) :
    h.symm.h i = X.σ i ≫ f.app (op ⦋n + 1⦌) + X.σ i ≫ g.app (op ⦋n + 1⦌) - h.h i := (rfl)

/-- {name}`Homotopy.symm` is an involution. -/
@[simp] lemma symm_symm {f g : X ⟶ Y} (h : Homotopy f g) : h.symm.symm = h := by
  ext n i; simp only [symm_h]; rw [add_comm (X.σ i ≫ g.app (op ⦋n + 1⦌)), sub_sub_cancel]

/-- The constant homotopy is symmetric. -/
@[simp] lemma symm_refl (f : X ⟶ Y) : (refl f).symm = refl f := by
  ext n i; simp only [symm_h, refl_h, add_sub_cancel_right]

/-- Transitivity of combinatorial simplicial homotopies in any preadditive category, with components
$`(h_1)_i + (h_2)_i - \operatorname{refl}(f)_i`. -/
@[trans] def trans {e f g : X ⟶ Y} (h₁ : Homotopy e f) (h₂ : Homotopy f g) : Homotopy e g where
  h i := h₁.h i + h₂.h i - (refl f).h i
  h_zero_comp_δ_zero _ := by simp [-refl_h, sub_comp, add_comp]
  h_last_comp_δ_last _ := by simp [-refl_h, sub_comp, add_comp]
  h_succ_comp_δ_castSucc_of_lt _ _ l := by simp [-refl_h, sub_comp, add_comp, comp_sub, comp_add, l]
  h_succ_comp_δ_castSucc_succ _ := by
    simp only [sub_comp, add_comp, h₁.h_succ_comp_δ_castSucc_succ,
      h₂.h_succ_comp_δ_castSucc_succ, (refl f).h_succ_comp_δ_castSucc_succ]
  h_castSucc_comp_δ_succ_of_lt _ _ l := by simp [-refl_h, sub_comp, add_comp, comp_sub, comp_add, l]
  h_comp_σ_castSucc_of_le _ _ l := by simp [-refl_h, sub_comp, add_comp, comp_sub, comp_add, l]
  h_comp_σ_succ_of_lt _ _ l := by simp [-refl_h, sub_comp, add_comp, comp_sub, comp_add, l]

/-- Component formula for {name}`Homotopy.trans`. -/
@[simp] lemma trans_h {e f g : X ⟶ Y} (h₁ : Homotopy e f) (h₂ : Homotopy f g) {n : ℕ}
    (i : Fin (n + 1)) :
    (h₁.trans h₂).h i = h₁.h i + h₂.h i - X.σ i ≫ f.app (op ⦋n + 1⦌) := (rfl)

/-- Composing with {name}`refl` on the left is the identity on simplicial homotopies. -/
@[simp] lemma refl_trans {f g : X ⟶ Y} (h : Homotopy f g) : (refl f).trans h = h := by
  ext n i; simp only [trans_h, refl_h, add_sub_cancel_left]

/-- Composing with {name}`refl` on the right is the identity on simplicial homotopies. -/
@[simp] lemma trans_refl {f g : X ⟶ Y} (h : Homotopy f g) : h.trans (refl g) = h := by
  ext n i; simp only [trans_h, refl_h, add_sub_cancel_right]

/-- Composing a homotopy with its reverse gives the constant homotopy. -/
@[simp] lemma trans_symm {f g : X ⟶ Y} (h : Homotopy f g) : h.trans h.symm = refl f := by
  ext n i; simp only [trans_h, symm_h, refl_h, add_sub_cancel, add_sub_cancel_right]

/-- Composing the reverse of a homotopy with itself gives the constant homotopy. -/
@[simp] lemma symm_trans {f g : X ⟶ Y} (h : Homotopy f g) : h.symm.trans h = refl g := by
  ext n i; simp only [trans_h, symm_h, refl_h, sub_add_cancel, add_sub_cancel_left]

/-- Composition of combinatorial simplicial homotopies is associative. -/
lemma trans_assoc {d e f g : X ⟶ Y} (h₁ : Homotopy d e) (h₂ : Homotopy e f) (h₃ : Homotopy f g) :
    (h₁.trans h₂).trans h₃ = h₁.trans (h₂.trans h₃) := by
  ext n i; simp only [trans_h, sub_eq_add_neg, add_assoc]
  rw [add_comm (-(X.σ i ≫ e.app (op ⦋n + 1⦌))), add_assoc]

end Preadditive

end Homotopy

/-- A combinatorial simplicial homotopy equivalence between simplicial objects {lean}`X` and
{lean}`Y` consists of morphisms $`\hom : X \longrightarrow Y` and
$`\operatorname{inv} : Y \longrightarrow X` together with combinatorial simplicial homotopies from
$`\operatorname{inv} \circ \hom` and $`\hom \circ \operatorname{inv}` to the respective identities.
-/
structure HomotopyEquiv {C : Type u} [Category.{v} C] (X Y : SimplicialObject C) where
  /-- The forward morphism of simplicial objects. -/
  hom : X ⟶ Y
  /-- The backward morphism of simplicial objects. -/
  inv : Y ⟶ X
  /-- Combinatorial simplicial homotopy from $`\operatorname{inv} \circ \hom` to {lean}`𝟙 X`. -/
  homotopyHomInvId : Homotopy (hom ≫ inv) (𝟙 X)
  /-- Combinatorial simplicial homotopy from $`\hom \circ \operatorname{inv}` to {lean}`𝟙 Y`. -/
  homotopyInvHomId : Homotopy (inv ≫ hom) (𝟙 Y)

namespace HomotopyEquiv

variable {C : Type u} [Category.{v} C] {X Y : SimplicialObject C}

/-- Two combinatorial simplicial homotopy equivalences are equal if their forward and backward
morphisms agree and, after transport along those equalities, their homotopies agree. -/
@[ext (iff := false)]
lemma ext {e₁ e₂ : HomotopyEquiv X Y} (hhom : e₁.hom = e₂.hom) (hinv : e₁.inv = e₂.inv)
    (hhomInv : e₁.homotopyHomInvId.congrLeft (by rw [hhom, hinv]) = e₂.homotopyHomInvId)
    (hinvHom : e₁.homotopyInvHomId.congrLeft (by rw [hhom, hinv]) = e₂.homotopyInvHomId) :
    e₁ = e₂ := by
  rcases e₁ with ⟨hom₁, inv₁, h₁, h₁'⟩; rcases e₂ with ⟨hom₂, inv₂, h₂, h₂'⟩
  dsimp only at hhom hinv; subst hhom hinv
  simp only [Homotopy.congrLeft] at hhomInv hinvHom; subst hhomInv hinvHom; rfl

/-- Every simplicial object is combinatorially simplicially homotopy equivalent to itself. -/
@[refl]
def refl (X : SimplicialObject C) : HomotopyEquiv X X where
  hom := 𝟙 X
  inv := 𝟙 X
  homotopyHomInvId := Homotopy.ofEq (Category.id_comp (𝟙 X))
  homotopyInvHomId := Homotopy.ofEq (Category.id_comp (𝟙 X))

@[simp] lemma refl_hom (X : SimplicialObject C) : (refl X).hom = 𝟙 X := (rfl)
@[simp] lemma refl_inv (X : SimplicialObject C) : (refl X).inv = 𝟙 X := (rfl)
@[simp] lemma refl_homotopyHomInvId_h (X : SimplicialObject C) {n : ℕ} (i : Fin (n + 1)) :
    (refl X).homotopyHomInvId.h i = X.σ i := by simp [refl]
@[simp] lemma refl_homotopyInvHomId_h (X : SimplicialObject C) {n : ℕ} (i : Fin (n + 1)) :
    (refl X).homotopyInvHomId.h i = X.σ i := by simp [refl]

instance (X : SimplicialObject C) : Inhabited (HomotopyEquiv X X) := ⟨refl X⟩

/-- Symmetry of combinatorial simplicial homotopy equivalences. -/
@[symm] def symm (e : HomotopyEquiv X Y) : HomotopyEquiv Y X where
  hom := e.inv
  inv := e.hom
  homotopyHomInvId := e.homotopyInvHomId
  homotopyInvHomId := e.homotopyHomInvId

@[simp] lemma symm_hom (e : HomotopyEquiv X Y) : e.symm.hom = e.inv := (rfl)
@[simp] lemma symm_inv (e : HomotopyEquiv X Y) : e.symm.inv = e.hom := (rfl)
@[simp] lemma symm_homotopyHomInvId_h (e : HomotopyEquiv X Y) {n : ℕ} (i : Fin (n + 1)) :
    e.symm.homotopyHomInvId.h i = e.homotopyInvHomId.h i := (rfl)
@[simp] lemma symm_homotopyInvHomId_h (e : HomotopyEquiv X Y) {n : ℕ} (i : Fin (n + 1)) :
    e.symm.homotopyInvHomId.h i = e.homotopyHomInvId.h i := (rfl)
@[simp] lemma symm_symm (e : HomotopyEquiv X Y) : e.symm.symm = e := (rfl)

/-- An isomorphism of simplicial objects induces a simplicial homotopy equivalence. -/
def ofIso (e : X ≅ Y) : HomotopyEquiv X Y where
  hom := e.hom
  inv := e.inv
  homotopyHomInvId := Homotopy.ofEq e.hom_inv_id
  homotopyInvHomId := Homotopy.ofEq e.inv_hom_id

@[simp] lemma ofIso_hom (e : X ≅ Y) : (ofIso e).hom = e.hom := (rfl)
@[simp] lemma ofIso_inv (e : X ≅ Y) : (ofIso e).inv = e.inv := (rfl)
@[simp] lemma ofIso_homotopyHomInvId_h (e : X ≅ Y) {n : ℕ} (i : Fin (n + 1)) :
    (ofIso e).homotopyHomInvId.h i = X.σ i := by simp [ofIso]
@[simp] lemma ofIso_homotopyInvHomId_h (e : X ≅ Y) {n : ℕ} (i : Fin (n + 1)) :
    (ofIso e).homotopyInvHomId.h i = Y.σ i := by simp [ofIso]

/-- Any functor {lean}`F : C ⥤ D` applied levelwise preserves simplicial homotopy equivalences. -/
def whiskerRight (e : HomotopyEquiv X Y) {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y) where
  hom := ((whiskering C D).obj F).map e.hom
  inv := ((whiskering C D).obj F).map e.inv
  homotopyHomInvId := ((e.homotopyHomInvId.whiskerRight F).congrLeft
    (((whiskering C D).obj F).map_comp e.hom e.inv)).congrRight (((whiskering C D).obj F).map_id X)
  homotopyInvHomId := ((e.homotopyInvHomId.whiskerRight F).congrLeft
    (((whiskering C D).obj F).map_comp e.inv e.hom)).congrRight (((whiskering C D).obj F).map_id Y)

@[simp] lemma whiskerRight_hom (e : HomotopyEquiv X Y) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : (e.whiskerRight F).hom = ((whiskering C D).obj F).map e.hom := (rfl)
@[simp] lemma whiskerRight_inv (e : HomotopyEquiv X Y) {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) : (e.whiskerRight F).inv = ((whiskering C D).obj F).map e.inv := (rfl)
@[simp] lemma whiskerRight_homotopyHomInvId_h (e : HomotopyEquiv X Y)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) {n : ℕ} (i : Fin (n + 1)) :
    (e.whiskerRight F).homotopyHomInvId.h i =
      F.map (e.homotopyHomInvId.h i) := by simp [whiskerRight]
@[simp] lemma whiskerRight_homotopyInvHomId_h (e : HomotopyEquiv X Y)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) {n : ℕ} (i : Fin (n + 1)) :
    (e.whiskerRight F).homotopyInvHomId.h i =
      F.map (e.homotopyInvHomId.h i) := by simp [whiskerRight]

/-- A simplicial homotopy equivalence between whiskered objects descends along a fully faithful
functor {lean}`F`. -/
def ofFullyFaithful {D : Type u'} [Category.{v'} D] (F : C ⥤ D) [F.Full] [F.Faithful]
    (e : HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y)) :
    HomotopyEquiv X Y :=
  let hF := (Functor.FullyFaithful.ofFullyFaithful F).whiskeringRight SimplexCategoryᵒᵖ
  { hom := hF.preimage e.hom, inv := hF.preimage e.inv
    homotopyHomInvId := (e.homotopyHomInvId.congrLeft ((((whiskering C D).obj F).map_comp _ _).trans
      (by rw [hF.map_preimage, hF.map_preimage])).symm).congrRight
      (((whiskering C D).obj F).map_id X).symm |>.ofFullyFaithful F
    homotopyInvHomId := (e.homotopyInvHomId.congrLeft ((((whiskering C D).obj F).map_comp _ _).trans
      (by rw [hF.map_preimage, hF.map_preimage])).symm).congrRight
      (((whiskering C D).obj F).map_id Y).symm |>.ofFullyFaithful F }

/-- Whiskering the forward map of {name}`HomotopyEquiv.ofFullyFaithful` recovers {lean}`e.hom`. -/
@[simp] lemma whiskerRight_ofFullyFaithful_hom {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful]
    (e : HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y)) :
    Functor.whiskerRight (e.ofFullyFaithful F).hom F = e.hom :=
  ((Functor.FullyFaithful.ofFullyFaithful F).whiskeringRight SimplexCategoryᵒᵖ).map_preimage e.hom

/-- Whiskering the backward map of {name}`HomotopyEquiv.ofFullyFaithful` recovers {lean}`e.inv`. -/
@[simp] lemma whiskerRight_ofFullyFaithful_inv {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful]
    (e : HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y)) :
    Functor.whiskerRight (e.ofFullyFaithful F).inv F = e.inv :=
  ((Functor.FullyFaithful.ofFullyFaithful F).whiskeringRight SimplexCategoryᵒᵖ).map_preimage e.inv

/-- Each component of {lean}`(e.ofFullyFaithful F).hom` is the {lean}`F`-preimage of
{lean}`e.hom.app m`. -/
@[simp] lemma ofFullyFaithful_hom_app {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful]
    (e : HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y))
    (m : SimplexCategoryᵒᵖ) : (e.ofFullyFaithful F).hom.app m = F.preimage (e.hom.app m) :=
  (Functor.FullyFaithful.ofFullyFaithful F).whiskeringRight_preimage_app SimplexCategoryᵒᵖ e.hom m

/-- Each component of {lean}`(e.ofFullyFaithful F).inv` is the {lean}`F`-preimage of
{lean}`e.inv.app m`. -/
@[simp] lemma ofFullyFaithful_inv_app {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful]
    (e : HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y))
    (m : SimplexCategoryᵒᵖ) : (e.ofFullyFaithful F).inv.app m = F.preimage (e.inv.app m) :=
  (Functor.FullyFaithful.ofFullyFaithful F).whiskeringRight_preimage_app SimplexCategoryᵒᵖ e.inv m

@[simp] lemma ofFullyFaithful_homotopyHomInvId_h {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful]
    (e : HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y))
    {n : ℕ} (i : Fin (n + 1)) :
    (e.ofFullyFaithful F).homotopyHomInvId.h i = F.preimage (e.homotopyHomInvId.h i) := by
  simp [ofFullyFaithful]

@[simp] lemma ofFullyFaithful_homotopyInvHomId_h {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful]
    (e : HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y))
    {n : ℕ} (i : Fin (n + 1)) :
    (e.ofFullyFaithful F).homotopyInvHomId.h i = F.preimage (e.homotopyInvHomId.h i) := by
  simp [ofFullyFaithful]

/-- Whiskering a descended homotopy equivalence recovers {lean}`e`. -/
@[simp] lemma whiskerRight_ofFullyFaithful {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful]
    (e : HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y)) :
    (e.ofFullyFaithful F).whiskerRight F = e :=
  ext (by simp) (by simp) (by ext n i; simp) (by ext n i; simp)

/-- Descending a whiskered homotopy equivalence along a fully faithful functor recovers {lean}`e`.
-/
@[simp] lemma ofFullyFaithful_whiskerRight {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [F.Full] [F.Faithful] (e : HomotopyEquiv X Y) :
    (e.whiskerRight F).ofFullyFaithful F = e :=
  ext (by ext m; simp) (by ext m; simp) (by ext n i; simp) (by ext n i; simp)

section Preadditive

variable [Preadditive C]

/-- Transitivity of combinatorial simplicial homotopy equivalences in any preadditive category. -/
@[trans] def trans {Z : SimplicialObject C} (e₁ : HomotopyEquiv X Y) (e₂ : HomotopyEquiv Y Z) :
    HomotopyEquiv X Z where
  hom := e₁.hom ≫ e₂.hom
  inv := e₂.inv ≫ e₁.inv
  homotopyHomInvId := ((((e₂.homotopyHomInvId.precomp e₁.hom).postcomp e₁.inv).congrLeft
    (by simp [Category.assoc])).congrRight (by simp)).trans e₁.homotopyHomInvId
  homotopyInvHomId := ((((e₁.homotopyInvHomId.precomp e₂.inv).postcomp e₂.hom).congrLeft
    (by simp [Category.assoc])).congrRight (by simp)).trans e₂.homotopyInvHomId

@[simp] lemma trans_hom {Z : SimplicialObject C} (e₁ : HomotopyEquiv X Y)
    (e₂ : HomotopyEquiv Y Z) : (e₁.trans e₂).hom = e₁.hom ≫ e₂.hom := (rfl)
@[simp] lemma trans_inv {Z : SimplicialObject C} (e₁ : HomotopyEquiv X Y)
    (e₂ : HomotopyEquiv Y Z) : (e₁.trans e₂).inv = e₂.inv ≫ e₁.inv := (rfl)

@[simp] lemma trans_homotopyHomInvId_h {Z : SimplicialObject C}
    (e₁ : HomotopyEquiv X Y) (e₂ : HomotopyEquiv Y Z) {n : ℕ} (i : Fin (n + 1)) :
    (e₁.trans e₂).homotopyHomInvId.h i =
      e₁.hom.app (op ⦋n⦌) ≫ e₂.homotopyHomInvId.h i ≫ e₁.inv.app (op ⦋n + 1⦌) +
        e₁.homotopyHomInvId.h i -
        X.σ i ≫ e₁.hom.app (op ⦋n + 1⦌) ≫ e₁.inv.app (op ⦋n + 1⦌) := by simp [trans]

@[simp] lemma trans_homotopyInvHomId_h {Z : SimplicialObject C}
    (e₁ : HomotopyEquiv X Y) (e₂ : HomotopyEquiv Y Z) {n : ℕ} (i : Fin (n + 1)) :
    (e₁.trans e₂).homotopyInvHomId.h i =
      e₂.inv.app (op ⦋n⦌) ≫ e₁.homotopyInvHomId.h i ≫ e₂.hom.app (op ⦋n + 1⦌) +
        e₂.homotopyInvHomId.h i -
        Z.σ i ≫ e₂.inv.app (op ⦋n + 1⦌) ≫ e₂.hom.app (op ⦋n + 1⦌) := by simp [trans]

/-- Composing with {name}`refl` on the left is the identity on simplicial homotopy equivalences. -/
@[simp] lemma refl_trans (e : HomotopyEquiv X Y) : (refl X).trans e = e := by
  refine ext (Category.id_comp _) (Category.comp_id _) (by ext n i; simp) ?_
  ext n i; simp only [Homotopy.congrLeft_h, trans_homotopyInvHomId_h, refl_homotopyInvHomId_h]
  rw [SimplicialObject.σ_naturality_assoc]; simp

/-- Composing with {name}`refl` on the right is the identity on simplicial homotopy equivalences. -/
@[simp] lemma trans_refl (e : HomotopyEquiv X Y) : e.trans (refl Y) = e := by
  refine ext (Category.comp_id _) (Category.id_comp _) ?_ (by ext n i; simp)
  ext n i; simp only [Homotopy.congrLeft_h, trans_homotopyHomInvId_h, refl_homotopyHomInvId_h]
  rw [SimplicialObject.σ_naturality_assoc]; simp

/-- Composition of simplicial homotopy equivalences is associative. -/
lemma trans_assoc {Z W : SimplicialObject C} (e₁ : HomotopyEquiv X Y)
    (e₂ : HomotopyEquiv Y Z) (e₃ : HomotopyEquiv Z W) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by
  refine ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm ?_ ?_
  · ext n i
    simp only [Homotopy.congrLeft_h, trans_homotopyHomInvId_h, trans_hom, trans_inv,
      NatTrans.comp_app, Preadditive.comp_add, Preadditive.add_comp, sub_eq_add_neg,
      Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
      SimplicialObject.σ_naturality_assoc, add_assoc]
    rw [add_comm (-(e₁.hom.app (op ⦋n⦌) ≫ Y.σ i ≫ e₁.inv.app (op ⦋n + 1⦌))),
      add_left_comm (e₁.homotopyHomInvId.h i)]
  · ext n i
    simp only [Homotopy.congrLeft_h, trans_homotopyInvHomId_h, trans_hom, trans_inv,
      NatTrans.comp_app, Preadditive.comp_add, Preadditive.add_comp, sub_eq_add_neg,
      Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
      SimplicialObject.σ_naturality_assoc, add_assoc]
    rw [add_comm (-(e₃.inv.app (op ⦋n⦌) ≫ Z.σ i ≫ e₃.hom.app (op ⦋n + 1⦌))),
      add_left_comm (e₃.homotopyInvHomId.h i)]

end Preadditive

end HomotopyEquiv

end CategoryTheory.SimplicialObject
