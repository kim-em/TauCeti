/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra.Equivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback and refinement of descent data as coalgebras

Let
$`F : \operatorname{LocallyDiscrete}(C^{\mathrm{op}}) \rightsquigarrow \operatorname{Adj}(\operatorname{Cat})`
be a pseudofunctor to adjunctions satisfying
{name (full := CategoryTheory.Pseudofunctor.HasPullbackBaseChange)}`Pseudofunctor.HasPullbackBaseChange`,
in a category $`C` with pullbacks. Given families $`f i : X i \longrightarrow S` and
$`f' j : X' j \longrightarrow S'` and commutative squares $`p'(j) \gg f(\alpha(j)) = f'(j) \gg p`,
Mathlib's
{name (full := CategoryTheory.Pseudofunctor.DescentData.pullFunctor)}`Pseudofunctor.DescentData.pullFunctor`
pulls descent data back along these squares. This file transports it to coalgebras:
{forward (full := CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.pullFunctor)}`Pseudofunctor.DescentDataAsCoalgebra.pullFunctor`
is {name (full := CategoryTheory.Pseudofunctor.coalgebraToDescent)}`coalgebraToDescent`, followed by
{name (full := CategoryTheory.Pseudofunctor.DescentData.pullFunctor)}`DescentData.pullFunctor` and
{name (full := CategoryTheory.Pseudofunctor.descentToCoalgebra)}`descentToCoalgebra`. It keeps the
pulled-back local objects $`p'^*_j K_{\alpha j}`
({forward (full := CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.pullFunctor_obj_obj)}`DescentDataAsCoalgebra.pullFunctor_obj_obj`).

The comparison functor
{name (full := CategoryTheory.Pseudofunctor.descentToCoalgebra)}`descentToCoalgebra` commutes with
pullback
({forward (full := CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.descentToCoalgebraCompPullFunctorIso)}`DescentDataAsCoalgebra.descentToCoalgebraCompPullFunctorIso`),
and so does Mathlib's canonical functor
{name (full := CategoryTheory.Pseudofunctor.toDescentDataAsCoalgebra)}`toDescentDataAsCoalgebra`
from the fibre over $`S`
({forward (full := CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.toDescentDataAsCoalgebraCompPullFunctorIso)}`DescentDataAsCoalgebra.toDescentDataAsCoalgebraCompPullFunctorIso`):
pulling the coalgebra of $`M` back is the coalgebra of $`p^* M`. The case $`p = \mathbb{1}_S` is
refinement of a family. Up to isomorphism the pullback does not depend on the chosen squares
({forward (full := CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.pullFunctorIso)}`DescentDataAsCoalgebra.pullFunctorIso`),
it is compatible with identities and composition
({forward (full := CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.pullFunctorIdIso)}`DescentDataAsCoalgebra.pullFunctorIdIso`,
{forward (full := CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.pullFunctorCompIso)}`DescentDataAsCoalgebra.pullFunctorCompIso`),
and families generating the same sieve have equivalent categories of coalgebras, compatibly with
{name (full := CategoryTheory.Pseudofunctor.toDescentDataAsCoalgebra)}`toDescentDataAsCoalgebra`
({forward (full := CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra.exists_equivalence_of_sieve_eq)}`DescentDataAsCoalgebra.exists_equivalence_of_sieve_eq`).

The file transports Mathlib's
{name (full := CategoryTheory.Pseudofunctor.DescentData.pullFunctor)}`DescentData.pullFunctor`,
{name (full := CategoryTheory.Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso)}`DescentData.toDescentDataCompPullFunctorIso`,
{name (full := CategoryTheory.Pseudofunctor.DescentData.pullFunctorIso)}`DescentData.pullFunctorIso`
and
{name (full := CategoryTheory.Pseudofunctor.DescentData.exists_equivalence_of_sieve_eq)}`DescentData.exists_equivalence_of_sieve_eq`,
by Joël Riou and Christian Merten.
-/

public section

universe t t' t'' v' v u' u

namespace CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra

open Bicategory Opposite Limits

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'})
  [HasPullbacks C] (hBC : F.HasPullbackBaseChange)
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  {S' : C} {p : S' ⟶ S} {ι' : Type t'} {X' : ι' → C} {f' : ∀ j, X' j ⟶ S'}
  {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)} (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p)

/-- The pullback of coalgebras along commutative squares $`p'(j) \gg f(\alpha(j)) = f'(j) \gg p`:
the pullback functor {name}`DescentData.pullFunctor` of descent data, transported along the
equivalence between descent data and coalgebras. -/
@[expose] noncomputable def pullFunctor :
    F.DescentDataAsCoalgebra f ⥤ F.DescentDataAsCoalgebra f' :=
  coalgebraToDescent F f ⋙ DescentData.pullFunctor (F.comp Adj.forget₁) w ⋙
    descentToCoalgebra F hBC f'

/-- The local objects of the pullback of {lean}`K` are the pullbacks $`p'^*_j K_{\alpha j}`. -/
@[simp]
lemma pullFunctor_obj_obj (K : F.DescentDataAsCoalgebra f) (j : ι') :
    ((pullFunctor F hBC w).obj K).obj j =
      ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.obj (K.obj (α j)) := (rfl)

/-- The coactions of the pullback of {lean}`K` are those of the pulled-back descent datum. -/
@[simp]
lemma pullFunctor_obj_hom (K : F.DescentDataAsCoalgebra f) (j₁ j₂ : ι') :
    ((pullFunctor F hBC w).obj K).hom j₁ j₂ = descentCoalgebraHom F hBC f'
      ((DescentData.pullFunctor (F.comp Adj.forget₁) w).obj ((coalgebraToDescent F f).obj K))
      j₁ j₂ := (rfl)

/-- The components of the pullback of a morphism {lean}`φ` are the pullbacks of the components of
{lean}`φ`. -/
@[simp]
lemma pullFunctor_map_hom {K K' : F.DescentDataAsCoalgebra f} (φ : K ⟶ K') (j : ι') :
    ((pullFunctor F hBC w).map φ).hom j =
      ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.map (φ.hom (α j)) := (rfl)

/-- The comparison functor {name}`descentToCoalgebra` commutes with pullback. -/
noncomputable def descentToCoalgebraCompPullFunctorIso :
    descentToCoalgebra F hBC f ⋙ pullFunctor F hBC w ≅
      DescentData.pullFunctor (F.comp Adj.forget₁) w ⋙ descentToCoalgebra F hBC f' :=
  (descentToCoalgebraEquivalence F hBC f).funInvIdAssoc _

/-- The components of {name}`descentToCoalgebraCompPullFunctorIso` are identities. -/
@[simp]
lemma descentToCoalgebraCompPullFunctorIso_hom_app_hom (D : (F.comp Adj.forget₁).DescentData f)
    (j : ι') : ((descentToCoalgebraCompPullFunctorIso F hBC w).hom.app D).hom j = 𝟙 _ := by
  -- `p'_j^*` of the inverse unit of `descentToCoalgebraEquivalence`, whose components are
  -- identities by definition.
  rw [descentToCoalgebraCompPullFunctorIso, Equivalence.funInvIdAssoc_hom_app]
  exact ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.map_id (D.obj (α j))

/-- The components of the inverse of {name}`descentToCoalgebraCompPullFunctorIso` are identities. -/
@[simp]
lemma descentToCoalgebraCompPullFunctorIso_inv_app_hom (D : (F.comp Adj.forget₁).DescentData f)
    (j : ι') : ((descentToCoalgebraCompPullFunctorIso F hBC w).inv.app D).hom j = 𝟙 _ := by
  rw [descentToCoalgebraCompPullFunctorIso, Equivalence.funInvIdAssoc_inv_app]
  exact ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.map_id (D.obj (α j))

/-- Pullback of coalgebras is compatible with Mathlib's canonical functor
{name}`toDescentDataAsCoalgebra`: pulling back the coalgebra of $`M` gives the coalgebra of
$`p^* M`.
-/
noncomputable def toDescentDataAsCoalgebraCompPullFunctorIso :
    F.toDescentDataAsCoalgebra f ⋙ pullFunctor F hBC w ≅
      ((F.comp Adj.forget₁).map p.op.toLoc).toFunctor ⋙ F.toDescentDataAsCoalgebra f' :=
  Functor.isoWhiskerRight
      (descentComparisonIso F hBC f).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (descentToCoalgebraCompPullFunctorIso F hBC w) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DescentData.toDescentDataCompPullFunctorIso (F.comp Adj.forget₁) w) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (descentComparisonIso F hBC f')

/-- The components of {name}`toDescentDataAsCoalgebraCompPullFunctorIso` are those of Mathlib's
{name}`DescentData.toDescentDataCompPullFunctorIso`. -/
@[simp]
lemma toDescentDataAsCoalgebraCompPullFunctorIso_hom_app_hom (M : (F.obj (.mk (op S))).obj)
    (j : ι') : ((toDescentDataAsCoalgebraCompPullFunctorIso F hBC w).hom.app M).hom j =
      ((DescentData.toDescentDataCompPullFunctorIso (F.comp Adj.forget₁) w).hom.app M).hom j := by
  dsimp [toDescentDataAsCoalgebraCompPullFunctorIso]
  erw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom, pullFunctor_map_hom,
    descentComparisonIso_inv_app_hom, Functor.map_id, Category.id_comp,
    Functor.associator_hom_app, id_hom, Category.id_comp, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, descentToCoalgebraCompPullFunctorIso_hom_app_hom, Category.id_comp,
    Category.id_comp, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    comp_hom, comp_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    descentToCoalgebra_map_hom, Functor.associator_hom_app, id_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, descentComparisonIso_hom, descentComparison_app_hom,
    Category.comp_id, Category.comp_id]

/-- The components of the inverse of {name}`toDescentDataAsCoalgebraCompPullFunctorIso` are those of
Mathlib's {name}`DescentData.toDescentDataCompPullFunctorIso`. -/
@[simp]
lemma toDescentDataAsCoalgebraCompPullFunctorIso_inv_app_hom (M : (F.obj (.mk (op S))).obj)
    (j : ι') : ((toDescentDataAsCoalgebraCompPullFunctorIso F hBC w).inv.app M).hom j =
      ((DescentData.toDescentDataCompPullFunctorIso (F.comp Adj.forget₁) w).inv.app M).hom j := by
  dsimp [toDescentDataAsCoalgebraCompPullFunctorIso]
  erw [Iso.trans_inv, Iso.trans_inv, NatTrans.comp_app, NatTrans.comp_app, comp_hom, comp_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, descentComparisonIso_inv_app_hom,
    Category.id_comp, Functor.associator_inv_app, id_hom, Category.id_comp,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, descentToCoalgebra_map_hom,
    Functor.associator_hom_app, id_hom, Category.comp_id, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, descentToCoalgebraCompPullFunctorIso_inv_app_hom, Category.comp_id,
    Category.comp_id, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Iso.symm_inv, pullFunctor_map_hom, descentComparisonIso_hom,
    descentComparison_app_hom, Functor.map_id, Category.comp_id]

/-- Up to isomorphism, the pullback of coalgebras along {lean}`p` does not depend on the chosen
squares, i.e. on {lean}`α` and {lean}`p'`. Transported from {name}`DescentData.pullFunctorIso`. -/
noncomputable def pullFunctorIso {β : ι' → ι} {p'' : ∀ j, X' j ⟶ X (β j)}
    (w' : ∀ j, p'' j ≫ f (β j) = f' j ≫ p) :
    pullFunctor F hBC w ≅ pullFunctor F hBC w' :=
  Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (DescentData.pullFunctorIso (F.comp Adj.forget₁) w w') _)

/-- The components of {name}`pullFunctorIso` are those of {name}`DescentData.pullFunctorIso`. -/
@[simp]
lemma pullFunctorIso_hom_app_hom {β : ι' → ι} {p'' : ∀ j, X' j ⟶ X (β j)}
    (w' : ∀ j, p'' j ≫ f (β j) = f' j ≫ p) (K : F.DescentDataAsCoalgebra f) (j : ι') :
    ((pullFunctorIso F hBC w w').hom.app K).hom j =
      ((DescentData.pullFunctorIso (F.comp Adj.forget₁) w w').hom.app
        ((coalgebraToDescent F f).obj K)).hom j := (rfl)

/-- The components of the inverse of {name}`pullFunctorIso` are those of
{name}`DescentData.pullFunctorIso`. -/
@[simp]
lemma pullFunctorIso_inv_app_hom {β : ι' → ι} {p'' : ∀ j, X' j ⟶ X (β j)}
    (w' : ∀ j, p'' j ≫ f (β j) = f' j ≫ p) (K : F.DescentDataAsCoalgebra f) (j : ι') :
    ((pullFunctorIso F hBC w w').inv.app K).hom j =
      ((DescentData.pullFunctorIso (F.comp Adj.forget₁) w w').inv.app
        ((coalgebraToDescent F f).obj K)).hom j := (rfl)

variable (S f) in
/-- Pullback of coalgebras along identities is isomorphic to the identity. Transported from
{name}`DescentData.pullFunctorIdIso`, whose components it has. -/
noncomputable def pullFunctorIdIso :
    pullFunctor F hBC (p := 𝟙 S) (p' := fun _ ↦ 𝟙 _) (f' := f) (w := by simp) ≅
      𝟭 (F.DescentDataAsCoalgebra f) :=
  NatIso.ofComponents
    (fun K ↦ descentToCoalgebraObjIsoOfIso F hBC
      ((DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S).app ((coalgebraToDescent F f).obj K)))
    fun φ ↦ by
      ext i
      simp only [comp_hom, descentToCoalgebraObjIsoOfIso_hom_hom]
      exact congrArg (fun ψ ↦ ψ.hom i)
        ((DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S).hom.naturality
          ((coalgebraToDescent F f).map φ))

/-- The components of {name}`pullFunctorIdIso` are those of {name}`DescentData.pullFunctorIdIso`. -/
@[simp]
lemma pullFunctorIdIso_hom_app_hom (K : F.DescentDataAsCoalgebra f) (i : ι) :
    ((pullFunctorIdIso F hBC S f).hom.app K).hom i =
      ((DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S).hom.app
        ((coalgebraToDescent F f).obj K)).hom i :=
  descentToCoalgebraObjIsoOfIso_hom_hom F hBC _ i

/-- The components of the inverse of {name}`pullFunctorIdIso` are those of
{name}`DescentData.pullFunctorIdIso`. -/
@[simp]
lemma pullFunctorIdIso_inv_app_hom (K : F.DescentDataAsCoalgebra f) (i : ι) :
    ((pullFunctorIdIso F hBC S f).inv.app K).hom i =
      ((DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S).inv.app
        ((coalgebraToDescent F f).obj K)).hom i :=
  descentToCoalgebraObjIsoOfIso_inv_hom F hBC _ i

section

variable {S'' : C} {q : S'' ⟶ S'} {ι'' : Type t''} {X'' : ι'' → C} {f'' : ∀ k, X'' k ⟶ S''}
  {β : ι'' → ι'} {q' : ∀ k, X'' k ⟶ X' (β k)} (w' : ∀ k, q' k ≫ f' (β k) = f'' k ≫ q)
  (r : S'' ⟶ S) {r' : ∀ k, X'' k ⟶ X (α (β k))}
  (hr : q ≫ p = r) (hr' : ∀ k, q' k ≫ p' (β k) = r' k)

/-- The descent-data form of {forward}`pullFunctorCompIso`: pulling the descent datum of a coalgebra
back along {lean}`w`, passing through coalgebras and pulling back along {lean}`w'` is isomorphic to
pulling back along the composite squares. Built from the inverse unit of
{name}`descentToCoalgebraEquivalence` and {name}`DescentData.pullFunctorCompIso`. -/
noncomputable def coalgebraToDescentCompPullFunctorCompIso :
    coalgebraToDescent F f ⋙ DescentData.pullFunctor (F.comp Adj.forget₁) w ⋙
        descentToCoalgebra F hBC f' ⋙ coalgebraToDescent F f' ⋙
          DescentData.pullFunctor (F.comp Adj.forget₁) w' ≅
      coalgebraToDescent F f ⋙ DescentData.pullFunctor (F.comp Adj.forget₁) (p := r)
        (α := α ∘ β) (p' := r') (fun k ↦ by
          dsimp
          rw [← hr', Category.assoc, w, reassoc_of% w', hr]) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (descentToCoalgebraCompCoalgebraToDescentIso F hBC f') _ ≪≫
      Functor.leftUnitor _) ≪≫
    DescentData.pullFunctorCompIso (F.comp Adj.forget₁) w w' r hr hr')

/-- The components of {name}`coalgebraToDescentCompPullFunctorCompIso` are those of
{name}`DescentData.pullFunctorCompIso`. -/
@[simp]
lemma coalgebraToDescentCompPullFunctorCompIso_hom_app_hom (K : F.DescentDataAsCoalgebra f)
    (k : ι'') :
    ((coalgebraToDescentCompPullFunctorCompIso F hBC w w' r hr hr').hom.app K).hom k =
      ((DescentData.pullFunctorCompIso (F.comp Adj.forget₁) w w' r hr hr').hom.app
        ((coalgebraToDescent F f).obj K)).hom k := by
  simp only [Functor.comp_obj, coalgebraToDescentCompPullFunctorCompIso,
    Functor.isoWhiskerLeft_trans, Iso.trans_assoc, Functor.isoWhiskerLeft_twice,
    Iso.self_symm_id_assoc, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.id_obj, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Functor.associator_hom_app, Category.id_comp, DescentData.comp_hom,
    DescentData.pullFunctor_map_hom, descentToCoalgebraCompCoalgebraToDescentIso_hom_app_hom,
    DescentData.pullFunctorCompIso_hom_app_hom]
  -- `erw`: the unit's identity components live on objects of `coalgebraToDescent ⋙
  -- descentToCoalgebra`, which agree with the pulled-back objects only up to unfolding.
  erw [Functor.map_id, Category.id_comp]

/-- The components of the inverse of {name}`coalgebraToDescentCompPullFunctorCompIso` are those of
{name}`DescentData.pullFunctorCompIso`. -/
@[simp]
lemma coalgebraToDescentCompPullFunctorCompIso_inv_app_hom (K : F.DescentDataAsCoalgebra f)
    (k : ι'') :
    ((coalgebraToDescentCompPullFunctorCompIso F hBC w w' r hr hr').inv.app K).hom k =
      ((DescentData.pullFunctorCompIso (F.comp Adj.forget₁) w w' r hr hr').inv.app
        ((coalgebraToDescent F f).obj K)).hom k := by
  simp only [Functor.comp_obj, coalgebraToDescentCompPullFunctorCompIso,
    Functor.isoWhiskerLeft_trans, Iso.trans_assoc, Functor.isoWhiskerLeft_twice,
    Iso.self_symm_id_assoc, Iso.trans_inv, Functor.isoWhiskerLeft_inv, Category.assoc,
    Functor.isoWhiskerRight_inv, Iso.symm_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.id_obj, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Category.comp_id, Category.id_comp,
    DescentData.comp_hom, DescentData.pullFunctorCompIso_inv_app_hom,
    DescentData.pullFunctor_map_hom, descentToCoalgebraCompCoalgebraToDescentIso_inv_app_hom]
  -- `erw`: as for `coalgebraToDescentCompPullFunctorCompIso_hom_app_hom`.
  erw [Functor.map_id, Category.comp_id]

/-- The composition of two pullbacks of coalgebras is isomorphic to the pullback along the
composite squares. Transported from {name}`DescentData.pullFunctorCompIso`, as the image of
{name}`coalgebraToDescentCompPullFunctorCompIso` under {name}`descentToCoalgebra`. -/
noncomputable def pullFunctorCompIso :
    pullFunctor F hBC w ⋙ pullFunctor F hBC w' ≅
      pullFunctor F hBC (p := r) (α := α ∘ β) (p' := r') (fun k ↦ by
        dsimp
        rw [← hr', Category.assoc, w, reassoc_of% w', hr]) :=
  Functor.isoWhiskerRight (coalgebraToDescentCompPullFunctorCompIso F hBC w w' r hr hr')
    (descentToCoalgebra F hBC f'')

/-- The components of {name}`pullFunctorCompIso` are those of
{name}`DescentData.pullFunctorCompIso`. -/
@[simp]
lemma pullFunctorCompIso_hom_app_hom (K : F.DescentDataAsCoalgebra f) (k : ι'') :
    ((pullFunctorCompIso F hBC w w' r hr hr').hom.app K).hom k =
      ((DescentData.pullFunctorCompIso (F.comp Adj.forget₁) w w' r hr hr').hom.app
        ((coalgebraToDescent F f).obj K)).hom k :=
  coalgebraToDescentCompPullFunctorCompIso_hom_app_hom F hBC w w' r hr hr' K k

/-- The components of the inverse of {name}`pullFunctorCompIso` are those of
{name}`DescentData.pullFunctorCompIso`. -/
@[simp]
lemma pullFunctorCompIso_inv_app_hom (K : F.DescentDataAsCoalgebra f) (k : ι'') :
    ((pullFunctorCompIso F hBC w w' r hr hr').inv.app K).hom k =
      ((DescentData.pullFunctorCompIso (F.comp Adj.forget₁) w w' r hr hr').inv.app
        ((coalgebraToDescent F f).obj K)).hom k :=
  coalgebraToDescentCompPullFunctorCompIso_inv_app_hom F hBC w w' r hr hr' K k

end

include hBC in
/-- Families generating the same sieve have equivalent categories of coalgebras, compatibly with
the canonical functors {name}`toDescentDataAsCoalgebra`. Transported from
{name}`DescentData.exists_equivalence_of_sieve_eq`. -/
lemma exists_equivalence_of_sieve_eq {ι' : Type t'} {X' : ι' → C} (f' : ∀ i', X' i' ⟶ S)
    (h : Sieve.ofArrows _ f = Sieve.ofArrows _ f') :
    ∃ (e : F.DescentDataAsCoalgebra f ≌ F.DescentDataAsCoalgebra f'),
      Nonempty (F.toDescentDataAsCoalgebra f ⋙ e.functor ≅ F.toDescentDataAsCoalgebra f') := by
  obtain ⟨e, ⟨i⟩⟩ := DescentData.exists_equivalence_of_sieve_eq (F.comp Adj.forget₁) f f' h
  refine ⟨(descentToCoalgebraEquivalence F hBC f).symm.trans
    (e.trans (descentToCoalgebraEquivalence F hBC f')), ⟨?_⟩⟩
  rw [Equivalence.trans_functor, Equivalence.trans_functor, Equivalence.symm_functor,
    descentToCoalgebraEquivalence_inverse, descentToCoalgebraEquivalence_functor]
  exact Functor.isoWhiskerRight (descentComparisonIso F hBC f).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((descentToCoalgebraEquivalence F hBC f).funInvIdAssoc _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ descentComparisonIso F hBC f'

end CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra
