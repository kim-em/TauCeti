/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import TauCeti.CategoryTheory.CommSq
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent data utilities

For a descent datum $`D` for a pseudofunctor $`F` along a family
$`f : \forall i,\ X(i) \longrightarrow S`, Mathlib's morphisms
$`\operatorname{hom}_D(q, f_1, f_2, hf_1, hf_2)` carry the common composite
$`q : Y \longrightarrow S` of $`f_1 \gg f i_1` and $`f_2 \gg f i_2` as an argument. This file
records that they do not depend on $`q`
({forward (full := CategoryTheory.Pseudofunctor.DescentData.hom_congr)}`DescentData.hom_congr`),
states the cocycle condition
{name (full := CategoryTheory.Pseudofunctor.DescentData.hom_comp)}`DescentData.hom_comp` for two
morphisms whose common composites are only propositionally equal
({forward (full := CategoryTheory.Pseudofunctor.DescentData.hom_comp_hom)}`DescentData.hom_comp_hom`),
extracts component isomorphisms from an isomorphism of descent data
({forward (full := CategoryTheory.Pseudofunctor.DescentData.isoApp)}`DescentData.isoApp`,
{forward (full := CategoryTheory.Pseudofunctor.DescentData.isoApp_hom_comm)}`DescentData.isoApp_hom_comm`,
{forward (full := CategoryTheory.Pseudofunctor.DescentData.isoApp_isoMk)}`DescentData.isoApp_isoMk`),
and expresses transition maps and compatibility squares of
{name (full := CategoryTheory.Pseudofunctor.toDescentData)}`toDescentData` and
{name (full := CategoryTheory.Pseudofunctor.DescentData.pullFunctor)}`pullFunctor` in terms of
{name (full := CategoryTheory.Pseudofunctor.compIso)}`Pseudofunctor.compIso` and flexible
factorizations
({forward (full := CategoryTheory.Pseudofunctor.DescentData.toDescentData_obj_hom)}`DescentData.toDescentData_obj_hom`,
{forward (full := CategoryTheory.Pseudofunctor.DescentData.hom_toDescentData_obj_iff)}`DescentData.hom_toDescentData_obj_iff`,
{forward (full := CategoryTheory.Pseudofunctor.DescentData.pullFunctor_obj_hom_eq)}`DescentData.pullFunctor_obj_hom_eq`),
and compares the restrictions by
{name (full := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom)}`pullHom` of two
components of a family of morphisms between canonical descent data related by the gluing morphisms
({forward (full := CategoryTheory.Pseudofunctor.DescentData.pullHom_eq_comp_pullHom)}`DescentData.pullHom_eq_comp_pullHom`).
It also states the identity, cocycle and symmetry laws of the gluing isomorphisms
{name (full := CategoryTheory.Pseudofunctor.DescentData.iso)}`DescentData.iso`
({forward (full := CategoryTheory.Pseudofunctor.DescentData.iso_self)}`DescentData.iso_self`,
{forward (full := CategoryTheory.Pseudofunctor.DescentData.iso_trans)}`DescentData.iso_trans`,
{forward (full := CategoryTheory.Pseudofunctor.DescentData.iso_symm)}`DescentData.iso_symm`); the
inverse law is Mathlib's
{name (full := CategoryTheory.Pseudofunctor.DescentData.iso_inv)}`DescentData.iso_inv`.

Descent data form a groupoid when each fibre over the cover is a groupoid
({forward (full := CategoryTheory.Pseudofunctor.descentData_isGroupoid)}`Pseudofunctor.descentData_isGroupoid`).

A morphism of Mathlib's descent data $`D_1 \longrightarrow D_2` along $`f` is a family of morphisms
$`\varphi(i) : D_1(i) \longrightarrow D_2(i)` commuting with the gluing morphisms over every $`Y`
mapping to two of the $`X(i)` compatibly with the maps to $`S`. When the pairs
$`X(i_1) \times_S X(i_2)` have pullbacks, it is enough to check this on the pullbacks themselves:
every other $`Y` maps to one of them, and the gluing morphisms over $`Y` are pulled back from those
over the pullback ({forward}`CategoryTheory.Pseudofunctor.DescentData.homMkOfIsPullback`). This is
the form of the compatibility condition used when descent data are compared with coalgebras.

The argument for
{forward (full := CategoryTheory.Pseudofunctor.DescentData.homMkOfIsPullback)}`homMkOfIsPullback` is
that of Mathlib's
{name (scope := "Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime")}`CategoryTheory.Pseudofunctor.DescentData'.comm`,
which proves the same compatibility for descent data stated on chosen pullbacks.
-/

public section

open CategoryTheory Bicategory Opposite

/-- Descent data form a groupoid when each covering fibre is a groupoid. -/
instance CategoryTheory.Pseudofunctor.descentData_isGroupoid {C : Type*} [Category* C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) {ι : Type*} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)
    [∀ i, IsGroupoid (F.obj (.mk (op (X i))))] : IsGroupoid (F.DescentData f) where
  all_isIso φ :=
    letI (i : ι) : IsIso (φ.hom i) := IsGroupoid.all_isIso (φ.hom i)
    (Pseudofunctor.DescentData.isoMk (fun i ↦ asIso (φ.hom i)) φ.comm).isIso_hom

namespace CategoryTheory.Pseudofunctor.DescentData

variable {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {ι : Type*}
  {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (D : F.DescentData f)

/-- Extract the component isomorphism {lean}`D₁.obj i ≅ D₂.obj i` from an isomorphism of descent
data $`e : D_1 \cong D_2`. -/
def isoApp {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    D₁.obj i ≅ D₂.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := by
    simpa only [DescentData.comp_hom, DescentData.id_hom] using
      congrArg (fun φ : D₁ ⟶ D₁ ↦ φ.hom i) e.hom_inv_id
  inv_hom_id := by
    simpa only [DescentData.comp_hom, DescentData.id_hom] using
      congrArg (fun φ : D₂ ⟶ D₂ ↦ φ.hom i) e.inv_hom_id

/-- The forward morphism of {lean}`DescentData.isoApp e i` is the {lean}`i`-th component of
{lean}`e.hom`. -/
@[simp]
lemma isoApp_hom {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    (isoApp e i).hom = e.hom.hom i :=
  (rfl)

/-- The inverse morphism of {lean}`DescentData.isoApp e i` is the {lean}`i`-th component of
{lean}`e.inv`. -/
@[simp]
lemma isoApp_inv {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    (isoApp e i).inv = e.inv.hom i :=
  (rfl)

/-- Extracting the {lean}`i`-th component isomorphism from {lean}`Iso.refl D` gives
{lean}`Iso.refl (D.obj i)`. -/
@[simp]
lemma isoApp_refl (D : F.DescentData f) (i : ι) :
    isoApp (Iso.refl D) i = Iso.refl (D.obj i) :=
  Iso.ext rfl

/-- Extracting the {lean}`i`-th component isomorphism from {lean}`e.symm` gives
{lean}`(isoApp e i).symm`. -/
@[simp]
lemma isoApp_symm {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    isoApp e.symm i = (isoApp e i).symm :=
  Iso.ext rfl

/-- Extracting the {lean}`i`-th component isomorphism from $`e_1 \ll\gg e_2` gives
{lean}`isoApp e₁ i ≪≫ isoApp e₂ i`. -/
@[simp]
lemma isoApp_trans {D₁ D₂ D₃ : F.DescentData f} (e₁ : D₁ ≅ D₂) (e₂ : D₂ ≅ D₃) (i : ι) :
    isoApp (e₁ ≪≫ e₂) i = isoApp e₁ i ≪≫ isoApp e₂ i :=
  Iso.ext rfl

/-- The component morphisms {lean}`fun i => (isoApp e i).hom` commute with the descent-data
transition maps. -/
@[reassoc]
lemma isoApp_hom_comm {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q := by cat_disch)
    (hf₂ : f₂ ≫ f i₂ = q := by cat_disch) :
    (F.map f₁.op.toLoc).toFunctor.map (isoApp e i₁).hom ≫ D₂.hom q f₁ f₂ =
      D₁.hom q f₁ f₂ ≫ (F.map f₂.op.toLoc).toFunctor.map (isoApp e i₂).hom := by
  simpa only [isoApp_hom] using e.hom.comm q f₁ f₂ hf₁ hf₂

/-- Extracting the {lean}`i`-th component isomorphism from {lean}`DescentData.isoMk e comm` recovers
{lean}`e i`. -/
@[simp]
lemma isoApp_isoMk {D₁ D₂ : F.DescentData f} (e : ∀ i, D₁.obj i ≅ D₂.obj i)
    (comm : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
      (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
      (F.map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫ D₂.hom q f₁ f₂ =
        D₁.hom q f₁ f₂ ≫ (F.map f₂.op.toLoc).toFunctor.map (e i₂).hom) (i : ι) :
    isoApp (DescentData.isoMk e comm) i = e i :=
  Iso.ext (by simp only [isoApp_hom, isoMk_hom_hom])

/-- The morphisms {lean}`D.hom q f₁ f₂` do not depend on the common composite {lean}`q`, which is
determined by {lean}`f₁`. -/
lemma hom_congr ⦃Y : C⦄ ⦃i₁ i₂ : ι⦄ (q q' : Y ⟶ S) (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) (hq : q = q') :
    D.hom q f₁ f₂ hf₁ hf₂ = D.hom q' f₁ f₂ (hf₁.trans hq) (hf₂.trans hq) := by
  subst hq
  rfl

/-- The cocycle condition {name}`DescentData.hom_comp` for possibly different common composites. -/
@[reassoc]
lemma hom_comp_hom ⦃Y : C⦄ ⦃i₁ i₂ i₃ : ι⦄ (q q' : Y ⟶ S) (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (f₃ : Y ⟶ X i₃) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) (hf₂' : f₂ ≫ f i₂ = q')
    (hf₃ : f₃ ≫ f i₃ = q') :
    D.hom q f₁ f₂ hf₁ hf₂ ≫ D.hom q' f₂ f₃ hf₂' hf₃ =
      D.hom q f₁ f₃ hf₁ (hf₃.trans (hf₂'.symm.trans hf₂)) := by
  obtain rfl : q' = q := hf₂'.symm.trans hf₂
  exact D.hom_comp _ _ _ _ _ _ _

/-- On the diagonal, the gluing isomorphism {name}`DescentData.iso` is the identity. -/
@[simp]
lemma iso_self ⦃Y : C⦄ (q : Y ⟶ S) ⦃i : ι⦄ (g : Y ⟶ X i) (hg : g ≫ f i = q) :
    D.iso q g g hg hg = Iso.refl _ :=
  Iso.ext (D.hom_self q g hg)

/-- *The cocycle condition* for the gluing isomorphisms {name}`DescentData.iso`. -/
@[simp]
lemma iso_trans ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ i₃ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (f₃ : Y ⟶ X i₃) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) (hf₃ : f₃ ≫ f i₃ = q) :
    D.iso q f₁ f₂ hf₁ hf₂ ≪≫ D.iso q f₂ f₃ hf₂ hf₃ = D.iso q f₁ f₃ hf₁ hf₃ :=
  Iso.ext (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃)

/-- Interchanging the two maps inverts the gluing isomorphism {name}`DescentData.iso`. -/
@[simp]
lemma iso_symm ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (D.iso q f₁ f₂ hf₁ hf₂).symm = D.iso q f₂ f₁ hf₂ hf₁ :=
  rfl

/-- The transition morphisms of {lean}`(F.toDescentData f).obj M` expressed in terms of
{name}`Pseudofunctor.compIso`. -/
lemma toDescentData_obj_hom {M : F.obj (.mk (op S))} ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    ((F.toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂ =
      (F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).inv ≫
        (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) M).hom := by
  dsimp [toDescentData, DescentData.ofObj]
  rw [compIso_inv, compIso_hom]

/-- Restricting a fully faithful descent preimage to a chart recovers the given component. -/
@[simp]
lemma toDescentData_preimage_hom (hF : (F.toDescentData f).FullyFaithful)
    {M N : F.obj (.mk (op S))}
    (φ : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj N) (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.map (hF.preimage φ) = φ.hom i :=
  congrArg (fun ψ ↦ ψ.hom i) (hF.map_preimage φ)

/-- The component of the descent comparison is the inverse pseudofunctor isomorphism
associated to the corresponding commutative square. -/
lemma toDescentDataCompPullFunctorIso_hom_app_hom
    {S' : C} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p) (M : F.obj (.mk (op S))) (j : ι') :
    ((toDescentDataCompPullFunctorIso F w).hom.app M).hom j =
      (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk (w j)).op.toLoc)).inv.app M := by
  rfl

/-- The inverse descent comparison is the forward pseudofunctor square comparison. -/
lemma toDescentDataCompPullFunctorIso_inv_app_hom
    {S' : C} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p) (M : F.obj (.mk (op S))) (j : ι') :
    ((toDescentDataCompPullFunctorIso F w).inv.app M).hom j =
      (Cat.Hom.toNatIso (F.isoMapOfCommSq (CommSq.mk (w j)).op.toLoc)).hom.app M :=
  rfl

/-- A compatibility square with {lean}`((F.toDescentData f).obj M).hom` on the right-hand side
reduces, after cancelling the left {name}`compIso`, to matching {name}`compIso`
{name (full := CategoryTheory.Iso.hom)}`hom` components on both sides. -/
lemma hom_toDescentData_obj_iff {M : F.obj (.mk (op S))} ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    {T₁ T₂ : F.obj (.mk (op Y))}
    (lhs : (F.map f₁.op.toLoc).toFunctor.obj ((F.map (f i₁).op.toLoc).toFunctor.obj M) ⟶ T₁)
    (m : T₁ ⟶ T₂)
    (rhs : (F.map f₂.op.toLoc).toFunctor.obj ((F.map (f i₂).op.toLoc).toFunctor.obj M) ⟶ T₂) :
    lhs ≫ m = ((F.toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂ ≫ rhs ↔
      (F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫ lhs ≫ m =
        (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) M).hom ≫ rhs := by
  refine (iff_of_eq (congrArg (lhs ≫ m = · ≫ rhs) (toDescentData_obj_hom q f₁ f₂ hf₁ hf₂))).trans
    ?_
  rw [Category.assoc, ← Iso.eq_inv_comp]

/-- The transition morphisms of {lean}`(pullFunctor F w).obj D`, rewritten to an arbitrary common
composite {lean}`q'` and factored morphisms {lean}`f₁'`, {lean}`f₂'`. -/
@[reassoc]
lemma pullFunctor_obj_hom_eq {S' : C} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p) (D : F.DescentData f)
    ⦃Y : C⦄ (q : Y ⟶ S') ⦃j₁ j₂ : ι'⦄ (f₁ : Y ⟶ X' j₁) (f₂ : Y ⟶ X' j₂)
    (q' : Y ⟶ S) (f₁' : Y ⟶ X (α j₁)) (f₂' : Y ⟶ X (α j₂))
    (hf₁ : f₁ ≫ f' j₁ = q := by cat_disch) (hf₂ : f₂ ≫ f' j₂ = q := by cat_disch)
    (hq' : q ≫ p = q' := by cat_disch)
    (hf₁' : f₁ ≫ p' j₁ = f₁' := by cat_disch)
    (hf₂' : f₂ ≫ p' j₂ = f₂' := by cat_disch) :
    ((pullFunctor F w).obj D).hom q f₁ f₂ hf₁ hf₂ =
      (F.compIso (p' j₁).op f₁.op f₁'.op (by rw [← op_comp, hf₁']) (D.obj (α j₁))).inv ≫
        D.hom q' f₁' f₂'
          (by rw [← hq', ← hf₁', Category.assoc, w, reassoc_of% hf₁])
          (by rw [← hq', ← hf₂', Category.assoc, w, reassoc_of% hf₂]) ≫
        (F.compIso (p' j₂).op f₂.op f₂'.op (by rw [← op_comp, hf₂']) (D.obj (α j₂))).hom := by
  subst hf₁
  rw [compIso_inv, compIso_hom]
  exact (pullFunctorObj_hom w D Y (f₁ ≫ f' j₁) j₁ j₂ f₁ f₂ rfl hf₂).trans
    (pullFunctorObjHom_eq w D (f₁ ≫ f' j₁) f₁ f₂ q' f₁' f₂' rfl hf₂ hq' hf₁' hf₂')

open LocallyDiscreteOpToCat

/-- Let {lean}`ψ` be a family of morphisms $`f(i)^* N \longrightarrow f(i)^* M` and {lean}`σ'` an
endomorphism of $`q^* N`, corresponding to the endomorphism {lean}`σ` of $`f_1^* f(i_1)^* N` for
some {lean}`f₁ : Y ⟶ X i₁` and {lean}`f₂ : Y ⟶ X i₂` over $`q : Y \longrightarrow S`. If
{lean}`ψ i₁` and {lean}`ψ i₂` commute with the gluing morphisms of the canonical descent data of
{lean}`N` and {lean}`M` up to {lean}`σ`, then their restrictions to {lean}`q` satisfy
$`\operatorname{pullHom}(\psi(i_1)) = \sigma' \gg \operatorname{pullHom}(\psi(i_2))`. -/
lemma pullHom_eq_comp_pullHom {N M : F.obj (.mk (op S))}
    (ψ : ∀ i, ((F.toDescentData f).obj N).obj i ⟶ ((F.toDescentData f).obj M).obj i)
    {Y : C} (q : Y ⟶ S) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q)
    (σ : (F.map f₁.op.toLoc).toFunctor.obj ((F.map (f i₁).op.toLoc).toFunctor.obj N) ⟶
      (F.map f₁.op.toLoc).toFunctor.obj ((F.map (f i₁).op.toLoc).toFunctor.obj N))
    (σ' : (F.map q.op.toLoc).toFunctor.obj N ⟶ (F.map q.op.toLoc).toFunctor.obj N)
    (hσ : σ ≫ (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app N =
      (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app N ≫ σ')
    (hψ : (F.map f₁.op.toLoc).toFunctor.map (ψ i₁) ≫
        ((F.toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂ =
      (σ ≫ ((F.toDescentData f).obj N).hom q f₁ f₂ hf₁ hf₂) ≫
        (F.map f₂.op.toLoc).toFunctor.map (ψ i₂)) :
    pullHom (M₁ := N) (M₂ := M) (ψ i₁) f₁ q q hf₁ hf₁ =
      σ' ≫ pullHom (M₁ := N) (M₂ := M) (ψ i₂) f₂ q q hf₂ hf₂ := by
  -- Retype the components of `ψ` as morphisms of pullbacks.
  obtain ⟨ψ', rfl⟩ : ∃ ψ' : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj N ⟶
      (F.map (f i).op.toLoc).toFunctor.obj M, ψ' = ψ := ⟨ψ, rfl⟩
  -- The gluing morphisms of `M|_f` and `N|_f` are composites of composition isomorphisms
  -- (`toDescentData_obj_hom`). The final `exact` only identifies the objects
  -- `((F.toDescentData f).obj _).obj i` with the pullbacks `(F.map (f i).op.toLoc).obj _`, which
  -- hold by definition but cannot be rewritten inside the dependent types of the morphisms.
  have hψ' : (F.map f₁.op.toLoc).toFunctor.map (ψ' i₁) ≫
        (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app M ≫
      (F.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app M =
      (σ ≫ (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app N ≫
      (F.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app N) ≫
        (F.map f₂.op.toLoc).toFunctor.map (ψ' i₂) := by
    simp only [toDescentData_obj_hom, compIso_inv, compIso_hom] at hψ
    exact hψ
  rw [map_eq_pullHom (ψ' i₁) f₁ q q hf₁ hf₁, map_eq_pullHom (ψ' i₂) f₂ q q hf₂ hf₂] at hψ'
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Category.assoc,
    Cat.Hom.hom_inv_id_toNatTrans_app_assoc] at hψ'
  rwa [reassoc_of% hσ, cancel_epi, ← Category.assoc, cancel_mono] at hψ'

section SectionPullback

variable {Z : C} {Y : ι → C} (d : ∀ i, Y i ⟶ Z)
  {Z' : C} {Y' : ι → C} (d' : ∀ i, Y' i ⟶ Z')
  (σ : Z' ⟶ Z) (σ' : ∀ i, Y' i ⟶ Y i) (w : ∀ i, σ' i ≫ d i = d' i ≫ σ)

/-- The restricted transition has the two pullback comparisons around the pulled-back map. -/
lemma pullFunctorObjHom_eq_mapComp_inv_comp_pullHom_comp_mapComp_hom
    (D : F.DescentData d)
    {W : C} {W' : C} (r : W' ⟶ W)
    (q : W ⟶ Z) (q' : W' ⟶ Z')
    {i j : ι} (a : W ⟶ Y i) (b : W ⟶ Y j) (ha : a ≫ d i = q) (hb : b ≫ d j = q)
    (a' : W' ⟶ Y' i) (b' : W' ⟶ Y' j) (ha' : a' ≫ d' i = q') (hb' : b' ≫ d' j = q')
    (wa : r ≫ a = a' ≫ σ' i) (wb : r ≫ b = b' ≫ σ' j) :
    let c₁ := (F.mapComp (σ' i).op.toLoc a'.op.toLoc).inv.toNatTrans.app (D.obj i)
    let c₂ := (F.mapComp (σ' j).op.toLoc b'.op.toLoc).hom.toNatTrans.app (D.obj j)
    DescentData.pullFunctorObjHom (α := _root_.id) (p := σ) (p' := σ') w D q' a' b' ha' hb' =
      c₁ ≫ pullHom (D.hom q a b ha hb) r (a' ≫ σ' i) (b' ≫ σ' j) wa wb ≫ c₂ := by
  have hr := CommSq.vert_comp_w_of_eq wa (w i) ha ha'
  rw [DescentData.pullFunctorObjHom_eq _ _ _ _ _ (q' ≫ σ) (a' ≫ σ' i) (b' ≫ σ' j)
    ha' hb' rfl rfl rfl, D.pullHom_hom r q (q' ≫ σ) hr a b ha hb _ _ wa wb]
  simp only [op_comp, Quiver.Hom.comp_toLoc, mapComp'_eq_mapComp]
  -- In this comparison the pseudonatural transformation is the identity.
  rfl

end SectionPullback

variable {D₁ D₂ : F.DescentData f}

/-- *Morphisms of descent data are checked on pullbacks.* Given, for all $`i, j`, a pullback square
$`P(i, j)` of $`f(i)` and $`f(j)` with projections $`p_1 i j` and $`p_2 i j`, a family of morphisms
$`\varphi(i) : D_1(i) \longrightarrow D_2(i)` which commutes with the gluing morphisms over every
$`P(i, j)` is a morphism of descent data. -/
def homMkOfIsPullback (φ : ∀ i, D₁.obj i ⟶ D₂.obj i) {P : ι → ι → C}
    {p₁ : ∀ i j, P i j ⟶ X i} {p₂ : ∀ i j, P i j ⟶ X j}
    (h : ∀ i j, IsPullback (p₁ i j) (p₂ i j) (f i) (f j))
    (comm : ∀ i j, (F.map (p₁ i j).op.toLoc).toFunctor.map (φ i) ≫
        D₂.hom (p₁ i j ≫ f i) (p₁ i j) (p₂ i j) rfl (h i j).w.symm =
      D₁.hom (p₁ i j ≫ f i) (p₁ i j) (p₂ i j) rfl (h i j).w.symm ≫
        (F.map (p₂ i j).op.toLoc).toFunctor.map (φ j)) :
    D₁ ⟶ D₂ where
  hom := φ
  comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
    -- `Y` maps to the pullback `P i₁ i₂` by `g`, and the gluing morphisms over `Y` are the
    -- pullbacks along `g` of those over `P i₁ i₂`.
    let g := (h i₁ i₂).lift f₁ f₂ (hf₁.trans hf₂.symm)
    have hg₁ : g ≫ p₁ i₁ i₂ = f₁ := (h i₁ i₂).lift_fst _ _ _
    have hg₂ : g ≫ p₂ i₁ i₂ = f₂ := (h i₁ i₂).lift_snd _ _ _
    have hq : g ≫ p₁ i₁ i₂ ≫ f i₁ = q := by rw [reassoc_of% hg₁, hf₁]
    rw [← D₁.pullHom_hom g _ q hq _ _ rfl (h i₁ i₂).w.symm _ _ hg₁ hg₂,
      ← D₂.pullHom_hom g _ q hq _ _ rfl (h i₁ i₂).w.symm _ _ hg₁ hg₂]
    -- Move `φ` across the comparison isomorphisms of `F` by their naturality, and apply `comm`
    -- pulled back along `g`.
    dsimp only [pullHom]
    rw [mapComp'_hom_naturality_assoc, ← Functor.map_comp_assoc, comm, Functor.map_comp_assoc,
      mapComp'_inv_naturality]
    simp only [Category.assoc]

/-- The components of {lean}`homMkOfIsPullback φ h comm` are the given morphisms {lean}`φ i`. -/
@[simp]
lemma homMkOfIsPullback_hom (φ : ∀ i, D₁.obj i ⟶ D₂.obj i) {P : ι → ι → C}
    {p₁ : ∀ i j, P i j ⟶ X i} {p₂ : ∀ i j, P i j ⟶ X j}
    (h : ∀ i j, IsPullback (p₁ i j) (p₂ i j) (f i) (f j))
    (comm : ∀ i j, (F.map (p₁ i j).op.toLoc).toFunctor.map (φ i) ≫
        D₂.hom (p₁ i j ≫ f i) (p₁ i j) (p₂ i j) rfl (h i j).w.symm =
      D₁.hom (p₁ i j ≫ f i) (p₁ i j) (p₂ i j) rfl (h i j).w.symm ≫
        (F.map (p₂ i j).op.toLoc).toFunctor.map (φ j)) (i : ι) :
    (homMkOfIsPullback φ h comm).hom i = φ i :=
  -- The body of `homMkOfIsPullback` is not exposed, so this is not a `rfl` lemma for `dsimp`
  -- outside this module.
  by rfl

end CategoryTheory.Pseudofunctor.DescentData
