/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Monoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# The sectionwise tensor product of sheaves maps to their tensor product

Let $`A` be a monoidal category and $`J` a Grothendieck topology such that sheafification of
$`A`-valued presheaves is compatible with tensor products. Equip $`\operatorname{Sheaf}(J, A)` with
the tensor product obtained by sheafifying the sectionwise tensor product
({name}`CategoryTheory.Sheaf.monoidalCategory`). This file constructs the canonical map
$`\operatorname{obj}(F) \otimes \operatorname{obj}(G) \to \operatorname{obj}(F \otimes G)` from the
sectionwise tensor product of two sheaves to the underlying presheaf of their tensor product, and
shows that it is natural and that morphisms out of $`F \otimes G` are determined by their
restriction along it. It gives the same description of the unit of $`\operatorname{Sheaf}(J, A)`,
the sheafification of the constant presheaf $`𝟙_A`, and identifies it with the constant sheaf
$`𝟙_A`.

## Main declarations

* {forward}`CategoryTheory.Sheaf.toTensorObj` $`F` $`G`: the canonical map
  $`\operatorname{obj}(F) \otimes \operatorname{obj}(G) \to \operatorname{obj}(F \otimes G)`.
* {forward}`CategoryTheory.Sheaf.toTensorObj_naturality`: it is natural in $`F` and $`G`.
* {forward}`CategoryTheory.Sheaf.tensorObj_hom_ext`: morphisms of sheaves out of $`F \otimes G`
  agreeing after {forward (full := CategoryTheory.Sheaf.toTensorObj)}`Sheaf.toTensorObj` $`F` $`G`
  are equal.
* {forward}`CategoryTheory.Sheaf.toTensorUnit` $`J` $`A`: the canonical map
  $`\mathbb{1}_{C^{\mathrm{op}} \Rightarrow A} \to \operatorname{obj}(\mathbb{1}_{\operatorname{Sheaf}(J, A)})`.
* {forward}`CategoryTheory.Sheaf.tensorUnit_hom_ext`: morphisms of sheaves out of
  $`\mathbb{1}_{\operatorname{Sheaf}(J, A)}` agreeing after
  {forward (full := CategoryTheory.Sheaf.toTensorUnit)}`Sheaf.toTensorUnit` $`J` $`A` are equal.
* {forward}`CategoryTheory.sheafToPresheaf_μ_eq_toTensorObj`,
  {forward}`CategoryTheory.sheafToPresheaf_ε_eq_toTensorUnit`: the lax monoidal structure of
  $`\operatorname{sheafToPresheaf}(J, A)`, as the right adjoint of sheafification, has tensor map
  {forward (full := CategoryTheory.Sheaf.toTensorObj)}`Sheaf.toTensorObj` and unit map
  {forward (full := CategoryTheory.Sheaf.toTensorUnit)}`Sheaf.toTensorUnit` $`J` $`A`.
* {forward}`CategoryTheory.Sheaf.tensorUnitIsoConstantSheaf`: the unit
  $`\mathbb{1}_{\operatorname{Sheaf}(J, A)}` is the constant sheaf $`𝟙_A`.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Sheaf

attribute [local instance] monoidalCategory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Type*} [Category* A]
  [MonoidalCategory A] [HasWeakSheafify J A] [(J.W (A := A)).IsMonoidal]

/-- The canonical map from the sectionwise tensor product of the underlying presheaves of two
sheaves to the underlying presheaf of their tensor product: the unit of sheafification followed by
the identification of the sheafified tensor product with $`F \otimes G`. -/
noncomputable def toTensorObj (F G : Sheaf J A) : F.obj ⊗ G.obj ⟶ (F ⊗ G).obj :=
  CategoryTheory.toSheafify J (F.obj ⊗ G.obj) ≫
    ((Functor.Monoidal.μIso (presheafToSheaf J A) F.obj G.obj).inv ≫
      ((sheafificationIso F).inv ⊗ₘ (sheafificationIso G).inv)).hom

/-- {lean}`Sheaf.toTensorObj F G` is the unit of sheafification followed by the identification of
the sheafified tensor product with $`F \otimes G`. -/
lemma toTensorObj_def (F G : Sheaf J A) :
    toTensorObj F G = CategoryTheory.toSheafify J (F.obj ⊗ G.obj) ≫
      ((Functor.Monoidal.μIso (presheafToSheaf J A) F.obj G.obj).inv ≫
        ((sheafificationIso F).inv ⊗ₘ (sheafificationIso G).inv)).hom :=
  (rfl)

/-- Morphisms of sheaves out of $`F \otimes G` are determined by their restriction along
{lean}`Sheaf.toTensorObj F G`. -/
lemma tensorObj_hom_ext {F G H : Sheaf J A} {f g : F ⊗ G ⟶ H}
    (h : toTensorObj F G ≫ f.hom = toTensorObj F G ≫ g.hom) : f = g := by
  refine (cancel_epi ((Functor.Monoidal.μIso (presheafToSheaf J A) F.obj G.obj).inv ≫
    ((sheafificationIso F).inv ⊗ₘ (sheafificationIso G).inv))).1 (Sheaf.hom_ext ?_)
  exact sheafify_hom_ext _ _ _ H.property (by simpa [toTensorObj_def] using h)

/-- {name}`Sheaf.toTensorObj` is natural in both sheaves. -/
@[reassoc]
lemma toTensorObj_naturality {F F' G G' : Sheaf J A} (f : F ⟶ F') (g : G ⟶ G') :
    (f.hom ⊗ₘ g.hom) ≫ toTensorObj F' G' = toTensorObj F G ≫ (f ⊗ₘ g).hom := by
  have hF : (presheafToSheaf J A).map f.hom ≫ (sheafificationIso F').inv =
      (sheafificationIso F).inv ≫ f := (sheafificationNatIso J A).inv.naturality f
  have hG : (presheafToSheaf J A).map g.hom ≫ (sheafificationIso G').inv =
      (sheafificationIso G).inv ≫ g := (sheafificationNatIso J A).inv.naturality g
  have h : (presheafToSheaf J A).map (f.hom ⊗ₘ g.hom) ≫
      (Functor.Monoidal.μIso (presheafToSheaf J A) F'.obj G'.obj).inv ≫
        ((sheafificationIso F').inv ⊗ₘ (sheafificationIso G').inv) =
      ((Functor.Monoidal.μIso (presheafToSheaf J A) F.obj G.obj).inv ≫
        ((sheafificationIso F).inv ⊗ₘ (sheafificationIso G).inv)) ≫ (f ⊗ₘ g) := by
    rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_inv,
      ← Functor.OplaxMonoidal.δ_natural_assoc, Category.assoc, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, hF, hG]
  rw [toTensorObj_def, toTensorObj_def, toSheafify_naturality_assoc, Category.assoc]
  exact congrArg (toSheafify J _ ≫ ·.hom) h

variable (J A) in
/-- The canonical map from the unit {lean}`𝟙_ (Cᵒᵖ ⥤ A)` of presheaves, the constant presheaf
$`𝟙_A`, to the underlying presheaf of the unit of sheaves: the unit of sheafification followed by
the identification of the sheafified unit with {lean}`𝟙_ (Sheaf J A)`. -/
noncomputable def toTensorUnit : 𝟙_ (Cᵒᵖ ⥤ A) ⟶ (𝟙_ (Sheaf J A)).obj :=
  CategoryTheory.toSheafify J (𝟙_ (Cᵒᵖ ⥤ A)) ≫
    (Functor.Monoidal.εIso (presheafToSheaf J A)).inv.hom

variable (J A) in
/-- {lean}`Sheaf.toTensorUnit J A` is the unit of sheafification followed by the identification of
the sheafified unit with {lean}`𝟙_ (Sheaf J A)`. -/
lemma toTensorUnit_def :
    toTensorUnit J A = CategoryTheory.toSheafify J (𝟙_ (Cᵒᵖ ⥤ A)) ≫
      (Functor.Monoidal.εIso (presheafToSheaf J A)).inv.hom :=
  (rfl)

/-- Morphisms of sheaves out of {lean}`𝟙_ (Sheaf J A)` are determined by their restriction along
{lean}`Sheaf.toTensorUnit J A`. -/
lemma tensorUnit_hom_ext {H : Sheaf J A} {f g : 𝟙_ (Sheaf J A) ⟶ H}
    (h : toTensorUnit J A ≫ f.hom = toTensorUnit J A ≫ g.hom) : f = g := by
  refine (cancel_epi (Functor.Monoidal.εIso (presheafToSheaf J A)).inv).1 (Sheaf.hom_ext ?_)
  exact sheafify_hom_ext _ _ _ H.property (by simpa [toTensorUnit_def] using h)

/-- The tensor map of {lean}`sheafToPresheaf J A`, lax monoidal as the right adjoint of the monoidal
sheafification, is {name}`Sheaf.toTensorObj`. -/
lemma _root_.CategoryTheory.sheafToPresheaf_μ_eq_toTensorObj (F G : Sheaf J A) :
    letI := (sheafificationAdjunction J A).rightAdjointLaxMonoidal
    Functor.LaxMonoidal.μ (sheafToPresheaf J A) F G = toTensorObj F G := by
  have hc (H : Sheaf J A) :
      (sheafificationAdjunction J A).counit.app H = (sheafificationIso H).inv := by
    ext1
    simp
  rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit, hc, hc]
  simp [toTensorObj_def]

variable (J A) in
/-- The unit map of {lean}`sheafToPresheaf J A`, lax monoidal as the right adjoint of the monoidal
sheafification, is {lean}`Sheaf.toTensorUnit J A`. -/
lemma _root_.CategoryTheory.sheafToPresheaf_ε_eq_toTensorUnit :
    letI := (sheafificationAdjunction J A).rightAdjointLaxMonoidal
    Functor.LaxMonoidal.ε (sheafToPresheaf J A) = toTensorUnit J A := by
  rw [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]
  simp [toTensorUnit_def]

variable (J A) in
/-- The unit of the tensor product of sheaves, the sheafification of the constant presheaf $`𝟙_A`,
is the constant sheaf $`𝟙_A`. It is characterised by
{forward}`toTensorUnit_comp_tensorUnitIsoConstantSheaf_hom_hom`. -/
noncomputable def tensorUnitIsoConstantSheaf :
    𝟙_ (Sheaf J A) ≅ (constantSheaf J A).obj (𝟙_ A) :=
  Functor.Monoidal.εIso (presheafToSheaf J A) ≪≫
    (presheafToSheaf J A).mapIso (NatIso.ofComponents fun _ ↦ Iso.refl _)

variable (J A) in
/-- Restricted along {lean}`Sheaf.toTensorUnit J A`, the identification of {lean}`𝟙_ (Sheaf J A)`
with the constant sheaf $`𝟙_A` is the unit of sheafification of the constant presheaf $`𝟙_A`. -/
@[reassoc (attr := simp)]
lemma toTensorUnit_comp_tensorUnitIsoConstantSheaf_hom_hom :
    toTensorUnit J A ≫ (tensorUnitIsoConstantSheaf J A).hom.hom =
      CategoryTheory.toSheafify J ((Functor.const Cᵒᵖ).obj (𝟙_ A)) := by
  rw [toTensorUnit_def, tensorUnitIsoConstantSheaf, Category.assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.trans_hom, Iso.inv_hom_id_assoc]
  -- The second factor is the sheafification of the componentwise identity, which is
  -- `𝟙 ((Functor.const Cᵒᵖ).obj (𝟙_ A))` by definition.
  exact (toSheafify_naturality J (𝟙 ((Functor.const Cᵒᵖ).obj (𝟙_ A)))).symm.trans
    (Category.id_comp _)

end CategoryTheory.Sheaf
