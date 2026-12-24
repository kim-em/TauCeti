/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Preadditive
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting half-braidings along a monoidal functor

Let $`F \colon C \to D` be a strong monoidal functor. A half-braiding
$`\beta U : X \otimes U \cong U \otimes X` on an object $`X` of $`C` is carried by $`F` to a
half-braiding relative to $`F` on $`F(X)`, with components
$`F(X) \otimes F(U) \cong F(X \otimes U) \cong F(U \otimes X) \cong F(U) \otimes F(X)` obtained by
conjugating $`F(\beta(U))` with the tensorator $`\mu` of $`F`
({forward (full := CategoryTheory.HalfBraiding.map)}`HalfBraiding.map`). This gives a functor
{forward}`CategoryTheory.Functor.RelativeCenter.ofCenter` applied to $`F` from the Drinfeld centre
{name}`CategoryTheory.Center` of $`C` to the centre of $`F`, the relative centre $`Z(F)` of
Gainutdinov–Haferkamp–Schweigert. It is monoidal, with tensorator and unit those of $`F`, and it is
additive or $`R`-linear whenever $`F` is.

For the identity functor of $`C`, a half-braiding relative to $`\mathbb{1}_C` is the same as a
half-braiding, the compatibility with the unit being automatic
({name}`CategoryTheory.HalfBraiding.β_tensorUnit_hom`). So
{forward}`CategoryTheory.Functor.RelativeCenter.ofCenter` applied to $`\mathbb{1}_C` (the identity
functor of $`C`) is an equivalence, {forward}`CategoryTheory.Functor.RelativeCenter.centerEquiv` for
$`C`, from {name}`CategoryTheory.Center` of $`C` to the centre of $`\mathbb{1}_C`, whose inverse
{forward}`CategoryTheory.Functor.RelativeCenter.toCenter` for $`C` keeps the half-braiding. This
equivalence is monoidal, with
{forward (full := CategoryTheory.Functor.RelativeCenter.toCenter)}`toCenter` for $`C` monoidal with
identity unit and tensorator. It identifies the relative centre with the Drinfeld centre in the
absolute case.

## Main declarations

* {forward}`CategoryTheory.HalfBraiding.map`: the half-braiding relative to $`F` on $`F(X)`
  induced by a half-braiding on $`X`;
* {forward}`CategoryTheory.Functor.RelativeCenter.ofCenter`: the monoidal functor
  $`\operatorname{Center}(C) \to Z(F)`;
* {forward}`CategoryTheory.Functor.RelativeCenter.centerEquiv`: the monoidal equivalence
  $`\operatorname{Center}(C) \simeq Z(\mathbb{1}_C)`, with inverse
  {forward}`CategoryTheory.Functor.RelativeCenter.toCenter`.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Section 3.2.
* The construction follows Mathlib's {name}`CategoryTheory.Center`, by Kim Morrison.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace HalfBraiding

variable {X : C} (b : HalfBraiding X) (F : C ⥤ D) [F.Monoidal]

/-- The half-braiding relative to a monoidal functor {lean}`F` on {lean}`F.obj X` induced by a
half-braiding {lean}`b` on {lean}`X`: its component at $`U` is the image under $`F` of the component
$`\beta(U)` of $`b`, conjugated by the tensorator of {lean}`F`. -/
def map : F.RelativeHalfBraiding (F.obj X) where
  β U := Functor.Monoidal.μIso F X U ≪≫ F.mapIso (b.β U) ≪≫ (Functor.Monoidal.μIso F U X).symm
  monoidal U U' := by
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.Monoidal.μIso_inv, b.monoidal, Functor.map_comp, Category.assoc,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
      Functor.Monoidal.whiskerLeft_μ_δ_assoc]
    monoidal
  unit := by
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.Monoidal.μIso_inv, β_tensorUnit_hom, Functor.map_comp,
      Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_leftUnitor_inv]
    simp
  naturality f := by
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.Monoidal.μIso_inv]
    rw [μ_natural_right_assoc, ← F.map_comp_assoc, b.naturality]
    simp

/-- The components of the transported half-braiding. -/
@[simp]
theorem map_β_hom (U : C) : ((b.map F).β U).hom = μ F X U ≫ F.map (b.β U).hom ≫ δ F U X :=
  (rfl)

/-- The inverse components of the transported half-braiding. -/
@[simp]
theorem map_β_inv (U : C) : ((b.map F).β U).inv = μ F U X ≫ F.map (b.β U).inv ≫ δ F X U := by
  simp [map]

/-- Transporting a half-braiding along the identity functor does not change its components. -/
theorem map_id_β_hom (U : C) : ((b.map (𝟭 C)).β U).hom = (b.β U).hom := by
  simp

end HalfBraiding

namespace Functor.RelativeCenter

section ofCenter

variable (F : C ⥤ D) [F.Monoidal]

/-- The functor from the Drinfeld centre of {lean}`C` to the centre of a monoidal functor
{lean}`F : C ⥤ D`, sending $`(X, b)` to $`(F(X), \operatorname{map}(b, F))` and a morphism $`f` to
the image under $`F` of the underlying morphism of $`f`. -/
@[expose]
def ofCenter : Center C ⥤ F.RelativeCenter where
  obj X := ⟨F.obj X.1, X.2.map F⟩
  map f := ⟨F.map f.f, fun U ↦ by
    simp only [HalfBraiding.map_β_hom]
    rw [μ_natural_left_assoc, ← F.map_comp_assoc, f.comm]
    simp⟩
  map_id X := by ext; exact F.map_id _
  map_comp f g := by ext; exact F.map_comp _ _

/-- The underlying object of the image of {lean}`X` under {lean}`ofCenter F`. -/
@[simp] lemma ofCenter_obj_obj (X : Center C) : ((ofCenter F).obj X).obj = F.obj X.1 := rfl

/-- The half-braiding of the image of {lean}`X` under {lean}`ofCenter F`. -/
@[simp] lemma ofCenter_obj_halfBraiding (X : Center C) :
    ((ofCenter F).obj X).halfBraiding = X.2.map F := rfl

/-- The underlying morphism of the image of {lean}`f` under {lean}`ofCenter F`. -/
@[simp] lemma ofCenter_map_f {X Y : Center C} (f : X ⟶ Y) : ((ofCenter F).map f).f = F.map f.f :=
  rfl

/-- The unit {name}`ε` of {lean}`F` commutes with the half-braiding of the unit of the centre,
transported along {lean}`F`, and the half-braiding of the unit of the centre of {lean}`F`. -/
private lemma ε_comm (U : C) :
    ε F ▷ F.obj U ≫ μ F (𝟙_ C) U ≫ F.map ((λ_ U).hom ≫ (ρ_ U).inv) ≫ δ F U (𝟙_ C) =
      ((λ_ (F.obj U)).hom ≫ (ρ_ (F.obj U)).inv) ≫ F.obj U ◁ ε F := by
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, Functor.Monoidal.whiskerRight_ε_η_assoc]

/-- The tensorator {name}`μ` of {lean}`F` commutes with the half-braiding of a tensor product in the
centre, transported along {lean}`F`, and the tensor product of the transported half-braidings. -/
private lemma μ_comm {X Y : C} (bX : HalfBraiding X) (bY : HalfBraiding Y) (U : C) :
    μ F X Y ▷ F.obj U ≫ μ F (X ⊗ Y) U ≫
        F.map ((α_ X Y U).hom ≫ X ◁ (bY.β U).hom ≫ (α_ X U Y).inv ≫ (bX.β U).hom ▷ Y ≫
          (α_ U X Y).hom) ≫ δ F U (X ⊗ Y) =
      ((α_ _ _ _).hom ≫ F.obj X ◁ (μ F Y U ≫ F.map (bY.β U).hom ≫ δ F U Y) ≫ (α_ _ _ _).inv ≫
        (μ F X U ≫ F.map (bX.β U).hom ≫ δ F U X) ▷ F.obj Y ≫ (α_ _ _ _).hom) ≫
        F.obj U ◁ μ F X Y := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]

-- The objects and half-braidings of the unit and of tensor products in `Center C` are
-- definitionally those of `C`, which is what `ε_comm` and `μ_comm` are stated for. Instance
-- bodies are exposed, so these private lemmas enter through tactic proofs.
/-- Transporting half-braidings along a monoidal functor {lean}`F` is monoidal, with the unit and
tensorator of {lean}`F` as unit and tensorator. -/
noncomputable instance : (ofCenter F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (Functor.Monoidal.εIso F) fun U ↦ by
        rw [tensorUnit_halfBraiding, RelativeHalfBraiding.tensorUnit_β_hom]
        exact ε_comm F U
      μIso X Y := isoMk (Functor.Monoidal.μIso F X.1 Y.1) fun U ↦ by
        rw [tensor_halfBraiding, RelativeHalfBraiding.tensor_β_hom]
        exact μ_comm F X.2 Y.2 U
      μIso_hom_natural_left f X := by ext; exact μ_natural_left F f.f X.1
      μIso_hom_natural_right X f := by ext; exact μ_natural_right F X.1 f.f
      associativity X Y Z := by ext; exact LaxMonoidal.associativity F X.1 Y.1 Z.1
      left_unitality X := by ext; exact LaxMonoidal.left_unitality F X.1
      right_unitality X := by ext; exact LaxMonoidal.right_unitality F X.1 }

/-- The unit of {lean}`ofCenter F` has underlying morphism the unit of {lean}`F`. -/
@[simp] lemma ofCenter_ε_f : (ε (ofCenter F)).f = ε F := rfl

/-- The counit of {lean}`ofCenter F` has underlying morphism the counit of {lean}`F`. -/
@[simp] lemma ofCenter_η_f : (η (ofCenter F)).f = η F := rfl

/-- The tensorator of {lean}`ofCenter F` has underlying morphism the tensorator of {lean}`F`. -/
@[simp] lemma ofCenter_μ_f (X Y : Center C) : (μ (ofCenter F) X Y).f = μ F X.1 Y.1 := rfl

/-- The inverse tensorator of {lean}`ofCenter F` has underlying morphism that of {lean}`F`. -/
@[simp] lemma ofCenter_δ_f (X Y : Center C) : (δ (ofCenter F) X Y).f = δ F X.1 Y.1 := rfl

section Linear

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D] [MonoidalPreadditive D]
  [F.Additive]

/-- Transporting half-braidings along an additive monoidal functor is additive. -/
instance : (ofCenter F).Additive where
  map_add {_ _ f g} := by ext; exact F.map_add (f := f.f) (g := g.f)

variable (R : Type*) [Semiring R] [CategoryTheory.Linear R C] [MonoidalLinear R C]
  [CategoryTheory.Linear R D] [MonoidalLinear R D] [F.Linear R]

/-- Transporting half-braidings along an {lean}`R`-linear monoidal functor is {lean}`R`-linear. -/
instance : (ofCenter F).Linear R where
  map_smul {_ _} f r := by ext; exact F.map_smul r f.f

end Linear

end ofCenter

section id

-- In the centre of `𝟭 C` the objects `U` appear as `(𝟭 C).obj U`, and the objects of `Center C`
-- and of the centre of `𝟭 C` related by `toCenter C` appear as `((toCenter C).obj _).1`; these
-- agree with objects of `C` only up to unfolding `𝟭 C` and `toCenter C`, which `simp` does not see
-- through. The lemmas below state, in terms of `C`, the commutation conditions for the identity
-- components of the unit and counit of `centerEquiv C` and of the unit and tensorator of
-- `toCenter C`, and are applied by `exact`, which unfolds these definitions.

private lemma id_whiskerRight_comp_eq {X U : C} {f g : X ⊗ U ⟶ U ⊗ X} (h : f = g) :
    𝟙 X ▷ U ≫ f = g ≫ U ◁ 𝟙 X := by
  simp [h]

private lemma id_associativity (X Y Z : C) :
    𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ := by
  simp

private lemma id_left_unitality (X : C) : (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom := by
  simp

private lemma id_right_unitality (X : C) : (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom := by
  simp

-- The tensorators of `toCenter C` and `ofCenter (𝟭 C)` and the counit of `centerEquiv C` all have
-- identity underlying morphisms, so the condition `leftAdjoint_μ` for `centerEquiv C` is the
-- equation below in `C`. It is applied by `exact`, which unfolds `centerEquiv C`.
private lemma id_leftAdjoint_μ (X Y : C) : 𝟙 (X ⊗ Y) = 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 X ⊗ₘ 𝟙 Y) := by
  simp

variable (C)

/-- The functor from the centre of the identity functor of {lean}`C` to the centre of {lean}`C`: a
half-braiding relative to {lean}`𝟭 C` is a half-braiding. -/
@[expose, simps]
def toCenter : (𝟭 C).RelativeCenter ⥤ Center C where
  obj X := ⟨X.obj,
    { β := X.halfBraiding.β
      monoidal U U' := by simpa using X.halfBraiding.monoidal U U'
      naturality f := X.halfBraiding.naturality f }⟩
  map f := ⟨f.f, f.comm⟩

/-- Transporting half-braidings along the identity functor of {lean}`C` is an equivalence from the
centre of {lean}`C` to the centre of {lean}`𝟭 C`, with inverse {lean}`toCenter C`. -/
@[expose, simps! functor inverse unitIso_hom_app_f unitIso_inv_app_f counitIso_hom_app_f
  counitIso_inv_app_f]
def centerEquiv : Center C ≌ (𝟭 C).RelativeCenter where
  functor := ofCenter (𝟭 C)
  inverse := toCenter C
  unitIso := NatIso.ofComponents
    (fun X ↦ Center.mkIso (Iso.refl X.1) fun U ↦ by
      exact id_whiskerRight_comp_eq (HalfBraiding.map_id_β_hom X.2 U))
    fun f ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents
    (fun X ↦ isoMk (Iso.refl X.obj) fun U ↦ by
      exact id_whiskerRight_comp_eq (HalfBraiding.map_id_β_hom ((toCenter C).obj X).2 U).symm)
    fun f ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm
  functor_unitIso_comp X := by ext; exact Category.id_comp _

-- The unit and tensor products of the centre of `𝟭 C` have, after `toCenter C`, the same
-- half-braidings as the unit and tensor products of `Center C`: the relative unit and tensor
-- half-braidings for `𝟭 C` unfold to the absolute ones, since the unit and tensorator of `𝟭 C`
-- are identities. These are the conditions on the identity unit and tensorator of `toCenter C`
-- below. After the rewrites both sides have the same components, but the two equations are
-- typed with the objects `((toCenter C).obj _).1` and their definitional values in `C`, which
-- rewriting cannot identify, so `rfl` closes them.

private lemma toCenter_obj_tensorUnit_β (U : C) :
    (((toCenter C).obj (𝟙_ _)).2.β U).hom = ((𝟙_ (Center C)).2.β U).hom := by
  rw [toCenter_obj_snd_β, tensorUnit_halfBraiding, RelativeHalfBraiding.tensorUnit_β_hom,
    Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  rfl

private lemma toCenter_obj_tensor_β (X Y : (𝟭 C).RelativeCenter) (U : C) :
    (((toCenter C).obj (X ⊗ Y)).2.β U).hom =
      (((toCenter C).obj X ⊗ (toCenter C).obj Y).2.β U).hom := by
  rw [toCenter_obj_snd_β, tensor_halfBraiding, RelativeHalfBraiding.tensor_β_hom, Center.tensor_β]
  rfl

/-- The functor of {lean}`centerEquiv C` is the monoidal functor {lean}`ofCenter (𝟭 C)`. -/
noncomputable instance : (centerEquiv C).functor.Monoidal :=
  inferInstanceAs (ofCenter (𝟭 C)).Monoidal

/-- The functor {lean}`toCenter C` is monoidal, with identity unit and tensorator: the unit and
tensor products of the centre of {lean}`𝟭 C` have the same objects and half-braidings as those of
{lean}`Center C`. -/
noncomputable instance : (toCenter C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Center.mkIso (Iso.refl _) fun U ↦ by
        exact id_whiskerRight_comp_eq (toCenter_obj_tensorUnit_β C U)
      μIso X Y := Center.mkIso (Iso.refl _) fun U ↦ by
        exact id_whiskerRight_comp_eq (toCenter_obj_tensor_β C X Y U)
      μIso_hom_natural_left _ _ := by
        ext; exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right _ _ := by
        ext; exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity X Y Z := by ext; exact id_associativity X.obj Y.obj Z.obj
      left_unitality X := by ext; exact id_left_unitality X.obj
      right_unitality X := by ext; exact id_right_unitality X.obj }

/-- The unit of {lean}`toCenter C` has identity underlying morphism. -/
@[simp] lemma toCenter_ε_f : (ε (toCenter C)).f = 𝟙 _ := rfl

/-- The counit of {lean}`toCenter C` has identity underlying morphism. -/
@[simp] lemma toCenter_η_f : (η (toCenter C)).f = 𝟙 _ := rfl

/-- The tensorator of {lean}`toCenter C` has identity underlying morphism. -/
@[simp] lemma toCenter_μ_f (X Y : (𝟭 C).RelativeCenter) : (μ (toCenter C) X Y).f = 𝟙 _ := rfl

/-- The inverse tensorator of {lean}`toCenter C` has identity underlying morphism. -/
@[simp] lemma toCenter_δ_f (X Y : (𝟭 C).RelativeCenter) : (δ (toCenter C) X Y).f = 𝟙 _ := rfl

/-- The inverse of {lean}`centerEquiv C` is the monoidal functor {lean}`toCenter C`. -/
noncomputable instance : (centerEquiv C).inverse.Monoidal :=
  inferInstanceAs (toCenter C).Monoidal

/-- {lean}`centerEquiv C` is a monoidal equivalence. -/
instance : (centerEquiv C).IsMonoidal where
  leftAdjoint_ε := by ext; exact (Category.comp_id _).symm
  leftAdjoint_μ X Y := by
    ext; exact id_leftAdjoint_μ X.obj Y.obj

end id

end Functor.RelativeCenter

end CategoryTheory
