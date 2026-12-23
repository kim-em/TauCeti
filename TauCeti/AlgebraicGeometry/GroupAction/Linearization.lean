/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Linearised sheaves of modules

Let $`G` be a monoid scheme over a scheme $`S`, acting on an $`S`-scheme $`X` by
$`a : G \times X \longrightarrow X` (a {name (full := CategoryTheory.ModObj)}`ModObj` structure of
$`G` on $`X` in the cartesian monoidal category {name (full := CategoryTheory.Over)}`Over` $`S`,
whose tensor product is the fibre product over $`S`). A $`G`-linearisation of a sheaf of modules
$`M` on $`X` is an isomorphism $`\varphi : a^* M \cong \operatorname{pr}_2^* M` of sheaves of
modules on $`G \times X` satisfying

* the cocycle condition on $`G \times G \times X`:
  $`(m \times 1)^* \varphi = \operatorname{pr}_{23}^* \varphi \circ (1 \times a)^* \varphi`, and
* the unit condition: the pullback of $`\varphi` along the unit section
  $`X \longrightarrow G \times X` is the identity.

The pullback of $`\varphi` along a morphism $`d : T \longrightarrow G \times X` is read as a
morphism $`(d \gg a)^* M \longrightarrow (d \gg \operatorname{pr}_2)^* M`, Mathlib's
{name (full := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom)}`Pseudofunctor.LocallyDiscreteOpToCat.pullHom`
for the pseudofunctor of sheaves of modules, so that both conditions are plain equations of
morphisms of sheaves of modules on $`G \times G \times X` and on $`X`. For a group scheme acting on
$`X` these are the $`G`-linearised sheaves of Mumford's Geometric Invariant Theory; the line bundles
among them are the $`G`-linearised invertible sheaves, whose isomorphism classes form the
equivariant Picard group.

## Main declarations

* {forward}`TauCeti.SchemeAction.Linearization` of $`G`, $`X` and $`M`: the $`G`-linearisations of
  $`M`;
* {forward}`TauCeti.SchemeAction.LinearizedModules` of $`G` and $`X`: the category of
  $`G`-linearised sheaves of modules on $`X`, whose morphisms are the morphisms of sheaves of
  modules intertwining the linearisations, with its faithful forgetful functor
  {forward (full := TauCeti.SchemeAction.LinearizedModules.forget)}`LinearizedModules.forget`, which
  reflects isomorphisms;
* {forward}`TauCeti.SchemeAction.LinearizedModules.isoMk`: an isomorphism of the underlying sheaves
  that intertwines the linearisations is an isomorphism of linearised sheaves;
* {forward}`TauCeti.SchemeAction.Linearization.trivial`: the trivial linearisation of the structure
  sheaf, given by
  $`a^* \mathcal{O}_X \cong \mathcal{O}_{G \times X} \cong \operatorname{pr}_2^* \mathcal{O}_X`, and
  {forward (full := TauCeti.SchemeAction.LinearizedModules.trivial)}`LinearizedModules.trivial`, the
  structure sheaf with it;
* {forward}`TauCeti.SchemeAction.LinearizedInvertibleSheaf` of $`G` and $`X`: the full subcategory
  of linearised sheaves whose underlying sheaf is invertible, with its forgetful functor to the
  invertible sheaves on the underlying scheme of $`X`. Its isomorphisms are the isomorphisms of
  $`G`-linearised invertible sheaves.

## References

* D. Mumford, J. Fogarty, F. Kirwan, _Geometric Invariant Theory_, 3rd ed., Ergebnisse der
  Mathematik und ihrer Grenzgebiete (2) 34, Springer (1994), Chapter 1, §3, Definition 1.6.
* The Stacks Project, _Groupoid Schemes_, section _Equivariant quasi-coherent sheaves_.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

namespace TauCeti.SchemeAction

universe u

variable {S : Scheme.{u}} (G : Over S) [MonObj G] (X : Over S) [ModObj G X]

section FaceMaps

/-- Associativity of the action, $`g (h x) = (g h) x` on $`G \times G \times X`, on the underlying
schemes: the map $`1 \times a` followed by the action is the multiplication $`m \times 1` followed
by the action. -/
theorem mul_smul_left :
    ((α_ G G X).hom ≫ G ◁ γ[G,X]).left ≫ γ[G,X].left = (μ ▷ X).left ≫ γ[G,X].left := by
  simp only [← Over.comp_left, ModObj.mul_smul_self, Category.assoc]

/-- The point $`h x` of {lean}`X` over $`G \times G \times X` is both the projection of $`(g, h x)`
and the action on $`(h, x)`. -/
theorem whiskerLeft_smul_snd_left :
    ((α_ G G X).hom ≫ G ◁ γ[G,X]).left ≫ (snd G X).left =
      ((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left := by
  simp only [← Over.comp_left, Category.assoc, whiskerLeft_snd]

omit [ModObj G X] in
/-- The point $`x` of {lean}`X` over $`G \times G \times X` is both the projection of $`(h, x)` and
the projection of $`(g h, x)`. -/
theorem associator_snd_snd_left :
    ((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ (snd G X).left = (μ ▷ X).left ≫ (snd G X).left := by
  simp only [← Over.comp_left, Category.assoc, associator_hom_snd_snd, whiskerRight_snd]

/-- The unit section $`x \mapsto (1, x)` of $`G \times X` followed by the action is the identity. -/
theorem one_smul_left : ((λ_ X).inv ≫ η ▷ X).left ≫ γ[G,X].left = 𝟙 X.left := by
  simp only [← Over.comp_left, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id,
    Over.id_left]

omit [ModObj G X] in
/-- The unit section $`x \mapsto (1, x)` of $`G \times X` followed by the projection is the
identity. -/
theorem one_snd_left : ((λ_ X).inv ≫ η ▷ X).left ≫ (snd G X).left = 𝟙 X.left := by
  simp only [← Over.comp_left, Category.assoc, whiskerRight_snd, ← leftUnitor_hom,
    Iso.inv_hom_id, Over.id_left]

end FaceMaps

/-- A {lean}`G`-linearisation of a sheaf of modules {lean}`M` on {lean}`X`: an isomorphism
$`\varphi : a^* M \cong \operatorname{pr}_2^* M` of sheaves of modules on $`G \times X`, where $`a`
is the action and $`pr_2` the projection, satisfying the cocycle condition
$`\operatorname{pr}_{23}^* \varphi \circ (1 \times a)^* \varphi = (m \times 1)^* \varphi` on
$`G \times G \times X` and the unit condition that its pullback along the unit section
$`X \longrightarrow G \times X` is the identity.

The pullbacks of $`\varphi` are {name}`Pseudofunctor.LocallyDiscreteOpToCat.pullHom` for the
pseudofunctor of sheaves of modules: the pullback of $`\varphi` along
$`d : T \longrightarrow G \times X` is read as a morphism
$`(d \gg a)^* M \longrightarrow (d \gg \operatorname{pr}_2)^* M`, so that both conditions are
equations without further identifications. -/
structure Linearization (M : X.left.Modules) where
  /-- The isomorphism $`a^* M \cong \operatorname{pr}_2^* M` on $`G \times X`. -/
  iso : (pullback γ[G,X].left).obj M ≅ (pullback (snd G X).left).obj M
  /-- The cocycle condition on $`G \times G \times X`. -/
  cocycle :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom
        ((α_ G G X).hom ≫ G ◁ γ[G,X]).left ((μ ▷ X).left ≫ γ[G,X].left)
        (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left)
        (mul_smul_left G X) (whiskerLeft_smul_snd_left G X) ≫
      pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom
        ((α_ G G X).hom ≫ snd G (G ⊗ X)).left
        (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left)
        rfl (associator_snd_snd_left G X) =
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom (μ ▷ X).left
      ((μ ▷ X).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left) rfl rfl
  /-- The unit condition along the unit section $`X \longrightarrow G \times X`. -/
  unit :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom
      ((λ_ X).inv ≫ η ▷ X).left (𝟙 X.left) (𝟙 X.left) (one_smul_left G X) (one_snd_left G X) =
    𝟙 _

namespace Linearization

variable {G X}

/-- A linearisation is determined by its isomorphism. -/
@[ext]
theorem ext {M : X.left.Modules} {φ ψ : Linearization G X M} (h : φ.iso.hom = ψ.iso.hom) :
    φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  obtain rfl : φ = ψ := Iso.ext h
  rfl

variable (G X) in
/-- The cocycle condition for
$`a^* \mathcal{O}_X \cong \mathcal{O}_{G \times X} \cong \operatorname{pr}_2^* \mathcal{O}_X`,
stated as the field {name}`Linearization.cocycle` with this isomorphism in place. -/
private theorem trivial_cocycle :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
        (pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm).hom
        ((α_ G G X).hom ≫ G ◁ γ[G,X]).left
        ((μ ▷ X).left ≫ γ[G,X].left) (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left)
        (mul_smul_left G X) (whiskerLeft_smul_snd_left G X) ≫
      pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
        (pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm).hom
        ((α_ G G X).hom ≫ snd G (G ⊗ X)).left
        (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left)
        rfl (associator_snd_snd_left G X) =
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
      (pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm).hom
      (μ ▷ X).left ((μ ▷ X).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left) rfl rfl :=
  pullHom_pullbackObjUnitIso_comp_pullHom _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable (G X) in
/-- The unit condition for
$`a^* \mathcal{O}_X \cong \mathcal{O}_{G \times X} \cong \operatorname{pr}_2^* \mathcal{O}_X`. -/
private theorem trivial_unit :
    pullHom (F := modulesPseudofunctor)
      ((pullbackObjUnitIso γ[G,X].left).hom ≫ (pullbackObjUnitIso (snd G X).left).inv :
        (pullback γ[G,X].left).obj (𝟙_ X.left.Modules) ⟶
          (pullback (snd G X).left).obj (𝟙_ X.left.Modules))
      ((λ_ X).inv ≫ η ▷ X).left (𝟙 X.left) (𝟙 X.left) (one_smul_left G X) (one_snd_left G X) =
    𝟙 _ :=
  (pullHom_pullbackObjUnitIso _ _ _ _ _ _ _).trans (Iso.hom_inv_id _)

variable (G X) in
/-- The trivial linearisation of the structure sheaf,
$`a^* \mathcal{O}_X \cong \mathcal{O}_{G \times X} \cong \operatorname{pr}_2^* \mathcal{O}_X`. -/
def trivial : Linearization G X (𝟙_ X.left.Modules) where
  iso := pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm
  cocycle := trivial_cocycle G X
  unit := trivial_unit G X

/-- The isomorphism of the trivial linearisation is
$`a^* \mathcal{O}_X \cong \mathcal{O}_{G \times X} \cong \operatorname{pr}_2^* \mathcal{O}_X`. -/
@[simp]
lemma trivial_iso :
    (trivial G X).iso =
      pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm :=
  (rfl)

end Linearization

/-- The category of {lean}`G`-linearised sheaves of modules on {lean}`X`: sheaves of modules on
{lean}`X` together with a {lean}`G`-linearisation. -/
structure LinearizedModules where
  /-- The underlying sheaf of modules. -/
  obj : X.left.Modules
  /-- The linearisation of the underlying sheaf of modules. -/
  linearization : Linearization G X obj

namespace LinearizedModules

variable {G X}

/-- A morphism of {lean}`G`-linearised sheaves of modules: a morphism of the underlying sheaves of
modules whose pullbacks along the action and along the projection intertwine the
linearisations. -/
@[ext]
structure Hom (A B : LinearizedModules G X) where
  /-- The underlying morphism of sheaves of modules. -/
  hom : A.obj ⟶ B.obj
  /-- The underlying morphism intertwines the linearisations. -/
  comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map hom =
    (pullback γ[G,X].left).map hom ≫ B.linearization.iso.hom

attribute [reassoc] Hom.comm

instance : Category (LinearizedModules G X) where
  Hom := Hom
  id A := ⟨𝟙 A.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [Functor.map_comp, Category.assoc]
    rw [f.comm_assoc, g.comm]⟩

/-- Morphisms of linearised sheaves are equal when their underlying morphisms are. -/
@[ext]
lemma hom_ext {A B : LinearizedModules G X} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The underlying morphism of the identity is the identity. -/
@[simp]
lemma id_hom (A : LinearizedModules G X) : Hom.hom (𝟙 A) = 𝟙 A.obj :=
  (rfl)

/-- The underlying morphism of a composite is the composite. -/
@[simp, reassoc]
lemma comp_hom {A B C : LinearizedModules G X} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

/-- A morphism of the underlying sheaves of modules intertwining the linearisations is a morphism
of linearised sheaves. -/
def homMk {A B : LinearizedModules G X} (f : A.obj ⟶ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map f =
      (pullback γ[G,X].left).map f ≫ B.linearization.iso.hom) : A ⟶ B :=
  ⟨f, comm⟩

/-- The underlying morphism of {lean}`homMk f comm` is {lean}`f`. -/
@[simp]
lemma homMk_hom {A B : LinearizedModules G X} (f : A.obj ⟶ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map f =
      (pullback γ[G,X].left).map f ≫ B.linearization.iso.hom) : (homMk f comm).hom = f :=
  (rfl)

/-- The inverse of an isomorphism of the underlying sheaves of modules intertwining the
linearisations intertwines them too. -/
lemma comm_inv {A B : LinearizedModules G X} (f : A.obj ⟶ B.obj) [IsIso f]
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map f =
      (pullback γ[G,X].left).map f ≫ B.linearization.iso.hom) :
    B.linearization.iso.hom ≫ (pullback (snd G X).left).map (inv f) =
      (pullback γ[G,X].left).map (inv f) ≫ A.linearization.iso.hom := by
  rw [← cancel_mono ((pullback (snd G X).left).map f)]
  simp only [Category.assoc, comm, ← Functor.map_comp_assoc, ← Functor.map_comp,
    IsIso.inv_hom_id]
  simp

variable (G X) in
/-- The forgetful functor from linearised sheaves of modules to sheaves of modules. -/
@[expose, simps]
def forget : LinearizedModules G X ⥤ X.left.Modules where
  obj A := A.obj
  map f := f.hom

instance : (forget G X).Faithful where
  map_injective h := hom_ext h

/-- A morphism of linearised sheaves whose underlying morphism is an isomorphism is an
isomorphism: the inverse of the underlying morphism intertwines the linearisations. -/
instance : (forget G X).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    have : IsIso f.hom := by rw [forget_map] at hf; exact hf
    exact ⟨⟨homMk (inv f.hom) (comm_inv f.hom f.comm), by ext; simp, by ext; simp⟩⟩

/-- An isomorphism of the underlying sheaves of modules intertwining the linearisations is an
isomorphism of linearised sheaves. -/
def isoMk {A B : LinearizedModules G X} (e : A.obj ≅ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map e.hom =
      (pullback γ[G,X].left).map e.hom ≫ B.linearization.iso.hom) : A ≅ B where
  hom := homMk e.hom comm
  inv := homMk e.inv (by simpa using comm_inv e.hom comm)
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- The underlying morphism of {lean}`isoMk e comm` is {lean}`e.hom`. -/
@[simp]
lemma isoMk_hom_hom {A B : LinearizedModules G X} (e : A.obj ≅ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map e.hom =
      (pullback γ[G,X].left).map e.hom ≫ B.linearization.iso.hom) :
    (isoMk e comm).hom.hom = e.hom :=
  (rfl)

/-- The underlying morphism of the inverse of {lean}`isoMk e comm` is {lean}`e.inv`. -/
@[simp]
lemma isoMk_inv_hom {A B : LinearizedModules G X} (e : A.obj ≅ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map e.hom =
      (pullback γ[G,X].left).map e.hom ≫ B.linearization.iso.hom) :
    (isoMk e comm).inv.hom = e.inv :=
  (rfl)

variable (G X) in
/-- The structure sheaf with its trivial linearisation. -/
@[expose]
def trivial : LinearizedModules G X :=
  ⟨𝟙_ X.left.Modules, Linearization.trivial G X⟩

/-- The underlying sheaf of modules of the trivial linearised sheaf is the structure sheaf. -/
@[simp]
lemma trivial_obj : (trivial G X).obj = 𝟙_ X.left.Modules :=
  (rfl)

/-- The linearisation of the trivial linearised sheaf is the trivial linearisation. -/
@[simp]
lemma trivial_linearization : (trivial G X).linearization = Linearization.trivial G X :=
  (rfl)

end LinearizedModules

/-- The linearised sheaves of modules whose underlying sheaf of modules is invertible. -/
abbrev LinearizedModules.isInvertible : ObjectProperty (LinearizedModules G X) :=
  (AlgebraicGeometry.SheafOfModules.isInvertible X.left).inverseImage
    (LinearizedModules.forget G X)

/-- The category of {lean}`G`-linearised invertible sheaves on {lean}`X`, a full subcategory of the
{lean}`G`-linearised sheaves of modules. Its isomorphisms are the isomorphisms of invertible sheaves
compatible with the linearisations. -/
abbrev LinearizedInvertibleSheaf : Type _ :=
  (LinearizedModules.isInvertible G X).FullSubcategory

namespace LinearizedInvertibleSheaf

variable {G X}

variable (G X) in
/-- The structure sheaf with its trivial linearisation, as a linearised invertible sheaf. -/
def trivial : LinearizedInvertibleSheaf G X :=
  ⟨LinearizedModules.trivial G X, AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit X.left⟩

/-- The underlying linearised sheaf of the trivial linearised invertible sheaf is the trivial
linearised sheaf. -/
@[simp]
lemma trivial_obj : (trivial G X).obj = LinearizedModules.trivial G X :=
  (rfl)

variable (G X) in
/-- The forgetful functor from linearised invertible sheaves to invertible sheaves. -/
@[expose, simps!]
def forget : LinearizedInvertibleSheaf G X ⥤ AlgebraicGeometry.InvertibleSheaf X.left :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LinearizedModules.forget G X) fun A ↦ A.property

instance : (forget G X).Faithful :=
  ObjectProperty.instFaithfulFullSubcategoryLift _ _ _

instance : (forget G X).ReflectsIsomorphisms :=
  have : (forget G X ⋙ ObjectProperty.ι _).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (ObjectProperty.liftCompιIso _ _ _).symm
  reflectsIsomorphisms_of_comp _ (ObjectProperty.ι _)

end LinearizedInvertibleSheaf

end TauCeti.SchemeAction
