/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant modules and modules over the skew monoid algebra

Let a monoid $`\Gamma` act on a ring $`A` by ring endomorphisms ({name}`MulSemiringAction` Γ A). A
_$`\Gamma`-equivariant $`A`-module_ is an $`A`-module $`M` with a distributive action of $`\Gamma`
satisfying $`g \cdot (a \cdot m) = (g \cdot a) \cdot (g \cdot m)`, Mathlib's
{name}`SMulDistribClass` Γ A M; its morphisms are the $`A`-linear maps commuting with the action of
$`\Gamma`. They form the category {forward}`TauCeti.EquivariantModuleCat` A Γ.

The _skew monoid algebra_ $`A \rtimes \Gamma` is Mathlib's {name}`SkewMonoidAlgebra` A Γ, with
multiplication
$`\operatorname{single}(g, a) \operatorname{single}(h, b) = \operatorname{single}(g h, a (g \cdot b))`.
This file proves that equivariant modules are exactly the left modules over $`A \rtimes \Gamma`:

* an equivariant module $`M` is an $`A \rtimes \Gamma`-module by
  $`\operatorname{single}(g, a) \cdot m = a \cdot g \cdot m`;
* conversely a left $`A \rtimes \Gamma`-module $`M` is an $`A`-module through
  $`a \mapsto \operatorname{single}(1, a)` and carries an action of $`\Gamma` through
  $`g \mapsto \operatorname{single}(g, 1)`; the identity
  $`\operatorname{single}(g, 1) \operatorname{single}(1, a) = \operatorname{single}(1, g \cdot a) \operatorname{single}(g, 1)`
  is the compatibility $`g \cdot (a \cdot m) = (g \cdot a) \cdot (g \cdot m)`.

These two constructions are inverse equivalences of categories
{forward}`TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`. For the trivial action
of $`\Gamma` on a commutative ring $`k`, $`k \rtimes \Gamma` is the monoid algebra $`k[\Gamma]` and
an equivariant module is a representation of $`\Gamma`; the construction follows Mathlib's
equivalence between representations and $`k[\Gamma]`-modules,
{name (scope := "Mathlib.RepresentationTheory.Rep.Iso")}`Rep.equivalenceModuleMonoidAlgebra`.

## Main definitions

* {forward}`TauCeti.EquivariantModuleCat` A Γ: the category of $`\Gamma`-equivariant $`A`-modules.
* The {name}`Module` ({name}`SkewMonoidAlgebra` A Γ) instance on an equivariant module, through the
  action {name}`SkewMonoidAlgebra.toAddMonoidEnd` of $`A \rtimes \Gamma`.
* {forward}`TauCeti.EquivariantModuleCat.ofModule`: a module over $`A \rtimes \Gamma` as an
  equivariant module, with {forward}`TauCeti.EquivariantModuleCat.ofModuleAddEquiv` its
  identification with the module.
* {forward}`TauCeti.EquivariantModuleCat.toModuleSkewMonoidAlgebra`: the functor to modules over
  $`A \rtimes \Gamma`.
* {forward}`TauCeti.EquivariantModuleCat.ofModuleSkewMonoidAlgebra`: the functor from modules over
  $`A \rtimes \Gamma`.
* {forward}`TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`: the equivalence of
  categories between equivariant $`A`-modules and left modules over $`A \rtimes \Gamma`.

## Main results

* {forward}`TauCeti.EquivariantModuleCat.single_smul`:
  $`\operatorname{single}(g, a) \cdot m = a \cdot g \cdot m`.
* {forward}`TauCeti.EquivariantModuleCat.ofModuleAddEquiv_smul_eq_single_one_smul` and
  {forward}`TauCeti.EquivariantModuleCat.ofModuleAddEquiv_smul_eq_of_smul`: on a module over
  $`A \rtimes \Gamma`, $`a` acts by $`\operatorname{single}(1, a)` and $`g` by
  $`\operatorname{single}(g, 1)`.

## References

* I. Reiten and C. Riedtmann, *Skew group algebras in the representation theory of Artin
  algebras*, J. Algebra 92 (1985), 224–282.
-/

public noncomputable section

open CategoryTheory

universe v u w

namespace TauCeti

variable (A : Type u) (Γ : Type w) [Ring A] [Monoid Γ] [MulSemiringAction Γ A]

/-- A _{lean}`Γ`-equivariant {lean}`A`-module_: an {lean}`A`-module with a distributive action of
{lean}`Γ` satisfying $`g \cdot (a \cdot m) = (g \cdot a) \cdot (g \cdot m)`. With the
{lean}`A`-linear maps commuting with {lean}`Γ` as morphisms these form a category, equivalent to the
category of left modules over the skew monoid algebra {lean}`SkewMonoidAlgebra A Γ`
({forward}`TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`). -/
structure EquivariantModuleCat where
  /-- The underlying type. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module A carrier]
  [isDistribMulAction : DistribMulAction Γ carrier]
  [isSMulDistribClass : SMulDistribClass Γ A carrier]

attribute [instance] EquivariantModuleCat.isAddCommGroup EquivariantModuleCat.isModule
  EquivariantModuleCat.isDistribMulAction EquivariantModuleCat.isSMulDistribClass

namespace EquivariantModuleCat

variable {A Γ}

instance : CoeSort (EquivariantModuleCat.{v} A Γ) (Type v) :=
  ⟨carrier⟩

attribute [coe] carrier

variable (A Γ) in
/-- The equivariant module with underlying type {lean}`M`. -/
abbrev of (M : Type v) [AddCommGroup M] [Module A M] [DistribMulAction Γ M]
    [SMulDistribClass Γ A M] : EquivariantModuleCat.{v} A Γ :=
  ⟨M⟩

@[simp]
theorem coe_of (M : Type v) [AddCommGroup M] [Module A M] [DistribMulAction Γ M]
    [SMulDistribClass Γ A M] : (of A Γ M : Type v) = M :=
  rfl

/-- A morphism of equivariant modules: an {lean}`A`-linear map commuting with the action of
{lean}`Γ`. -/
structure Hom (X Y : EquivariantModuleCat.{v} A Γ) where
  /-- The underlying {lean}`A`-linear map. -/
  hom : X →ₗ[A] Y
  /-- The underlying map commutes with the action of {lean}`Γ`. -/
  comm (g : Γ) (x : X) : hom (g • x) = g • hom x

attribute [simp] Hom.comm

instance : Category (EquivariantModuleCat.{v} A Γ) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ ↦ rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun _ _ ↦ by simp⟩

/-- Two morphisms of equivariant modules agree when their underlying linear maps agree. -/
@[ext]
theorem hom_ext {X Y : EquivariantModuleCat.{v} A Γ} {f g : X ⟶ Y} (h : f.hom = g.hom) :
    f = g := by
  cases f; cases g; congr

@[simp]
theorem id_hom (X : EquivariantModuleCat.{v} A Γ) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem comp_hom {X Y Z : EquivariantModuleCat.{v} A Γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  (rfl)

/-- The morphism of equivariant modules given by an {lean}`A`-linear map commuting with {lean}`Γ`.
-/
abbrev homMk {X Y : EquivariantModuleCat.{v} A Γ} (f : X →ₗ[A] Y)
    (hf : ∀ (g : Γ) (x : X), f (g • x) = g • f x) : X ⟶ Y :=
  ⟨f, hf⟩

/-- The isomorphism of equivariant modules given by an {lean}`A`-linear equivalence commuting with
{lean}`Γ`. -/
def isoMk {X Y : EquivariantModuleCat.{v} A Γ} (e : X ≃ₗ[A] Y)
    (he : ∀ (g : Γ) (x : X), e (g • x) = g • e x) : X ≅ Y where
  hom := homMk e.toLinearMap he
  inv := homMk e.symm.toLinearMap fun g y ↦ e.injective (by simp [he])
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
theorem isoMk_hom_hom {X Y : EquivariantModuleCat.{v} A Γ} (e : X ≃ₗ[A] Y)
    (he : ∀ (g : Γ) (x : X), e (g • x) = g • e x) : (isoMk e he).hom.hom = e.toLinearMap :=
  (rfl)

@[simp]
theorem isoMk_inv_hom {X Y : EquivariantModuleCat.{v} A Γ} (e : X ≃ₗ[A] Y)
    (he : ∀ (g : Γ) (x : X), e (g • x) = g • e x) : (isoMk e he).inv.hom = e.symm.toLinearMap :=
  (rfl)

/-! ### Equivariant modules as modules over the skew monoid algebra -/

/-- An equivariant module is a left module over the skew monoid algebra $`A \rtimes \Gamma`, with
$`\operatorname{single}(g, a) \cdot x = a \cdot g \cdot x`
({forward}`TauCeti.EquivariantModuleCat.single_smul`). -/
instance (X : EquivariantModuleCat.{v} A Γ) : Module (SkewMonoidAlgebra A Γ) X :=
  Module.compHom X (SkewMonoidAlgebra.toAddMonoidEnd X)

theorem smul_def (X : EquivariantModuleCat.{v} A Γ) (f : SkewMonoidAlgebra A Γ) (x : X) :
    f • x = SkewMonoidAlgebra.toAddMonoidEnd X f x :=
  (rfl)

/-- The action of $`\operatorname{single}(g, a)` on an equivariant module is
$`x \mapsto a \cdot g \cdot x`. -/
@[simp]
theorem single_smul (X : EquivariantModuleCat.{v} A Γ) (g : Γ) (a : A) (x : X) :
    SkewMonoidAlgebra.single g a • x = a • g • x := by
  rw [smul_def, SkewMonoidAlgebra.toAddMonoidEnd_single]

/-- The action of {lean}`A` on an equivariant module factors through $`A \rtimes \Gamma`. -/
instance (X : EquivariantModuleCat.{v} A Γ) : IsScalarTower A (SkewMonoidAlgebra A Γ) X where
  smul_assoc a f x := by
    induction f using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | single g b => simp [SkewMonoidAlgebra.smul_single, mul_smul]
    | add f₁ f₂ h₁ h₂ => simp [smul_add, add_smul, h₁, h₂]

/-- A morphism of equivariant modules is linear over the skew monoid algebra. -/
@[simp]
theorem hom_smul {X Y : EquivariantModuleCat.{v} A Γ} (f : X ⟶ Y) (s : SkewMonoidAlgebra A Γ)
    (x : X) : f.hom (s • x) = s • f.hom x := by
  induction s using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g a => simp
  | add s₁ s₂ h₁ h₂ => simp [add_smul, h₁, h₂]

variable (A Γ) in
-- Exposed so that the module over `A ⋊ Γ` has the equivariant module as its underlying type.
/-- The functor from equivariant {lean}`A`-modules to left modules over the skew monoid algebra
$`A \rtimes \Gamma`, on which $`\operatorname{single}(g, a)` acts by $`x \mapsto a \cdot g \cdot x`.
-/
@[expose]
def toModuleSkewMonoidAlgebra :
    EquivariantModuleCat.{v} A Γ ⥤ ModuleCat.{v} (SkewMonoidAlgebra A Γ) where
  obj X := ModuleCat.of _ X
  map f := ModuleCat.ofHom
    { toFun := f.hom
      map_add' := f.hom.map_add
      map_smul' := hom_smul f }

@[simp]
theorem toModuleSkewMonoidAlgebra_obj (X : EquivariantModuleCat.{v} A Γ) :
    (toModuleSkewMonoidAlgebra A Γ).obj X = ModuleCat.of (SkewMonoidAlgebra A Γ) X :=
  (rfl)

@[simp]
theorem toModuleSkewMonoidAlgebra_map_hom_apply {X Y : EquivariantModuleCat.{v} A Γ}
    (f : X ⟶ Y) (x : X) : ((toModuleSkewMonoidAlgebra A Γ).map f).hom x = f.hom x :=
  (rfl)

/-! ### Modules over the skew monoid algebra as equivariant modules -/

variable (A Γ) in
/-- A left module over the skew monoid algebra $`A \rtimes \Gamma` as an equivariant
{lean}`A`-module: $`a : A` acts by $`\operatorname{single}(1, a)` and $`g : \Gamma` by
$`\operatorname{single}(g, 1)`. -/
def ofModule (M : Type v) [AddCommGroup M] [Module (SkewMonoidAlgebra A Γ) M] :
    EquivariantModuleCat.{v} A Γ :=
  letI : Module A M := Module.compHom M (SkewMonoidAlgebra.singleOneRingHom (G := Γ))
  letI : DistribMulAction Γ M := DistribMulAction.compHom M (SkewMonoidAlgebra.of A Γ)
  haveI : SMulDistribClass Γ A M := ⟨fun g a m ↦ by
    -- By definition `g` acts by `single g 1` and `a` by `single 1 a`.
    change (SkewMonoidAlgebra.single g 1 : SkewMonoidAlgebra A Γ) •
        (SkewMonoidAlgebra.single 1 a : SkewMonoidAlgebra A Γ) • m =
      (SkewMonoidAlgebra.single 1 (g • a) : SkewMonoidAlgebra A Γ) •
        (SkewMonoidAlgebra.single g 1 : SkewMonoidAlgebra A Γ) • m
    simp [← mul_smul]⟩
  of A Γ M

section ofModule

variable {M : Type v} [AddCommGroup M] [Module (SkewMonoidAlgebra A Γ) M]

/-- The identity map from the equivariant module {lean}`TauCeti.EquivariantModuleCat.ofModule A Γ M`
to the module {lean}`M` over $`A \rtimes \Gamma`, as an additive equivalence. -/
def ofModuleAddEquiv : ofModule A Γ M ≃+ M :=
  AddEquiv.refl M

/-- On a module over $`A \rtimes \Gamma`, viewed as an equivariant module, $`a : A` acts by
$`\operatorname{single}(1, a)`. -/
@[simp]
theorem ofModuleAddEquiv_smul_eq_single_one_smul (a : A) (m : ofModule A Γ M) :
    ofModuleAddEquiv (a • m) =
      (SkewMonoidAlgebra.single 1 a : SkewMonoidAlgebra A Γ) • ofModuleAddEquiv m :=
  (rfl)

/-- On a module over $`A \rtimes \Gamma`, viewed as an equivariant module, $`g : \Gamma` acts by
{lean}`SkewMonoidAlgebra.of A Γ g = SkewMonoidAlgebra.single g 1`. -/
@[simp]
theorem ofModuleAddEquiv_smul_eq_of_smul (g : Γ) (m : ofModule A Γ M) :
    ofModuleAddEquiv (g • m) = SkewMonoidAlgebra.of A Γ g • ofModuleAddEquiv m :=
  (rfl)

/-- Pulled back to the equivariant module {lean}`TauCeti.EquivariantModuleCat.ofModule A Γ M`, the
action of $`\operatorname{single}(g, a)` on a module {lean}`M` over $`A \rtimes \Gamma` is
$`m \mapsto a \cdot g \cdot m`. -/
@[simp]
theorem ofModuleAddEquiv_symm_single_smul (g : Γ) (a : A) (m : M) :
    (ofModuleAddEquiv (A := A) (Γ := Γ)).symm (SkewMonoidAlgebra.single g a • m) =
      a • g • ofModuleAddEquiv.symm m :=
  ofModuleAddEquiv.injective <| by simp [← mul_smul]

end ofModule

variable (A Γ) in
/-- The functor from left modules over the skew monoid algebra $`A \rtimes \Gamma` to equivariant
{lean}`A`-modules, sending a module to {name}`TauCeti.EquivariantModuleCat.ofModule`. -/
@[expose]
def ofModuleSkewMonoidAlgebra :
    ModuleCat.{v} (SkewMonoidAlgebra A Γ) ⥤ EquivariantModuleCat.{v} A Γ where
  obj M := ofModule A Γ M
  map f :=
    homMk
      { toFun m := ofModuleAddEquiv.symm (f.hom (ofModuleAddEquiv m))
        map_add' _ _ := by simp
        map_smul' _ _ := ofModuleAddEquiv.injective (by simp) }
      fun _ _ ↦ ofModuleAddEquiv.injective (by simp)

@[simp]
theorem ofModuleSkewMonoidAlgebra_obj (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    (ofModuleSkewMonoidAlgebra A Γ).obj M = ofModule A Γ M :=
  (rfl)

@[simp]
theorem ofModuleSkewMonoidAlgebra_map_hom_apply {M N : ModuleCat.{v} (SkewMonoidAlgebra A Γ)}
    (f : M ⟶ N) (m : ofModule A Γ M) :
    ofModuleAddEquiv (((ofModuleSkewMonoidAlgebra A Γ).map f).hom m) =
      f.hom (ofModuleAddEquiv m) :=
  (rfl)

/-! ### The equivalence -/

/-- The unit of {forward}`TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`: an
equivariant module is isomorphic, by the identity map, to the equivariant module obtained from its
module structure over $`A \rtimes \Gamma`. -/
def unitIso (X : EquivariantModuleCat.{v} A Γ) : X ≅ ofModule A Γ X :=
  isoMk
    ((ofModuleAddEquiv (A := A) (Γ := Γ) (M := X)).symm.toLinearEquiv fun a x ↦
      ofModuleAddEquiv.injective (by simp))
    fun g x ↦ ofModuleAddEquiv.injective (by simp)

@[simp]
theorem unitIso_hom_hom_apply (X : EquivariantModuleCat.{v} A Γ) (x : X) :
    ofModuleAddEquiv ((unitIso X).hom.hom x) = x :=
  (rfl)

@[simp]
theorem unitIso_inv_hom_apply (X : EquivariantModuleCat.{v} A Γ) (m : ofModule A Γ X) :
    (unitIso X).inv.hom m = ofModuleAddEquiv m :=
  (rfl)

/-- The counit of {forward}`TauCeti.EquivariantModuleCat.equivalenceModuleSkewMonoidAlgebra`: a
module over $`A \rtimes \Gamma` is isomorphic, by the identity map, to the module over
$`A \rtimes \Gamma` obtained from its equivariant module structure. -/
def counitIso (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    ModuleCat.of (SkewMonoidAlgebra A Γ) (ofModule A Γ M) ≅ M :=
  LinearEquiv.toModuleIso <| ofModuleAddEquiv.toLinearEquiv fun f m ↦ by
    induction f using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | single g a => simp [← mul_smul]
    | add f₁ f₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]

@[simp]
theorem counitIso_hom_hom_apply (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ))
    (m : ofModule A Γ M) : (counitIso M).hom.hom m = ofModuleAddEquiv m :=
  (rfl)

@[simp]
theorem counitIso_inv_hom_apply (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) (m : M) :
    ofModuleAddEquiv ((counitIso M).inv.hom m) = m :=
  (rfl)

variable (A Γ) in
/-- *Equivariant modules are modules over the skew monoid algebra.* The category of
{lean}`Γ`-equivariant {lean}`A`-modules is equivalent to the category of left modules over
$`A \rtimes \Gamma`: an equivariant module becomes an $`A \rtimes \Gamma`-module by
$`\operatorname{single}(g, a) \cdot x = a \cdot g \cdot x`, and an $`A \rtimes \Gamma`-module
becomes equivariant through $`a \mapsto \operatorname{single}(1, a)` and
$`g \mapsto \operatorname{single}(g, 1)`. -/
def equivalenceModuleSkewMonoidAlgebra :
    EquivariantModuleCat.{v} A Γ ≌ ModuleCat.{v} (SkewMonoidAlgebra A Γ) where
  functor := toModuleSkewMonoidAlgebra A Γ
  inverse := ofModuleSkewMonoidAlgebra A Γ
  unitIso := NatIso.ofComponents unitIso fun _ ↦ rfl
  counitIso := NatIso.ofComponents counitIso fun _ ↦ rfl
  functor_unitIso_comp _ := rfl

@[simp]
theorem equivalenceModuleSkewMonoidAlgebra_functor :
    (equivalenceModuleSkewMonoidAlgebra.{v} A Γ).functor = toModuleSkewMonoidAlgebra A Γ :=
  (rfl)

@[simp]
theorem equivalenceModuleSkewMonoidAlgebra_inverse :
    (equivalenceModuleSkewMonoidAlgebra.{v} A Γ).inverse = ofModuleSkewMonoidAlgebra A Γ :=
  (rfl)

variable (A Γ) in
/-- The skew monoid algebra comparison as an adjunction between the named functors. -/
def adjunctionModuleSkewMonoidAlgebra :
    toModuleSkewMonoidAlgebra.{v} A Γ ⊣ ofModuleSkewMonoidAlgebra.{v} A Γ :=
  (equivalenceModuleSkewMonoidAlgebra A Γ).toAdjunction

/-- The adjunction unit at an equivariant module is the canonical round-trip comparison. -/
@[simp] theorem adjunctionModuleSkewMonoidAlgebra_unit_app
    (X : EquivariantModuleCat.{v} A Γ) :
    (adjunctionModuleSkewMonoidAlgebra A Γ).unit.app X = (unitIso X).hom :=
  (rfl)

/-- The adjunction counit at a skew monoid algebra module is the canonical round-trip comparison. -/
@[simp] theorem adjunctionModuleSkewMonoidAlgebra_counit_app
    (M : ModuleCat.{v} (SkewMonoidAlgebra A Γ)) :
    (adjunctionModuleSkewMonoidAlgebra A Γ).counit.app M = (counitIso M).hom :=
  (rfl)

instance : (toModuleSkewMonoidAlgebra.{v} A Γ).IsEquivalence :=
  (equivalenceModuleSkewMonoidAlgebra A Γ).isEquivalence_functor

instance : (ofModuleSkewMonoidAlgebra.{v} A Γ).IsEquivalence :=
  (equivalenceModuleSkewMonoidAlgebra A Γ).isEquivalence_inverse

end EquivariantModuleCat

end TauCeti
