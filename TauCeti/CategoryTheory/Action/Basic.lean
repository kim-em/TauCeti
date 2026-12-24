/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Concrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit maps of $`G`-sets

For a monoid $`G`, a point $`x` of a $`G`-set $`A` has an orbit map $`a \mapsto a \cdot x`, which is
a map of $`G`-sets out of the left regular $`G`-set {name}`Action.leftRegular` of $`G`. Evaluation
at $`1` inverts this construction, so the left regular $`G`-set corepresents the forgetful functor
to types. These maps are the basic tool for testing statements about $`G`-sets on points.

## Main declarations

* {forward}`Action.instMulActionV`: $`G` acts on the underlying set of a $`G`-set.
* {forward}`Action.hom_comm_apply`: a map of $`G`-sets commutes with the actions on underlying
  elements.
* {forward}`Action.Hom.toMulActionHom`: a map of $`G`-sets as a $`G`-map of underlying sets.
* {forward}`Action.homEquivMulActionHom`: maps of $`G`-sets are the $`G`-maps of underlying sets,
  with inverse {forward}`Action.Hom.ofMulActionHom`.
* {forward}`Action.resHomEquiv`: maps into a restricted $`G`-set are the equivariant maps along the
  restriction.
* {forward}`CategoryTheory.Action.leftRegularHom`: the orbit map of a point of a $`G`-set, as a map
  of $`G`-sets out of the left regular $`G`-set.
* {forward}`CategoryTheory.Action.leftRegularHom_injective`: the orbit map is injective in the
  point.
* {forward}`CategoryTheory.Action.leftRegularHom_comp`: the orbit map is natural in the $`G`-set.
* {forward}`CategoryTheory.Action.leftRegularHom_hom_one`: every map out of the left regular
  $`G`-set is the orbit map of the image of $`1`.
-/

public section

open CategoryTheory

universe u

section General

/-! The general statements below allow the monoid in any universe; only the left regular $`G`-set
afterwards needs $`G` in the universe of the points. -/

variable {G : Type*} [Monoid G]

/-- A map of {lean}`G`-sets commutes with the actions on underlying elements. -/
theorem Action.hom_comm_apply {A B : Action (Type u) G} (f : A ⟶ B) (g : G) (x : A.V) :
    f.hom (A.ρ g x) = B.ρ g (f.hom x) :=
  ConcreteCategory.congr_hom (f.comm g) x

/-- {lean}`G` acts on the underlying set of a {lean}`G`-set. This specializes
{name}`Action.instMulAction` to assist typeclass inference, as Mathlib does for
{lean}`Action FintypeCat G`. -/
instance Action.instMulActionV (X : Action (Type u) G) : MulAction G X.V :=
  Action.instMulAction X

/-- A map of {lean}`G`-sets as a {lean}`G`-map of underlying sets. -/
@[expose]
def Action.Hom.toMulActionHom {X Y : Action (Type u) G} (f : X ⟶ Y) : X.V →[G] Y.V where
  toFun := f.hom
  map_smul' g x := Action.hom_comm_apply f g x

/-- {lean}`f.toMulActionHom` applies {lean}`f` to underlying points. -/
@[simp]
theorem Action.Hom.toMulActionHom_apply {X Y : Action (Type u) G} (f : X ⟶ Y) (x : X.V) :
    f.toMulActionHom x = f.hom x :=
  (rfl)

/-- A {lean}`G`-map of underlying sets as a map of {lean}`G`-sets. -/
def Action.Hom.ofMulActionHom {X Y : Action (Type u) G} (φ : X.V →[G] Y.V) : X ⟶ Y where
  hom := TypeCat.ofHom fun x ↦ φ x
  comm g := ConcreteCategory.hom_ext _ _ fun x ↦ φ.map_smul' g x

/-- {lean}`Action.Hom.ofMulActionHom φ` applies {lean}`φ` to underlying points. -/
@[simp]
theorem Action.Hom.ofMulActionHom_hom_apply {X Y : Action (Type u) G} (φ : X.V →[G] Y.V)
    (x : X.V) : (Action.Hom.ofMulActionHom φ).hom x = φ x :=
  (rfl)

/-- *Maps of {lean}`G`-sets are the {lean}`G`-maps of underlying sets.* -/
def Action.homEquivMulActionHom {X Y : Action (Type u) G} : (X ⟶ Y) ≃ (X.V →[G] Y.V) where
  toFun := Action.Hom.toMulActionHom
  invFun := Action.Hom.ofMulActionHom
  left_inv _ := Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  right_inv _ := MulActionHom.ext fun _ ↦ rfl

@[simp]
theorem Action.homEquivMulActionHom_apply {X Y : Action (Type u) G} (f : X ⟶ Y) :
    Action.homEquivMulActionHom f = f.toMulActionHom :=
  (rfl)

@[simp]
theorem Action.homEquivMulActionHom_symm_apply {X Y : Action (Type u) G} (φ : X.V →[G] Y.V) :
    Action.homEquivMulActionHom.symm φ = Action.Hom.ofMulActionHom φ :=
  (rfl)

/-- *Maps into a restricted {lean}`G`-set are the equivariant maps along the restriction*: for a
monoid homomorphism {lean}`ψ : K →* G`, maps of {lean}`K`-sets from {lean}`Z` to the restriction of
a {lean}`G`-set {lean}`Y` are the maps of underlying sets with $`f (k \cdot z) = \psi k \cdot f z`.
-/
def Action.resHomEquiv {K : Type*} [Monoid K] {ψ : K →* G} {Z : Action (Type u) K}
    {Y : Action (Type u) G} : (Z ⟶ (Action.res (Type u) ψ).obj Y) ≃ (Z.V →ₑ[ψ] Y.V) where
  toFun f :=
    { toFun x := f.hom x
      map_smul' k x := Action.hom_comm_apply f k x }
  invFun φ :=
    { hom := TypeCat.ofHom fun x ↦ φ x
      comm k := ConcreteCategory.hom_ext _ _ fun x ↦ φ.map_smul' k x }
  left_inv _ := Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  right_inv _ := MulActionHom.ext fun _ ↦ rfl

@[simp]
theorem Action.resHomEquiv_apply {K : Type*} [Monoid K] {ψ : K →* G} {Z : Action (Type u) K}
    {Y : Action (Type u) G} (f : Z ⟶ (Action.res (Type u) ψ).obj Y) (x : Z.V) :
    Action.resHomEquiv f x = f.hom x :=
  (rfl)

@[simp]
theorem Action.resHomEquiv_symm_apply_hom {K : Type*} [Monoid K] {ψ : K →* G}
    {Z : Action (Type u) K} {Y : Action (Type u) G} (φ : Z.V →ₑ[ψ] Y.V) (x : Z.V) :
    (Action.resHomEquiv.symm φ).hom x = φ x :=
  (rfl)

end General

variable {G : Type u} [Monoid G]

/-- The orbit map $`a \mapsto a \cdot x` of a point {lean}`x` of a {lean}`G`-set {lean}`A`, as a map
of {lean}`G`-sets from the left regular {lean}`G`-set to {lean}`A`. -/
def CategoryTheory.Action.leftRegularHom {A : Action (Type u) G} (x : ToType A) :
    Action.leftRegular G ⟶ A where
  hom := ↾(fun a : G => a • x)
  comm g := by ext a; exact mul_smul g a x

@[simp]
theorem CategoryTheory.Action.leftRegularHom_hom_apply {A : Action (Type u) G}
    (x : ToType A) (a : G) :
    (Action.leftRegularHom x).hom a = a • x :=
  by
    -- Unfold the unexposed constructor once to establish its public computation rule.
    change a • x = a • x
    rfl

/-- Composing the orbit map of {lean}`x` with a map of {lean}`G`-sets {lean}`f` gives the orbit map
of {lean}`f x`. -/
@[simp]
theorem CategoryTheory.Action.leftRegularHom_comp {A B : Action (Type u) G}
    (x : ToType A) (f : A ⟶ B) :
    Action.leftRegularHom x ≫ f = Action.leftRegularHom (f.hom x) := by
  ext a
  exact (congrArg f.hom (Action.leftRegularHom_hom_apply x a)).trans
    ((Action.hom_comm_apply f a x).trans (Action.leftRegularHom_hom_apply (f.hom x) a).symm)

/-- Every map of {lean}`G`-sets out of the left regular {lean}`G`-set is the orbit map of the image
of $`1`. -/
@[simp]
theorem CategoryTheory.Action.leftRegularHom_hom_one {A : Action (Type u) G}
    (f : Action.leftRegular G ⟶ A) : Action.leftRegularHom (f.hom (1 : G)) = f := by
  ext a
  exact (Action.leftRegularHom_hom_apply (f.hom (1 : G)) a).trans
    ((Action.hom_comm_apply f a (1 : G)).symm.trans (congrArg f.hom (mul_one (M := G) a)))

/-- A point of a {lean}`G`-set is determined by its orbit map, as the value at $`1`. -/
theorem CategoryTheory.Action.leftRegularHom_injective {A : Action (Type u) G} :
    Function.Injective (Action.leftRegularHom : ToType A → (Action.leftRegular G ⟶ A)) :=
  fun x y h ↦ by
    simpa using ((Action.leftRegularHom_hom_apply x 1).symm.trans
      (congrArg (fun f ↦ f.hom (1 : G)) h)).trans (Action.leftRegularHom_hom_apply y 1)
