/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
public import TauCeti.CategoryTheory.Monoidal.Skeleton
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertible objects of a monoidal category

An object $`X` of a monoidal category $`C` is _invertible_
({forward}`CategoryTheory.MonoidalCategory.IsInvertible`) when tensoring on the left with $`X` is an
equivalence of categories. Invertible objects are the objects of $`C` that have a tensor inverse, an
object $`Y` with $`X \otimes Y \cong 𝟙_C` and $`Y \otimes X \cong 𝟙_C`, and their isomorphism
classes are the units of the monoid structure of Mathlib's {name}`CategoryTheory.Skeleton` of $`C`,
through whose group of units Mathlib defines the Picard group
{name (scope := "Mathlib.RingTheory.PicardGroup")}`CommRing.Pic` of a commutative ring. Examples are
line bundles among quasicoherent sheaves, and the shifts $`𝟙[n]` of the unit in a derived category
with its derived tensor product.

## Tensoring with an object with a tensor inverse

Let $`e_1 : L \otimes M \cong 𝟙_C` and $`e_2 : M \otimes L \cong 𝟙_C`. Tensoring on the right with
$`L` is then inverse to tensoring on the right with $`M`, up to the natural isomorphisms
$`X \cong X \otimes 𝟙_C \cong X \otimes (L \otimes M) \cong (X \otimes L) \otimes M` and
$`(X \otimes M) \otimes L \cong X \otimes (M \otimes L) \cong X \otimes 𝟙_C \cong X`, so it is an
autoequivalence of $`C`; on the left this is Tau Ceti's
{name}`CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionLeftEquivOfIso` for the action of
$`C` on itself. In particular $`L` can be moved across a morphism:
$`(X \longrightarrow Y \otimes M) \simeq (X \otimes L \longrightarrow Y)`, and this bijection is
$`R`-linear when $`C` is a monoidal $`R`-linear category.

The typical example is a pair of one-dimensional representations whose characters multiply to the
trivial character, such as the sign representation of a symmetric group paired with itself:
twisting by the sign moves between the two sides of a space of intertwiners.

No compatibility between $`e_1`, $`e_2` and the associator is needed:
{name}`CategoryTheory.Equivalence.mk` corrects the unit so that the triangle identities hold. This
is what distinguishes the bijection from Mathlib's {name}`CategoryTheory.tensorRightHomEquiv`, which
needs an exact pairing of $`L` with $`M`, that is, evaluation and coevaluation satisfying the zigzag
identities. For the same reason only the counit has a closed form; the unit is Mathlib's
{name}`CategoryTheory.Equivalence.adjointifyη` of $`e_1`, and the inverse bijection is read through
it ({forward}`CategoryTheory.MonoidalCategory.tensorRightHomEquivOfIso_symm_apply`).

## Invertible objects

Invertibility is equivalently the existence of a tensor inverse
({forward}`CategoryTheory.MonoidalCategory.isInvertible_iff_exists_tensorIso`), and equivalently
says that tensoring on the right with $`X` is an equivalence
({forward}`CategoryTheory.MonoidalCategory.isInvertible_iff_isEquivalence_tensorRight`). The unit is
invertible, invertible objects are closed under tensor products and isomorphisms, and strong
monoidal functors preserve them.

A tensor inverse is a dual: from $`e_1 : X \otimes Y \cong 𝟙_C` and $`e_2 : Y \otimes X \cong 𝟙_C`
the adjoint equivalences of Mathlib's bicategories, applied to the one-object bicategory of $`C`,
correct $`e_2` into the evaluation of an exact pairing of $`X` with $`Y` whose coevaluation is
$`e_1^{-1}` ({forward}`CategoryTheory.exactPairingOfIso`). In particular, in a closed monoidal
category, Tau Ceti's {name}`TauCeti.ihomUnitIso` applied to the pairing
$`\operatorname{exactPairingOfIso}(e_2, e_1)` identifies the internal hom
$`(X \longrightarrow[C] 𝟙_C)` with the inverse $`Y` ({forward}`CategoryTheory.ihomUnitIsoOfIso`).

In a braided monoidal category, the endomorphisms of $`X \otimes X` of an invertible object $`X` are
the scalars $`𝟙_C \longrightarrow 𝟙_C` acting on it, so the self-braiding $`\beta_X X` is the action
of a unique scalar ({forward}`CategoryTheory.MonoidalCategory.selfBraidingScalar`). In a symmetric
monoidal category this scalar squares to the identity. In a derived category of modules with the
Koszul sign rule it is $`-1` on the shift $`𝟙[1]` of the unit; that computation is not part of this
file.

## Main definitions

* {forward}`CategoryTheory.MonoidalCategory.tensorRightEquivalenceOfIso`: the autoequivalence
  $`- \otimes L`, with inverse $`- \otimes M`.
* {forward}`CategoryTheory.MonoidalCategory.tensorRightHomEquivOfIso`: the bijection
  $`(X \longrightarrow Y \otimes M) \simeq (X \otimes L \longrightarrow Y)`.
* {forward}`CategoryTheory.MonoidalCategory.tensorRightHomLinearEquivOfIso`: the same bijection, as
  an $`R`-linear equivalence.
* {forward}`CategoryTheory.MonoidalCategory.IsInvertible`: invertible objects.
* {forward}`CategoryTheory.exactPairingOfIso`: the exact pairing of an object with its tensor
  inverse.
* {forward}`CategoryTheory.ihomUnitIsoOfIso`: in a closed monoidal category,
  $`(X \longrightarrow[C] 𝟙_C) \cong Y` for a tensor inverse $`Y` of $`X`.
* {forward}`CategoryTheory.MonoidalCategory.selfBraidingScalar`: the scalar by which the
  self-braiding of an invertible object acts.

## Main results

* {forward}`CategoryTheory.MonoidalCategory.isInvertible_iff_exists_tensorIso`: invertible objects
  are the objects with a tensor inverse;
* {forward}`CategoryTheory.MonoidalCategory.isInvertible_iff_isUnit_toSkeleton`: invertible objects
  are the objects whose isomorphism class is a unit of the monoid {name}`CategoryTheory.Skeleton` of
  $`C`;
* {forward}`CategoryTheory.MonoidalCategory.eq_selfBraidingScalar_iff`: uniqueness of the scalar
  acting as the self-braiding, and
  {forward}`CategoryTheory.MonoidalCategory.selfBraidingScalar_comp_self`: it squares to the
  identity in a symmetric monoidal category.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §2.11.
-/

public section

namespace CategoryTheory

namespace MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {L M : C}

/-- *Tensoring on the right with an object {lean}`L` with inverse {lean}`M` is an autoequivalence of
{lean}`C`, with inverse $`- \otimes M`.* The counit is
$`(X \otimes M) \otimes L \cong X \otimes (M \otimes L) \cong X \otimes 𝟙_C \cong X`, and the unit
is the adjointification of
$`X \cong X \otimes 𝟙_C \cong X \otimes (L \otimes M) \cong (X \otimes L) \otimes M`.

The body is exposed so that {name}`CategoryTheory.Equivalence.functor` and
{name}`CategoryTheory.Equivalence.inverse` reduce to {lean}`tensorRight L` and {lean}`tensorRight M`
outside this file: the unit and counit lemmas below only typecheck after that reduction. -/
@[expose]
noncomputable def tensorRightEquivalenceOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) : C ≌ C :=
  Equivalence.mk (tensorRight L) (tensorRight M)
    ((tensorRightTensor L M).symm ≪≫ (tensoringRight C).mapIso e₁ ≪≫ rightUnitorNatIso C).symm
    ((tensorRightTensor M L).symm ≪≫ (tensoringRight C).mapIso e₂ ≪≫ rightUnitorNatIso C)

@[simp]
theorem tensorRightEquivalenceOfIso_functor (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) :
    (tensorRightEquivalenceOfIso e₁ e₂).functor = tensorRight L :=
  (rfl)

@[simp]
theorem tensorRightEquivalenceOfIso_inverse (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) :
    (tensorRightEquivalenceOfIso e₁ e₂).inverse = tensorRight M :=
  (rfl)

/-- The counit of {name}`tensorRightEquivalenceOfIso` is
$`(X \otimes M) \otimes L \cong X \otimes (M \otimes L) \cong X \otimes 𝟙_C \cong X`. -/
@[simp]
theorem tensorRightEquivalenceOfIso_counitIso_hom_app (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X : C) :
    (tensorRightEquivalenceOfIso e₁ e₂).counitIso.hom.app X =
      (α_ X M L).hom ≫ X ◁ e₂.hom ≫ (ρ_ X).hom := by
  simp [tensorRightEquivalenceOfIso, Equivalence.mk]

/-- The inverse counit of {name}`tensorRightEquivalenceOfIso` is
$`X \cong X \otimes 𝟙_C \cong X \otimes (M \otimes L) \cong (X \otimes M) \otimes L`. -/
@[simp]
theorem tensorRightEquivalenceOfIso_counitIso_inv_app (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X : C) :
    (tensorRightEquivalenceOfIso e₁ e₂).counitIso.inv.app X =
      (ρ_ X).inv ≫ X ◁ e₂.inv ≫ (α_ X M L).inv := by
  simp [tensorRightEquivalenceOfIso, Equivalence.mk]

/-- *An invertible object {lean}`L` with inverse {lean}`M` moves across a morphism*:
$`f : X \longrightarrow Y \otimes M` corresponds to $`f \triangleright L` followed by
$`(Y \otimes M) \otimes L \cong Y`. -/
noncomputable def tensorRightHomEquivOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) (X Y : C) :
    (X ⟶ Y ⊗ M) ≃ (X ⊗ L ⟶ Y) :=
  ((tensorRightEquivalenceOfIso e₁ e₂).fullyFaithfulFunctor.homEquiv).trans
    (((tensorRightEquivalenceOfIso e₁ e₂).counitIso.app Y).homToEquiv)

theorem tensorRightHomEquivOfIso_apply (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) {X Y : C}
    (f : X ⟶ Y ⊗ M) :
    tensorRightHomEquivOfIso e₁ e₂ X Y f = f ▷ L ≫ (α_ Y M L).hom ≫ Y ◁ e₂.hom ≫ (ρ_ Y).hom := by
  simp [tensorRightHomEquivOfIso, Iso.homToEquiv, tensorRightEquivalenceOfIso,
    Functor.FullyFaithful.homEquiv, Equivalence.mk]

/-- The inverse of {name}`tensorRightHomEquivOfIso` sends $`g : X \otimes L \longrightarrow Y` to
the preimage under $`- \otimes L` of {lean}`g` followed by the inverse counit
$`Y \cong (Y \otimes M) \otimes L`, read through the unit of {name}`tensorRightEquivalenceOfIso`. -/
theorem tensorRightHomEquivOfIso_symm_apply (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) {X Y : C}
    (g : X ⊗ L ⟶ Y) :
    (tensorRightHomEquivOfIso e₁ e₂ X Y).symm g =
      (tensorRightEquivalenceOfIso e₁ e₂).unitIso.hom.app X ≫
        (g ≫ (ρ_ Y).inv ≫ Y ◁ e₂.inv ≫ (α_ Y M L).inv) ▷ M ≫
          (tensorRightEquivalenceOfIso e₁ e₂).unitIso.inv.app (Y ⊗ M) := by
  simp [tensorRightHomEquivOfIso, Iso.homToEquiv, tensorRightEquivalenceOfIso,
    Functor.FullyFaithful.homEquiv, Equivalence.mk, Equivalence.fullyFaithfulFunctor]

section Linear

variable (R : Type*) [Semiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C]

/-- *The bijection $`(X \longrightarrow Y \otimes M) \simeq (X \otimes L \longrightarrow Y)` of
{name}`tensorRightHomEquivOfIso` is {lean}`R`-linear* in a monoidal {lean}`R`-linear category. -/
noncomputable def tensorRightHomLinearEquivOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X Y : C) : (X ⟶ Y ⊗ M) ≃ₗ[R] (X ⊗ L ⟶ Y) where
  __ := tensorRightHomEquivOfIso e₁ e₂ X Y
  map_add' f g := by simp [tensorRightHomEquivOfIso_apply]
  map_smul' r f := by simp [tensorRightHomEquivOfIso_apply]

@[simp]
theorem coe_tensorRightHomLinearEquivOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) (X Y : C) :
    ⇑(tensorRightHomLinearEquivOfIso R e₁ e₂ X Y) = tensorRightHomEquivOfIso e₁ e₂ X Y :=
  (rfl)

@[simp]
theorem coe_tensorRightHomLinearEquivOfIso_symm (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X Y : C) :
    ⇑(tensorRightHomLinearEquivOfIso R e₁ e₂ X Y).symm =
      (tensorRightHomEquivOfIso e₁ e₂ X Y).symm :=
  (rfl)

@[simp]
theorem toEquiv_tensorRightHomLinearEquivOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X Y : C) :
    (tensorRightHomLinearEquivOfIso R e₁ e₂ X Y).toEquiv = tensorRightHomEquivOfIso e₁ e₂ X Y :=
  (rfl)

theorem tensorRightHomLinearEquivOfIso_apply (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) {X Y : C}
    (f : X ⟶ Y ⊗ M) :
    tensorRightHomLinearEquivOfIso R e₁ e₂ X Y f =
      f ▷ L ≫ (α_ Y M L).hom ≫ Y ◁ e₂.hom ≫ (ρ_ Y).hom :=
  tensorRightHomEquivOfIso_apply e₁ e₂ f

theorem tensorRightHomLinearEquivOfIso_symm_apply (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    {X Y : C} (g : X ⊗ L ⟶ Y) :
    (tensorRightHomLinearEquivOfIso R e₁ e₂ X Y).symm g =
      (tensorRightEquivalenceOfIso e₁ e₂).unitIso.hom.app X ≫
        (g ≫ (ρ_ Y).inv ≫ Y ◁ e₂.inv ≫ (α_ Y M L).inv) ▷ M ≫
          (tensorRightEquivalenceOfIso e₁ e₂).unitIso.inv.app (Y ⊗ M) :=
  tensorRightHomEquivOfIso_symm_apply e₁ e₂ g

end Linear

/-! ### Invertible objects -/

/-- An object {lean}`X` of a monoidal category is _invertible_ if tensoring on the left with
{lean}`X` is an equivalence of categories. Equivalently {lean}`X` has a tensor inverse
({forward}`CategoryTheory.MonoidalCategory.isInvertible_iff_exists_tensorIso`), and equivalently
tensoring on the right with {lean}`X` is an equivalence
({forward}`CategoryTheory.MonoidalCategory.isInvertible_iff_isEquivalence_tensorRight`). -/
class IsInvertible (X : C) : Prop where
  /-- Tensoring on the left with an invertible object is an equivalence. -/
  isEquivalence_tensorLeft : (tensorLeft X).IsEquivalence

attribute [instance] IsInvertible.isEquivalence_tensorLeft

variable {X Y : C}

/-- An object with a tensor inverse on both sides is invertible. -/
theorem IsInvertible.of_tensorIso (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) : IsInvertible X where
  isEquivalence_tensorLeft := by
    -- `X ⊗ -` is the action functor of `X` in the action of `C` on itself
    have := (MonoidalLeftAction.actionLeftEquivOfIso C e₂ e₁).isEquivalence_functor
    rwa [MonoidalLeftAction.actionLeftEquivOfIso_functor] at this

/-- An invertible object has a tensor inverse on both sides. -/
theorem IsInvertible.exists_tensorIso (X : C) [IsInvertible X] :
    ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := by
  -- take for `Y` a preimage of the unit under `X ⊗ -`; then `Y ⊗ X ≅ 𝟙_ C` because both sides
  -- become isomorphic to `X` after tensoring with `X` on the left, which is fully faithful
  let e₁ := (tensorLeft X).objObjPreimageIso (𝟙_ C)
  refine ⟨_, ⟨e₁⟩, ⟨(tensorLeft X).preimageIso ?_⟩⟩
  exact (α_ _ _ _).symm ≪≫ whiskerRightIso e₁ X ≪≫ λ_ X ≪≫ (ρ_ X).symm

/-- An object is invertible exactly when it has a tensor inverse on both sides. -/
theorem isInvertible_iff_exists_tensorIso :
    IsInvertible X ↔ ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  ⟨fun _ ↦ IsInvertible.exists_tensorIso X, fun ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩ ↦ .of_tensorIso e₁ e₂⟩

/-- Tensoring on the right with an invertible object is an equivalence. -/
instance IsInvertible.isEquivalence_tensorRight [IsInvertible X] :
    (tensorRight X).IsEquivalence := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
  exact (tensorRightEquivalenceOfIso e₁ e₂).isEquivalence_functor

/-- An object is invertible exactly when tensoring on the right with it is an equivalence. -/
theorem isInvertible_iff_isEquivalence_tensorRight :
    IsInvertible X ↔ (tensorRight X).IsEquivalence := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  -- take a preimage of the unit under `- ⊗ X`, and argue as in `IsInvertible.exists_tensorIso`
  let e₂ := (tensorRight X).objObjPreimageIso (𝟙_ C)
  refine .of_tensorIso ((tensorRight X).preimageIso ?_) e₂
  exact α_ _ _ _ ≪≫ whiskerLeftIso X e₂ ≪≫ ρ_ X ≪≫ (λ_ X).symm

/-- The unit is invertible. -/
instance IsInvertible.tensorUnit : IsInvertible (𝟙_ C) where
  isEquivalence_tensorLeft := Functor.isEquivalence_of_iso (leftUnitorNatIso C).symm

/-- A tensor product of invertible objects is invertible. -/
instance IsInvertible.tensorObj [IsInvertible X] [IsInvertible Y] : IsInvertible (X ⊗ Y) where
  isEquivalence_tensorLeft := Functor.isEquivalence_of_iso (tensorLeftTensor X Y).symm

/-- An object isomorphic to an invertible object is invertible. -/
theorem IsInvertible.of_iso (e : X ≅ Y) [IsInvertible X] : IsInvertible Y where
  isEquivalence_tensorLeft := Functor.isEquivalence_of_iso ((tensoringLeft C).mapIso e)

/-- Invertibility is invariant under isomorphism. -/
theorem isInvertible_iff_of_iso (e : X ≅ Y) : IsInvertible X ↔ IsInvertible Y :=
  ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

/-- *Invertible objects are the units of the skeleton.* An object is invertible exactly when its
isomorphism class is a unit of the monoid {lean}`Skeleton C`, whose multiplication is the tensor
product. -/
theorem isInvertible_iff_isUnit_toSkeleton (X : C) :
    IsInvertible X ↔ IsUnit (toSkeleton X) := by
  rw [isInvertible_iff_exists_tensorIso, isUnit_iff_exists]
  constructor
  · rintro ⟨Y, h₁, h₂⟩
    refine ⟨toSkeleton Y, ?_, ?_⟩ <;>
      rwa [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq, toSkeleton_eq_toSkeleton_iff]
  · rintro ⟨y, h₁, h₂⟩
    rw [← toSkeleton_fromSkeleton_obj y, ← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq,
      toSkeleton_eq_toSkeleton_iff] at h₁ h₂
    exact ⟨_, h₁, h₂⟩

/-- A strong monoidal functor sends invertible objects to invertible objects. -/
instance isInvertible_obj {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (X : C) [IsInvertible X] : IsInvertible (F.obj X) := by
  rw [isInvertible_iff_isUnit_toSkeleton, ← Skeleton.monoidHom_toSkeleton]
  exact ((isInvertible_iff_isUnit_toSkeleton X).mp ‹_›).map _

/-! ### The self-braiding of an invertible object -/

section Braided

variable [BraidedCategory C] (X : C) [IsInvertible X]

/-- The scalar by which the self-braiding {lean}`β_ X X` of an invertible object acts: the unique
$`\varepsilon : 𝟙_C \longrightarrow 𝟙_C` with
{lean}`fun ε : 𝟙_ C ⟶ 𝟙_ C => (β_ X X).hom = (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ ε ≫ (ρ_ (X ⊗ X)).hom`
({forward}`CategoryTheory.MonoidalCategory.eq_selfBraidingScalar_iff`). It exists and is unique
because tensoring with the invertible object $`X \otimes X` is fully faithful. -/
noncomputable def selfBraidingScalar : 𝟙_ C ⟶ 𝟙_ C :=
  (tensorLeft (X ⊗ X)).preimage ((ρ_ (X ⊗ X)).hom ≫ (β_ X X).hom ≫ (ρ_ (X ⊗ X)).inv)

/-- The defining property of {name}`selfBraidingScalar`, read through the right unitor. -/
theorem whiskerLeft_selfBraidingScalar :
    (X ⊗ X) ◁ selfBraidingScalar X = (ρ_ (X ⊗ X)).hom ≫ (β_ X X).hom ≫ (ρ_ (X ⊗ X)).inv :=
  (tensorLeft (X ⊗ X)).map_preimage _

/-- The self-braiding of an invertible object is the action of {name}`selfBraidingScalar`. -/
theorem braiding_eq_selfBraidingScalar :
    (β_ X X).hom = (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ selfBraidingScalar X ≫ (ρ_ (X ⊗ X)).hom := by
  rw [whiskerLeft_selfBraidingScalar]
  simp

/-- {lean}`selfBraidingScalar X` is the only scalar acting on $`X \otimes X` as the self-braiding.
-/
theorem eq_selfBraidingScalar_iff (ε : 𝟙_ C ⟶ 𝟙_ C) :
    ε = selfBraidingScalar X ↔
      (β_ X X).hom = (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ ε ≫ (ρ_ (X ⊗ X)).hom := by
  refine ⟨fun h ↦ h ▸ braiding_eq_selfBraidingScalar X, fun h ↦ ?_⟩
  apply (tensorLeft (X ⊗ X)).map_injective
  dsimp
  rw [whiskerLeft_selfBraidingScalar, h]
  simp

/-- The self-braiding of the unit is the identity, so its scalar is the identity. -/
@[simp]
theorem selfBraidingScalar_tensorUnit : selfBraidingScalar (𝟙_ C) = 𝟙 _ := by
  rw [eq_comm, eq_selfBraidingScalar_iff]
  simp [unitors_inv_equal]

end Braided

/-- In a symmetric monoidal category the self-braiding of an invertible object squares to the
identity, hence so does its scalar. -/
@[simp]
theorem selfBraidingScalar_comp_self {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) [IsInvertible X] :
    selfBraidingScalar X ≫ selfBraidingScalar X = 𝟙 _ := by
  apply (tensorLeft (X ⊗ X)).map_injective
  dsimp
  rw [whiskerLeft_comp, whiskerLeft_selfBraidingScalar]
  simp

end MonoidalCategory

/-! ### Tensor inverses are duals -/

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- *An object with a tensor inverse is dualizable.* Isomorphisms $`e_1 : X \otimes Y \cong 𝟙_C` and
$`e_2 : Y \otimes X \cong 𝟙_C` give an exact pairing of {lean}`X` with {lean}`Y` whose coevaluation
is $`e_1^{-1}`. Its evaluation is {lean}`e₂` corrected by the zigzag of $`e_2^{-1}` and {lean}`e₁`
(the inverse of the zigzag of $`e_1^{-1}` and {lean}`e₂`), so that the zigzag identities hold; this
is Mathlib's {name}`CategoryTheory.Bicategory.adjointifyCounit` in the one-object bicategory of
{lean}`C`.

Not an instance: {lean}`Y` and both isomorphisms are choices. -/
@[instance_reducible]
noncomputable def exactPairingOfIso (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) :
    ExactPairing X Y where
  coevaluation' := e₁.inv
  evaluation' :=
    Y ◁ ((ρ_ X).inv ≫ X ◁ e₂.inv ≫ (α_ X Y X).inv ≫ e₁.hom ▷ X ≫ (λ_ X).hom) ≫ e₂.hom
  coevaluation_evaluation' := by
    have h := (Bicategory.Equivalence.mkOfAdjointifyCounit (a := MonoidalSingleObj.star C)
      (b := MonoidalSingleObj.star C) (f := X) (g := Y) e₁.symm e₂).right_triangle_hom
    dsimp only [Bicategory.Equivalence.mkOfAdjointifyCounit] at h
    rw [Bicategory.rightZigzag_eq, Bicategory.adjointifyCounit_hom] at h
    -- `h` is the claim in the one-object bicategory of `C`, whose whiskerings, associator and
    -- unitors are by definition those of `C`
    exact h
  evaluation_coevaluation' := by
    have h := (Bicategory.Equivalence.mkOfAdjointifyCounit (a := MonoidalSingleObj.star C)
      (b := MonoidalSingleObj.star C) (f := X) (g := Y) e₁.symm e₂).left_triangle_hom
    dsimp only [Bicategory.Equivalence.mkOfAdjointifyCounit] at h
    rw [Bicategory.leftZigzag_eq, Bicategory.adjointifyCounit_hom] at h
    -- `h` is the claim in the one-object bicategory of `C`, whose whiskerings, associator and
    -- unitors are by definition those of `C`
    exact h

/-- The coevaluation of the exact pairing of an object with its tensor inverse is $`e_1^{-1}`. -/
@[simp]
theorem exactPairingOfIso_coevaluation (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) :
    @ExactPairing.coevaluation C _ _ X Y (exactPairingOfIso e₁ e₂) = e₁.inv :=
  (rfl)

/-- The evaluation of the exact pairing of an object with its tensor inverse is {lean}`e₂`,
corrected by the zigzag of $`e_2^{-1}` and {lean}`e₁` (the inverse of the zigzag of $`e_1^{-1}` and
{lean}`e₂`). -/
@[simp]
theorem exactPairingOfIso_evaluation (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) :
    @ExactPairing.evaluation C _ _ X Y (exactPairingOfIso e₁ e₂) =
      Y ◁ ((ρ_ X).inv ≫ X ◁ e₂.inv ≫ (α_ X Y X).inv ≫ e₁.hom ▷ X ≫ (λ_ X).hom) ≫ e₂.hom :=
  (rfl)

/-- In a closed monoidal category, the internal hom from an object with a tensor inverse into the
unit is the inverse: Tau Ceti's {name}`TauCeti.ihomUnitIso` for the exact pairing
{lean}`exactPairingOfIso e₂ e₁` of {lean}`Y` with {lean}`X`. -/
noncomputable def ihomUnitIsoOfIso (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) [Closed X] :
    (X ⟶[C] 𝟙_ C) ≅ Y :=
  letI := exactPairingOfIso e₂ e₁
  TauCeti.ihomUnitIso Y X

/-- The comparison $`Y \longrightarrow (X \longrightarrow[C] 𝟙_C)` is the transpose of the
evaluation of the exact pairing {lean}`exactPairingOfIso e₂ e₁`. -/
theorem ihomUnitIsoOfIso_inv (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) [Closed X] :
    (ihomUnitIsoOfIso e₁ e₂).inv =
      MonoidalClosed.curry
        (X ◁ ((ρ_ Y).inv ≫ Y ◁ e₁.inv ≫ (α_ Y X Y).inv ≫ e₂.hom ▷ Y ≫ (λ_ Y).hom) ≫ e₁.hom) :=
  letI := exactPairingOfIso e₂ e₁
  TauCeti.ihomUnitIso_inv Y X

/-- An invertible object has a right dual: an exact pairing with some object. -/
theorem MonoidalCategory.IsInvertible.nonempty_hasRightDual (X : C) [IsInvertible X] :
    Nonempty (HasRightDual X) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
  exact ⟨@HasRightDual.mk _ _ _ X Y (exactPairingOfIso e₁ e₂)⟩

/-- An invertible object has a left dual: an exact pairing with some object. -/
theorem MonoidalCategory.IsInvertible.nonempty_hasLeftDual (X : C) [IsInvertible X] :
    Nonempty (HasLeftDual X) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
  exact ⟨@HasLeftDual.mk _ _ _ X Y (exactPairingOfIso e₂ e₁)⟩

end CategoryTheory
