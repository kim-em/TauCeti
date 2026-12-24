/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative half-braidings along a functor from a rigid category are automatically invertible

Let $`F \colon C \to D` be a strong monoidal functor. A half-braiding relative to $`F` on $`X : D`
is a family of _isomorphisms_ $`X \otimes F(U) \cong F(U) \otimes X`, natural in $`U` and compatible
with the tensorator and the unit of $`F`. As for ordinary half-braidings
({name (scope := "TauCeti.CategoryTheory.Monoidal.Center.OfHom")}`CategoryTheory.HalfBraiding.ofHom`),
invertibility is automatic when $`C` is left rigid: a family of morphisms
$`\gamma(U) \colon X \otimes F(U) \to F(U) \otimes X` satisfying the three compatibilities of
{name}`CategoryTheory.Functor.RelativeHalfBraiding` has inverses built from its own components. For
an exact pairing of $`Y` and $`U` in $`C`, whose image
{name}`CategoryTheory.Functor.mapExactPairing` of $`F`, $`Y` and $`U` is an exact pairing of $`F(Y)`
and $`F(U)`, the inverse of $`\gamma U` is

$`F U \otimes X \longrightarrow F U \otimes X \otimes F Y \otimes F U \longrightarrow F U \otimes F Y \otimes X \otimes F U \longrightarrow X \otimes F U`,

which inserts the coevaluation of the image pairing, moves $`X` past $`F(Y)` with $`\gamma Y`, and
evaluates. The compatibility of $`\gamma` with the tensorator, the unit and the images of the
evaluation and coevaluation of $`(Y, U)` shows that $`\gamma` commutes with the image pairing, and
the two composites then reduce to its zigzag identities.

This lets a half-braiding relative to $`F` be specified by its forward components alone, which is
how half-braidings given by explicit formulas, such as sums over bases of morphism spaces, are
constructed.

Mirror-symmetrically, when $`C` is right rigid a family
$`\gamma(U) \colon F(U) \otimes X \to X \otimes F(U)` satisfying the laws of the inverses of a
half-braiding relative to $`F` is invertible, with inverse

$`X \otimes F U \longrightarrow F U \otimes F Y \otimes X \otimes F U \longrightarrow F U \otimes X \otimes F Y \otimes F U \longrightarrow F U \otimes X`

for an exact pairing of $`U` and $`Y`, and its inverses form a half-braiding relative to $`F`. This
is how half-braidings whose natural formula runs from $`F(U) \otimes X` to $`X \otimes F(U)`, such
as that of the coinduced objects of $`F`, are constructed.

## Main declarations

* {forward}`CategoryTheory.Functor.RelativeHalfBraiding.invOfHom`: the candidate inverse of
  $`\gamma U`, with respect to an exact pairing of $`Y` and $`U`;
* {forward}`CategoryTheory.Functor.RelativeHalfBraiding.hom_comp_invOfHom` and
  {forward}`CategoryTheory.Functor.RelativeHalfBraiding.invOfHom_comp_hom`: it is a two-sided
  inverse;
* {forward}`CategoryTheory.Functor.RelativeHalfBraiding.ofHom`: the half-braiding relative to $`F`
  with forward components $`\gamma`, for $`C` left rigid;
* {forward}`CategoryTheory.Functor.RelativeHalfBraiding.invOfInv`,
  {forward}`CategoryTheory.Functor.RelativeHalfBraiding.hom_comp_invOfInv` and
  {forward}`CategoryTheory.Functor.RelativeHalfBraiding.invOfInv_comp_hom`: the inverse of a family
  given in the inverse direction;
* {forward}`CategoryTheory.Functor.RelativeHalfBraiding.ofInv`: the half-braiding relative to $`F`
  with inverse components $`\gamma`, for $`C` right rigid.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §7.13
* The argument follows
  {name (scope := "TauCeti.CategoryTheory.Monoidal.Center.OfHom")}`CategoryTheory.HalfBraiding.ofHom`,
  the case of the identity functor.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeHalfBraiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]

section Hom

variable {X : D} (γ : ∀ U : C, X ⊗ F.obj U ⟶ F.obj U ⊗ X)

/-- The candidate inverse of {lean}`γ U : X ⊗ F.obj U ⟶ F.obj U ⊗ X`, with respect to an exact
pairing of {lean}`Y` and {lean}`U`: insert the coevaluation of the image pairing
{lean}`F.mapExactPairing Y U`, move {lean}`X` past {lean}`F.obj Y` with {lean}`γ Y`, and evaluate.
-/
noncomputable def invOfHom (Y U : C) [ExactPairing Y U] : F.obj U ⊗ X ⟶ X ⊗ F.obj U :=
  letI := F.mapExactPairing Y U
  𝟙 _ ⊗≫ F.obj U ◁ X ◁ η_ (F.obj Y) (F.obj U) ⊗≫ F.obj U ◁ γ Y ▷ F.obj U ⊗≫
    ε_ (F.obj Y) (F.obj U) ▷ X ▷ F.obj U ⊗≫ 𝟙 _

variable {γ} (unit : X ◁ ε F ≫ γ (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv ≫ ε F ▷ X)
  (monoidal : ∀ U U' : C, X ◁ μ F U U' ≫ γ (U ⊗ U') =
    (α_ _ _ _).inv ≫ γ U ▷ F.obj U' ≫ (α_ _ _ _).hom ≫ F.obj U ◁ γ U' ≫ (α_ _ _ _).inv ≫
      μ F U U' ▷ X)
  (naturality : ∀ {U U' : C} (f : U ⟶ U'), X ◁ F.map f ≫ γ U' = γ U ≫ F.map f ▷ X)
include unit monoidal naturality

omit monoidal naturality in
/-- At the unit object, {lean}`γ` is the composite of the unitors conjugated by the unit of
{lean}`F`. -/
private theorem γ_tensorUnit :
    γ (𝟙_ C) = X ◁ η F ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ ε F ▷ X := by
  rw [← unit, whiskerLeft_η_ε_assoc]

/-- {lean}`γ` commutes with the image of an evaluation: moving {lean}`X` past {lean}`F.obj U` and
then past {lean}`F.obj Y` and evaluating the image pairing is evaluating first. -/
private theorem γ_comp_evaluation (Y U : C) [ExactPairing Y U] :
    letI := F.mapExactPairing Y U
    (α_ _ _ _).inv ≫ γ U ▷ F.obj Y ≫ (α_ _ _ _).hom ≫ F.obj U ◁ γ Y ≫ (α_ _ _ _).inv ≫
      ε_ (F.obj Y) (F.obj U) ▷ X = X ◁ ε_ (F.obj Y) (F.obj U) ≫ (ρ_ X).hom ≫ (λ_ X).inv := by
  simp only [mapExactPairing_evaluation, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← reassoc_of% (monoidal U Y), ← reassoc_of% (naturality (ε_ Y U)),
    γ_tensorUnit unit]
  simp

/-- {lean}`γ` commutes with the image of a coevaluation. -/
private theorem coevaluation_comp_γ (Y U : C) [ExactPairing Y U] :
    letI := F.mapExactPairing Y U
    X ◁ η_ (F.obj Y) (F.obj U) ≫ (α_ _ _ _).inv ≫ γ Y ▷ F.obj U ≫ (α_ _ _ _).hom ≫
      F.obj Y ◁ γ U ≫ (α_ _ _ _).inv = (ρ_ X).hom ≫ (λ_ X).inv ≫ η_ (F.obj Y) (F.obj U) ▷ X := by
  have h : (α_ _ _ _).inv ≫ γ Y ▷ F.obj U ≫ (α_ _ _ _).hom ≫ F.obj Y ◁ γ U ≫ (α_ _ _ _).inv =
      X ◁ μ F Y U ≫ γ (Y ⊗ U) ≫ δ F Y U ▷ X := by
    rw [reassoc_of% (monoidal Y U)]
    simp
  simp only [mapExactPairing_coevaluation, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [h, whiskerLeft_δ_μ_assoc, reassoc_of% (naturality (η_ Y U)), reassoc_of% unit]

/-- {lean}`invOfHom γ Y U` is a left inverse of {lean}`γ U`. -/
@[reassoc (attr := simp)]
theorem hom_comp_invOfHom (Y U : C) [ExactPairing Y U] :
    γ U ≫ invOfHom γ Y U = 𝟙 (X ⊗ F.obj U) := by
  let := F.mapExactPairing Y U
  have h := γ_comp_evaluation unit monoidal naturality Y U
  calc
    _ = 𝟙 _ ⊗≫ (γ U ▷ 𝟙_ D ≫ (F.obj U ⊗ X) ◁ η_ (F.obj Y) (F.obj U)) ⊗≫
          F.obj U ◁ γ Y ▷ F.obj U ⊗≫ ε_ (F.obj Y) (F.obj U) ▷ X ▷ F.obj U ⊗≫ 𝟙 _ := by
      rw [invOfHom]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ F.obj U ◁ η_ (F.obj Y) (F.obj U) ⊗≫
          ((α_ _ _ _).inv ≫ γ U ▷ F.obj Y ≫ (α_ _ _ _).hom ≫ F.obj U ◁ γ Y ≫ (α_ _ _ _).inv ≫
            ε_ (F.obj Y) (F.obj U) ▷ X) ▷ F.obj U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (F.obj U ◁ η_ (F.obj Y) (F.obj U) ⊗≫ ε_ (F.obj Y) (F.obj U) ▷ F.obj U) ⊗≫
          𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- {lean}`invOfHom γ Y U` is a right inverse of {lean}`γ U`. -/
@[reassoc (attr := simp)]
theorem invOfHom_comp_hom (Y U : C) [ExactPairing Y U] :
    invOfHom γ Y U ≫ γ U = 𝟙 (F.obj U ⊗ X) := by
  let := F.mapExactPairing Y U
  have h := coevaluation_comp_γ unit monoidal naturality Y U
  calc
    _ = 𝟙 _ ⊗≫ F.obj U ◁ X ◁ η_ (F.obj Y) (F.obj U) ⊗≫ F.obj U ◁ γ Y ▷ F.obj U ⊗≫
          (ε_ (F.obj Y) (F.obj U) ▷ (X ⊗ F.obj U) ≫ 𝟙_ D ◁ γ U) ⊗≫ 𝟙 _ := by
      rw [invOfHom]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj U ◁ (X ◁ η_ (F.obj Y) (F.obj U) ≫ (α_ _ _ _).inv ≫ γ Y ▷ F.obj U ≫
          (α_ _ _ _).hom ≫ F.obj Y ◁ γ U ≫ (α_ _ _ _).inv) ⊗≫
            ε_ (F.obj Y) (F.obj U) ▷ F.obj U ▷ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (F.obj U ◁ η_ (F.obj Y) (F.obj U) ⊗≫ ε_ (F.obj Y) (F.obj U) ▷ F.obj U) ▷ X ⊗≫
          𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The half-braiding relative to {lean}`F` on {lean}`X` whose components are a family
$`\gamma(U) \colon X \otimes F(U) \to F(U) \otimes X` that is natural in $`U` and compatible with
the tensorator and the unit of {lean}`F`. When {lean}`C` is left rigid such a family is
automatically invertible, with inverse $`\operatorname{invOfHom}(\gamma, {}^{\vee}U, U)`. -/
noncomputable def ofHom [LeftRigidCategory C] : F.RelativeHalfBraiding X where
  β U :=
    { hom := γ U
      inv := invOfHom γ (ᘁU) U
      hom_inv_id := hom_comp_invOfHom unit monoidal naturality (ᘁU) U
      inv_hom_id := invOfHom_comp_hom unit monoidal naturality (ᘁU) U }
  monoidal := monoidal
  unit := unit
  naturality := naturality

/-- The components of {name}`RelativeHalfBraiding.ofHom` are the given family. -/
@[simp]
theorem ofHom_β_hom [LeftRigidCategory C] (U : C) :
    ((ofHom unit monoidal naturality).β U).hom = γ U :=
  (rfl)

/-- The inverse components of {name}`RelativeHalfBraiding.ofHom` are computed from the family at
left duals. -/
theorem ofHom_β_inv [LeftRigidCategory C] (U : C) :
    ((ofHom unit monoidal naturality).β U).inv = invOfHom γ (ᘁU) U :=
  (rfl)

end Hom

section Inv

/-!
### Half-braidings given by their inverse components

The mirror image of {forward}`RelativeHalfBraiding.ofHom`: a family
$`\gamma(U) \colon F(U) \otimes X \to X \otimes F(U)`, natural in $`U` and satisfying the laws of
the inverses of a half-braiding relative to $`F`, is automatically invertible when $`C` is right
rigid, and its inverses form a half-braiding relative to $`F`. This is how half-braidings whose
natural formula runs from $`F(U) \otimes X` to $`X \otimes F(U)`, such as that of the coinduced
objects, are constructed.
-/

variable {X : D} (γ : ∀ U : C, F.obj U ⊗ X ⟶ X ⊗ F.obj U)

/-- The candidate inverse of {lean}`γ U : F.obj U ⊗ X ⟶ X ⊗ F.obj U`, with respect to an exact
pairing of {lean}`U` and {lean}`Y`: insert the coevaluation of the image pairing
{lean}`F.mapExactPairing U Y`, move {lean}`X` past {lean}`F.obj Y` with {lean}`γ Y`, and evaluate.
-/
noncomputable def invOfInv (U Y : C) [ExactPairing U Y] : X ⊗ F.obj U ⟶ F.obj U ⊗ X :=
  letI := F.mapExactPairing U Y
  𝟙 _ ⊗≫ η_ (F.obj U) (F.obj Y) ▷ X ▷ F.obj U ⊗≫ F.obj U ◁ γ Y ▷ F.obj U ⊗≫
    F.obj U ◁ X ◁ ε_ (F.obj U) (F.obj Y) ⊗≫ 𝟙 _

variable {γ} (unit : ε F ▷ X ≫ γ (𝟙_ C) = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ ε F)
  (monoidal : ∀ U U' : C, μ F U U' ▷ X ≫ γ (U ⊗ U') =
    (α_ _ _ _).hom ≫ F.obj U ◁ γ U' ≫ (α_ _ _ _).inv ≫ γ U ▷ F.obj U' ≫ (α_ _ _ _).hom ≫
      X ◁ μ F U U')
  (naturality : ∀ {U U' : C} (f : U ⟶ U'), F.map f ▷ X ≫ γ U' = γ U ≫ X ◁ F.map f)
include unit monoidal naturality

omit monoidal naturality in
/-- At the unit object, {lean}`γ` is the composite of the unitors conjugated by the unit of
{lean}`F`. -/
private theorem γ_tensorUnit_of_inv :
    γ (𝟙_ C) = η F ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ ε F := by
  rw [← unit, whiskerRight_η_ε_assoc]

/-- {lean}`γ` commutes with the image of an evaluation: moving {lean}`F.obj U` and then
{lean}`F.obj Y` past {lean}`X` and evaluating the image pairing is evaluating first. -/
private theorem γ_comp_evaluation_of_inv (U Y : C) [ExactPairing U Y] :
    letI := F.mapExactPairing U Y
    (α_ _ _ _).hom ≫ F.obj Y ◁ γ U ≫ (α_ _ _ _).inv ≫ γ Y ▷ F.obj U ≫ (α_ _ _ _).hom ≫
      X ◁ ε_ (F.obj U) (F.obj Y) = ε_ (F.obj U) (F.obj Y) ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  simp only [mapExactPairing_evaluation, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← reassoc_of% (monoidal Y U), ← reassoc_of% (naturality (ε_ U Y)),
    γ_tensorUnit_of_inv unit]
  simp

/-- {lean}`γ` commutes with the image of a coevaluation. -/
private theorem coevaluation_comp_γ_of_inv (U Y : C) [ExactPairing U Y] :
    letI := F.mapExactPairing U Y
    η_ (F.obj U) (F.obj Y) ▷ X ≫ (α_ _ _ _).hom ≫ F.obj U ◁ γ Y ≫ (α_ _ _ _).inv ≫
      γ U ▷ F.obj Y ≫ (α_ _ _ _).hom = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ η_ (F.obj U) (F.obj Y) := by
  have h : (α_ _ _ _).hom ≫ F.obj U ◁ γ Y ≫ (α_ _ _ _).inv ≫ γ U ▷ F.obj Y ≫ (α_ _ _ _).hom =
      μ F U Y ▷ X ≫ γ (U ⊗ Y) ≫ X ◁ δ F U Y := by
    rw [reassoc_of% (monoidal U Y)]
    simp
  simp only [mapExactPairing_coevaluation, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [h, whiskerRight_δ_μ_assoc, reassoc_of% (naturality (η_ U Y)), reassoc_of% unit]

/-- {lean}`invOfInv γ U Y` is a left inverse of {lean}`γ U`. -/
@[reassoc (attr := simp)]
theorem hom_comp_invOfInv (U Y : C) [ExactPairing U Y] :
    γ U ≫ invOfInv γ U Y = 𝟙 (F.obj U ⊗ X) := by
  let := F.mapExactPairing U Y
  have h := γ_comp_evaluation_of_inv unit monoidal naturality U Y
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ D ◁ γ U ≫ η_ (F.obj U) (F.obj Y) ▷ (X ⊗ F.obj U)) ⊗≫
          F.obj U ◁ γ Y ▷ F.obj U ⊗≫ F.obj U ◁ X ◁ ε_ (F.obj U) (F.obj Y) ⊗≫ 𝟙 _ := by
      rw [invOfInv]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (F.obj U) (F.obj Y) ▷ F.obj U ▷ X ⊗≫
          F.obj U ◁ ((α_ _ _ _).hom ≫ F.obj Y ◁ γ U ≫ (α_ _ _ _).inv ≫ γ Y ▷ F.obj U ≫
            (α_ _ _ _).hom ≫ X ◁ ε_ (F.obj U) (F.obj Y)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (F.obj U) (F.obj Y) ▷ F.obj U ⊗≫ F.obj U ◁ ε_ (F.obj U) (F.obj Y)) ▷ X ⊗≫
          𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- {lean}`invOfInv γ U Y` is a right inverse of {lean}`γ U`. -/
@[reassoc (attr := simp)]
theorem invOfInv_comp_hom (U Y : C) [ExactPairing U Y] :
    invOfInv γ U Y ≫ γ U = 𝟙 (X ⊗ F.obj U) := by
  let := F.mapExactPairing U Y
  have h := coevaluation_comp_γ_of_inv unit monoidal naturality U Y
  calc
    _ = 𝟙 _ ⊗≫ η_ (F.obj U) (F.obj Y) ▷ X ▷ F.obj U ⊗≫ F.obj U ◁ γ Y ▷ F.obj U ⊗≫
          ((F.obj U ⊗ X) ◁ ε_ (F.obj U) (F.obj Y) ≫ γ U ▷ 𝟙_ D) ⊗≫ 𝟙 _ := by
      rw [invOfInv]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (F.obj U) (F.obj Y) ▷ X ≫ (α_ _ _ _).hom ≫ F.obj U ◁ γ Y ≫ (α_ _ _ _).inv ≫
          γ U ▷ F.obj Y ≫ (α_ _ _ _).hom) ▷ F.obj U ⊗≫
            X ◁ F.obj U ◁ ε_ (F.obj U) (F.obj Y) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (F.obj U) (F.obj Y) ▷ F.obj U ⊗≫ F.obj U ◁ ε_ (F.obj U) (F.obj Y)) ⊗≫
          𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The isomorphism {lean}`X ⊗ F.obj U ≅ F.obj U ⊗ X` with inverse {lean}`γ U`. -/
private noncomputable def isoOfInv [RightRigidCategory C] (U : C) : X ⊗ F.obj U ≅ F.obj U ⊗ X where
  hom := invOfInv γ U Uᘁ
  inv := γ U
  hom_inv_id := invOfInv_comp_hom unit monoidal naturality U Uᘁ
  inv_hom_id := hom_comp_invOfInv unit monoidal naturality U Uᘁ

/-- The half-braiding relative to {lean}`F` on {lean}`X` whose inverse components are a family
$`\gamma(U) \colon F(U) \otimes X \to X \otimes F(U)` that is natural in $`U` and satisfies the laws
of the inverses of a half-braiding relative to {lean}`F`. When {lean}`C` is right rigid such a
family is automatically invertible, with inverse $`\operatorname{invOfInv}(\gamma, U, U^{\vee})`. -/
noncomputable def ofInv [RightRigidCategory C] : F.RelativeHalfBraiding X where
  β := isoOfInv unit monoidal naturality
  monoidal U U' := by
    have hγ (U : C) : γ U = (isoOfInv unit monoidal naturality U).inv := rfl
    rw [← cancel_mono (isoOfInv unit monoidal naturality (U ⊗ U')).inv, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← hγ]
    simp only [Category.assoc]
    rw [monoidal]
    simp [hγ]
  unit := by
    have hγ : γ (𝟙_ C) = (isoOfInv unit monoidal naturality (𝟙_ C)).inv := rfl
    rw [← cancel_mono (isoOfInv unit monoidal naturality (𝟙_ C)).inv, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← hγ]
    simp [unit]
  naturality f := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    exact (naturality f).symm

/-- The inverse components of {name}`RelativeHalfBraiding.ofInv` are the given family. -/
@[simp]
theorem ofInv_β_inv [RightRigidCategory C] (U : C) :
    ((ofInv unit monoidal naturality).β U).inv = γ U :=
  (rfl)

/-- The components of {name}`RelativeHalfBraiding.ofInv` are computed from the family at right
duals. -/
theorem ofInv_β_hom [RightRigidCategory C] (U : C) :
    ((ofInv unit monoidal naturality).β U).hom = invOfInv γ U Uᘁ :=
  (rfl)

end Inv

end CategoryTheory.Functor.RelativeHalfBraiding
