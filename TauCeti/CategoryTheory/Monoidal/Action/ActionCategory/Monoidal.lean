/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Prod
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric monoidal structure on Quillen's category $`S^{-1}S`

Let $`S` be a braided monoidal category. Quillen's category $`S^{-1}S`
({name}`TauCeti.MonoidalActionCategory.Loc` applied to $`S` and $`S`) has the pairs $`(a, b)` of
objects of $`S` as objects, and a morphism $`(a, b) \longrightarrow (a', b')` is represented by an
object $`t` of $`S` with morphisms $`t \otimes a \longrightarrow a'` and
$`t \otimes b \longrightarrow b'`, up to isomorphism of $`t`. This file makes $`S^{-1}S` a monoidal
category under the componentwise tensor product
$`(a, b) \otimes (a', b') = (a \otimes a', b \otimes b')`, and a symmetric monoidal category when
$`S` is symmetric. This tensor product is the one with respect to which Quillen's group completion
compares $`S` with $`S^{-1}S`.

* The tensor product of the morphisms represented by $`(t, \varphi)` and $`(t', \psi)` is
  represented by
  $`(t \otimes t', \operatorname{locTensor\mu}(t, t', x, y) \gg (\varphi \otimes \psi))`, where
  {forward (full := TauCeti.MonoidalActionCategory.locTensorμ)}`locTensorμ` moves $`t'` past the
  first component of $`x` and past the second component of $`x` by the braiding
  ({name}`CategoryTheory.MonoidalCategory.tensorμ` in each factor). The braiding makes this
  independent of the representatives and functorial; it is needed already to define the tensor
  product.
* The associator and unitors are the images of those of $`S \times S` under the inclusion
  $`S \times S \longrightarrow S^{-1}S`, which is therefore a strict monoidal functor.
* If $`S` is symmetric, so is $`S^{-1}S`, with the image of the componentwise symmetry of
  $`S \times S` ({name}`TauCeti.prodSymmetric`); the inclusion $`S \times S \longrightarrow S^{-1}S`
  is then a braided functor. Its naturality uses that
  {name}`CategoryTheory.MonoidalCategory.tensorμ` commutes with the braiding, which needs the
  symmetry ({name}`TauCeti.tensorμ_comp_braiding`).

## Main definitions

* {forward}`TauCeti.MonoidalActionCategory.locTensorμ`: the interchange
  $`(t \otimes t') \odot_l (x \otimes y) \longrightarrow (t \odot_l x) \otimes (t' \odot_l y)` in
  $`S \times S`.
* {forward}`TauCeti.MonoidalActionCategory.locTensorHom`: the tensor product of morphisms of
  $`S^{-1}S`, defined on representatives; it is the $`\otimes_m` of the monoidal structure.
* The instances {name}`CategoryTheory.MonoidalCategory` on
  {name}`TauCeti.MonoidalActionCategory.Loc` $`S` $`S` for braided $`S` and
  {name}`CategoryTheory.SymmetricCategory` on {name}`TauCeti.MonoidalActionCategory.Loc` $`S` $`S`
  for symmetric $`S`, and the instances making
  $`\operatorname{inclusion}(S, S \times S) : S \times S \longrightarrow S^{-1}S` monoidal, and
  braided for symmetric $`S`.

## Main results

* {forward}`TauCeti.MonoidalActionCategory.loc_homMk_tensorHom_homMk`: the tensor product of
  represented morphisms, and {forward}`TauCeti.MonoidalActionCategory.loc_whiskerLeft_homMk` and
  {forward}`TauCeti.MonoidalActionCategory.loc_homMk_whiskerRight` for whiskering them.
* {forward}`TauCeti.MonoidalActionCategory.inclusion_map_tensorHom_inclusion_map`: the inclusion
  $`S \times S \longrightarrow S^{-1}S` preserves the tensor product of morphisms.

## Implementation notes

The structure morphisms of $`S^{-1}S` are stated through the inclusion
$`S \times S \longrightarrow S^{-1}S`, whose object map is $`x \mapsto \langle x\rangle`, so that
the objects $`\langle \operatorname{of}(x) \rangle` and $`x` of $`S^{-1}S` agree by structure eta.
The coherence of the tensor product reduces in each factor to the identities of
{module}`TauCeti.CategoryTheory.Monoidal.Braided.TensorMu`.

## References

* D. Grayson, _Higher algebraic K-theory II (after Daniel Quillen)_, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.2, p. IV.37.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti.MonoidalActionCategory

variable {S : Type u} [Category.{v} S] [MonoidalCategory S]

/-- The interchange morphism {lean}`(t ⊗ t') ⊙ₗ (x ⊗ y) ⟶ (t ⊙ₗ x) ⊗ (t' ⊙ₗ y)` for the diagonal
action of {lean}`S` on $`S \times S`, given by {name}`tensorμ` in each factor. -/
def locTensorμ [BraidedCategory S] (t t' : S) (x y : S × S) :
    (t ⊗ t') ⊙ₗ (x ⊗ y) ⟶ (t ⊙ₗ x) ⊗ (t' ⊙ₗ y) :=
  Prod.mkHom (tensorμ t t' x.1 y.1) (tensorμ t t' x.2 y.2)

/-- The first factor of {lean}`locTensorμ t t' x y` is {lean}`tensorμ t t' x.1 y.1`. -/
@[simp]
lemma locTensorμ_fst [BraidedCategory S] (t t' : S) (x y : S × S) :
    (locTensorμ t t' x y).1 = tensorμ t t' x.1 y.1 :=
  (rfl)

/-- The second factor of {lean}`locTensorμ t t' x y` is {lean}`tensorμ t t' x.2 y.2`. -/
@[simp]
lemma locTensorμ_snd [BraidedCategory S] (t t' : S) (x y : S × S) :
    (locTensorμ t t' x y).2 = tensorμ t t' x.2 y.2 :=
  (rfl)

/-- Rewrites a factor of a composite in `S × S` built from the diagonal action of `S`, `⊗ₘ`, the
structure isomorphisms and `locTensorμ` into the corresponding composite in `S`, so that the
identities of `TauCeti.CategoryTheory.Monoidal.Braided.TensorMu` apply. The coherence proofs below
use it on both factors after `loc_homMk_eq_homMk_iff`. -/
local macro "simp_loc_factors" : tactic => `(tactic|
  simp only [Category.assoc, prod_comp, locTensorμ_fst, locTensorμ_snd, prodMonoidal_tensorHom,
    prodMonoidal_associator, Iso.prod_hom, prod_actionHomRight, selfLeftAction_actionHomRight,
    prod_actionUnitIso_hom, selfLeftAction_actionUnitIso, prod_actionAssocIso_hom,
    selfLeftAction_actionAssocIso, Functor.Monoidal.μIso_hom, tensor_μ])

section Braided

variable [BraidedCategory S]

/-- The tensor product of morphisms of $`S^{-1}S`: the morphisms represented by $`(t, \varphi)` and
$`(t', \psi)` give the morphism represented by
$`(t \otimes t', \operatorname{locTensor\mu} \gg (\varphi \otimes \psi))`. This is the tensor
product $`f \otimes_m g` of the monoidal structure on $`S^{-1}S`, through which it should be used
({forward}`TauCeti.MonoidalActionCategory.loc_homMk_tensorHom_homMk`). -/
def locTensorHom {x x' y y' : Loc S S} :
    (x ⟶ x') → (y ⟶ y') → ((⟨x.of ⊗ y.of⟩ : Loc S S) ⟶ ⟨x'.of ⊗ y'.of⟩) :=
  homLift (fun t φ ↦ homLift (fun t' ψ ↦ homMk (x := ⟨x.of ⊗ y.of⟩) (y := ⟨x'.of ⊗ y'.of⟩)
      (t ⊗ t') (locTensorμ t t' x.of y.of ≫ (φ ⊗ₘ ψ)))
    fun _ _ e _ ↦ (loc_homMk_eq_homMk_iff _ _).2 ⟨whiskerLeftIso t e,
      by simpa using whiskerRight_tensorμ_comp_tensorHom (𝟙 t) e.hom φ.1 _,
      by simpa using whiskerRight_tensorμ_comp_tensorHom (𝟙 t) e.hom φ.2 _⟩)
    fun _ _ e _ ↦ funext <| hom_induction fun t' ψ ↦ by
      simp only [homLift_homMk]
      exact (loc_homMk_eq_homMk_iff _ _).2 ⟨whiskerRightIso e t',
        by simpa using whiskerRight_tensorμ_comp_tensorHom e.hom (𝟙 t') _ ψ.1,
        by simpa using whiskerRight_tensorμ_comp_tensorHom e.hom (𝟙 t') _ ψ.2⟩

/-- The componentwise tensor product on $`S^{-1}S`:
$`(a, b) \otimes (a', b') = (a \otimes a', b \otimes b')`. The structure isomorphisms are the images
of those of $`S \times S`. -/
instance : MonoidalCategoryStruct (Loc S S) where
  tensorObj x y := ⟨x.of ⊗ y.of⟩
  tensorUnit := ⟨𝟙_ (S × S)⟩
  tensorHom := locTensorHom
  whiskerLeft x _ _ g := locTensorHom (𝟙 x) g
  whiskerRight f y := locTensorHom f (𝟙 y)
  associator x y z := (inclusion S (S × S)).mapIso (α_ x.of y.of z.of)
  leftUnitor x := (inclusion S (S × S)).mapIso (λ_ x.of)
  rightUnitor x := (inclusion S (S × S)).mapIso (ρ_ x.of)

/-- The tensor product of objects of $`S^{-1}S` is componentwise. -/
@[simp]
lemma loc_tensorObj_of (x y : Loc S S) : (x ⊗ y).of = x.of ⊗ y.of :=
  (rfl)

/-- The unit of $`S^{-1}S` is $`(𝟙_S, 𝟙_S)`. -/
@[simp]
lemma loc_tensorUnit_of : (𝟙_ (Loc S S)).of = 𝟙_ (S × S) :=
  (rfl)

/-- The tensor product of the morphisms of $`S^{-1}S` represented by $`(t, \varphi)` and
$`(t', \psi)` is represented by
$`(t \otimes t', \operatorname{locTensor\mu}(t, t', x, y) \gg (\varphi \otimes \psi))`. -/
@[simp]
lemma loc_homMk_tensorHom_homMk {x x' y y' : Loc S S} (t : S) (φ : t ⊙ₗ x.of ⟶ x'.of) (t' : S)
    (ψ : t' ⊙ₗ y.of ⟶ y'.of) :
    homMk t φ ⊗ₘ homMk t' ψ =
      homMk (x := x ⊗ y) (y := x' ⊗ y') (t ⊗ t') (locTensorμ t t' x.of y.of ≫ (φ ⊗ₘ ψ)) := by
  simp only [tensorHom, locTensorHom, homLift_homMk]

/-- Whiskering on the left in $`S^{-1}S` is the tensor product with an identity. -/
lemma loc_whiskerLeft_def (x : Loc S S) {y y' : Loc S S} (g : y ⟶ y') : x ◁ g = 𝟙 x ⊗ₘ g :=
  (rfl)

/-- Whiskering on the right in $`S^{-1}S` is the tensor product with an identity. -/
lemma loc_whiskerRight_def {x x' : Loc S S} (f : x ⟶ x') (y : Loc S S) : f ▷ y = f ⊗ₘ 𝟙 y :=
  (rfl)

/-- Whiskering on the left by {lean}`x` the morphism of $`S^{-1}S` represented by $`(t, \psi)` gives
the morphism represented by
$`(\mathbb{1}_S \otimes t, \operatorname{locTensor\mu}(\mathbb{1}_S, t, x, y) \gg (\lambda \otimes \psi))`.
-/
@[simp]
lemma loc_whiskerLeft_homMk (x : Loc S S) {y y' : Loc S S} (t : S) (ψ : t ⊙ₗ y.of ⟶ y'.of) :
    x ◁ homMk t ψ = homMk (x := x ⊗ y) (y := x ⊗ y') (𝟙_ S ⊗ t)
      (locTensorμ (𝟙_ S) t x.of y.of ≫ ((λₗ x.of).hom ⊗ₘ ψ)) := by
  rw [loc_whiskerLeft_def, id_eq_homMk, loc_homMk_tensorHom_homMk]

/-- Whiskering on the right by {lean}`y` the morphism of $`S^{-1}S` represented by $`(t, \varphi)`
gives the morphism represented by
$`(t \otimes \mathbb{1}_S, \operatorname{locTensor\mu}(t, \mathbb{1}_S, x, y) \gg (\varphi \otimes \lambda))`.
-/
@[simp]
lemma loc_homMk_whiskerRight {x x' : Loc S S} (t : S) (φ : t ⊙ₗ x.of ⟶ x'.of) (y : Loc S S) :
    homMk t φ ▷ y = homMk (x := x ⊗ y) (y := x' ⊗ y) (t ⊗ 𝟙_ S)
      (locTensorμ t (𝟙_ S) x.of y.of ≫ (φ ⊗ₘ (λₗ y.of).hom)) := by
  rw [loc_whiskerRight_def, id_eq_homMk, loc_homMk_tensorHom_homMk]

/-- The associator of $`S^{-1}S` is the image of the associator of $`S \times S`. -/
@[simp]
lemma loc_associator_hom (x y z : Loc S S) :
    (α_ x y z).hom = (inclusion S (S × S)).map (α_ x.of y.of z.of).hom :=
  (rfl)

/-- The inverse associator of $`S^{-1}S` is the image of the inverse associator of $`S \times S`. -/
@[simp]
lemma loc_associator_inv (x y z : Loc S S) :
    (α_ x y z).inv = (inclusion S (S × S)).map (α_ x.of y.of z.of).inv :=
  (rfl)

/-- The left unitor of $`S^{-1}S` is the image of the left unitor of $`S \times S`. -/
@[simp]
lemma loc_leftUnitor_hom (x : Loc S S) : (λ_ x).hom = (inclusion S (S × S)).map (λ_ x.of).hom :=
  (rfl)

/-- The inverse left unitor of $`S^{-1}S` is the image of the inverse left unitor of $`S \times S`.
-/
@[simp]
lemma loc_leftUnitor_inv (x : Loc S S) : (λ_ x).inv = (inclusion S (S × S)).map (λ_ x.of).inv :=
  (rfl)

/-- The right unitor of $`S^{-1}S` is the image of the right unitor of $`S \times S`. -/
@[simp]
lemma loc_rightUnitor_hom (x : Loc S S) : (ρ_ x).hom = (inclusion S (S × S)).map (ρ_ x.of).hom :=
  (rfl)

/-- The inverse right unitor of $`S^{-1}S` is the image of the inverse right unitor of
$`S \times S`. -/
@[simp]
lemma loc_rightUnitor_inv (x : Loc S S) : (ρ_ x).inv = (inclusion S (S × S)).map (ρ_ x.of).inv :=
  (rfl)

/-- The inclusion $`S \times S \longrightarrow S^{-1}S` is compatible with the tensor product of
morphisms. -/
@[simp]
lemma inclusion_map_tensorHom_inclusion_map {x x' y y' : S × S} (f : x ⟶ x') (g : y ⟶ y') :
    (inclusion S (S × S)).map f ⊗ₘ (inclusion S (S × S)).map g =
      (inclusion S (S × S)).map (f ⊗ₘ g) := by
  rw [inclusion_map, inclusion_map, inclusion_map, loc_homMk_tensorHom_homMk]
  refine (loc_homMk_eq_homMk_iff _ _).2 ⟨λ_ (𝟙_ S), ?_, ?_⟩ <;> simp_loc_factors <;>
  exact leftUnitor_whiskerRight_comp_leftUnitor_comp_tensorHom _ _

/-- The componentwise tensor product makes $`S^{-1}S` a monoidal category. -/
instance : MonoidalCategory (Loc S S) := .ofTensorHom
  (id_tensorHom_id := fun x y ↦ by
    rw [id_eq_inclusion_map x, id_eq_inclusion_map y, inclusion_map_tensorHom_inclusion_map,
      id_tensorHom_id, Functor.map_id]
    -- `(inclusion S (S × S)).obj (x.of ⊗ y.of)` is `x ⊗ y` by structure eta
    rfl)
  (id_tensorHom := fun _ {_ _} _ ↦ rfl)
  (tensorHom_id := fun {_ _} _ _ ↦ rfl)
  (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
    induction f₁ using hom_induction with | homMk t₁ φ₁ => ?_
    induction f₂ using hom_induction with | homMk t₂ φ₂ => ?_
    induction g₁ using hom_induction with | homMk s₁ ψ₁ => ?_
    induction g₂ using hom_induction with | homMk s₂ ψ₂ => ?_
    simp only [loc_homMk_tensorHom_homMk, homMk_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2
      ⟨Functor.Monoidal.μIso (tensor S) (s₁, s₂) (t₁, t₂), ?_, ?_⟩ <;> simp_loc_factors <;>
    exact tensorμ_whiskerRight_comp_tensorμ_comp_tensorHom _ _ _ _)
  (associator_naturality := fun f₁ f₂ f₃ ↦ by
    induction f₁ using hom_induction with | homMk t₁ φ₁ => ?_
    induction f₂ using hom_induction with | homMk t₂ φ₂ => ?_
    induction f₃ using hom_induction with | homMk t₃ φ₃ => ?_
    simp only [loc_homMk_tensorHom_homMk, loc_associator_hom, homMk_comp_inclusion_map,
      inclusion_map_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2 ⟨α_ t₁ t₂ t₃, ?_, ?_⟩ <;> simp_loc_factors <;>
    exact associator_whiskerRight_comp_whiskerLeft_associator_comp_tensorμ _ _ _)
  (leftUnitor_naturality := fun f ↦ by
    induction f using hom_induction with | homMk t φ => ?_
    rw [id_eq_homMk]
    simp only [loc_homMk_tensorHom_homMk, loc_leftUnitor_hom, homMk_comp_inclusion_map,
      inclusion_map_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2 ⟨λ_ t, ?_, ?_⟩ <;> simp_loc_factors <;>
    exact leftUnitor_whiskerRight_comp_whiskerLeft_leftUnitor_comp _)
  (rightUnitor_naturality := fun f ↦ by
    induction f using hom_induction with | homMk t φ => ?_
    rw [id_eq_homMk]
    simp only [loc_homMk_tensorHom_homMk, loc_rightUnitor_hom, homMk_comp_inclusion_map,
      inclusion_map_comp_homMk]
    refine (loc_homMk_eq_homMk_iff _ _).2 ⟨ρ_ t, ?_, ?_⟩ <;> simp_loc_factors <;>
    exact rightUnitor_whiskerRight_comp_whiskerLeft_rightUnitor_comp _)
  (pentagon := fun w x y z ↦ by
    simp only [loc_associator_hom, id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map,
      ← Functor.map_comp]
    exact congrArg _ (by rw [tensorHom_id, id_tensorHom]; exact pentagon _ _ _ _))
  (triangle := fun x y ↦ by
    simp only [loc_associator_hom, loc_leftUnitor_hom, loc_rightUnitor_hom, id_eq_inclusion_map,
      inclusion_map_tensorHom_inclusion_map, ← Functor.map_comp]
    exact congrArg _ (by rw [tensorHom_id, id_tensorHom]; exact triangle _ _))

variable (S) in
/-- The inclusion $`S \times S \longrightarrow S^{-1}S` is a strict monoidal functor. -/
instance : (inclusion S (S × S)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left f z := by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rw [loc_whiskerRight_def, id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map,
          tensorHom_id]
        -- `((inclusion S (S × S)).obj z).of` is `z` by definition of the inclusion
        rfl
      μIso_hom_natural_right z f := by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rw [loc_whiskerLeft_def, id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map,
          id_tensorHom]
        -- `((inclusion S (S × S)).obj z).of` is `z` by definition of the inclusion
        rfl }

/-- The unit morphism of the inclusion $`S \times S \longrightarrow S^{-1}S` is the identity. -/
@[simp]
lemma inclusion_ε : Functor.LaxMonoidal.ε (inclusion S (S × S)) = 𝟙 _ :=
  (rfl)

/-- The tensorator of the inclusion $`S \times S \longrightarrow S^{-1}S` is the identity. -/
@[simp]
lemma inclusion_μ (x y : S × S) : Functor.LaxMonoidal.μ (inclusion S (S × S)) x y = 𝟙 _ :=
  (rfl)

/-- The inverse unit morphism of the inclusion $`S \times S \longrightarrow S^{-1}S` is the
identity. -/
@[simp]
lemma inclusion_η : Functor.OplaxMonoidal.η (inclusion S (S × S)) = 𝟙 _ :=
  (rfl)

/-- The inverse tensorator of the inclusion $`S \times S \longrightarrow S^{-1}S` is the identity.
-/
@[simp]
lemma inclusion_δ (x y : S × S) : Functor.OplaxMonoidal.δ (inclusion S (S × S)) x y = 𝟙 _ :=
  (rfl)

end Braided

section Symmetric

variable [SymmetricCategory S]

/-- The tensor product of morphisms of $`S^{-1}S` commutes with the image of the componentwise
symmetry of $`S \times S` under the inclusion. This is the naturality, in both variables at once, of
the symmetry of $`S^{-1}S` defined below. -/
lemma loc_tensorHom_comp_inclusion_map_braiding {x x' y y' : Loc S S} (f : x ⟶ x')
    (g : y ⟶ y') :
    (f ⊗ₘ g) ≫ (inclusion S (S × S)).map (β_ x'.of y'.of).hom =
      (inclusion S (S × S)).map (β_ x.of y.of).hom ≫ (g ⊗ₘ f) := by
  induction f using hom_induction with | homMk t φ => ?_
  induction g using hom_induction with | homMk t' ψ => ?_
  simp only [loc_homMk_tensorHom_homMk, homMk_comp_inclusion_map, inclusion_map_comp_homMk]
  refine (loc_homMk_eq_homMk_iff _ _).2 ⟨β_ _ _, ?_, ?_⟩ <;> simp_loc_factors <;>
    simp only [prodBraided_braiding, Iso.prod_hom] <;>
  exact braiding_whiskerRight_comp_whiskerLeft_braiding_comp_tensorμ _ _

/-- The symmetry of $`S^{-1}S`: the image of the componentwise symmetry
$`(a, b) \otimes (a', b') \cong (a', b') \otimes (a, b)` of $`S \times S`
({name}`TauCeti.prodSymmetric`). -/
instance : SymmetricCategory (Loc S S) where
  braiding x y := (inclusion S (S × S)).mapIso (β_ x.of y.of)
  braiding_naturality_right x _ _ g := loc_tensorHom_comp_inclusion_map_braiding (𝟙 x) g
  braiding_naturality_left f z := loc_tensorHom_comp_inclusion_map_braiding f (𝟙 z)
  hexagon_forward x y z := by
    simp only [loc_associator_hom, Functor.mapIso_hom, loc_whiskerLeft_def, loc_whiskerRight_def,
      id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map, ← Functor.map_comp]
    exact congrArg _ (by
      rw [tensorHom_id, id_tensorHom]; exact BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse x y z := by
    simp only [loc_associator_inv, Functor.mapIso_hom, loc_whiskerLeft_def, loc_whiskerRight_def,
      id_eq_inclusion_map, inclusion_map_tensorHom_inclusion_map, ← Functor.map_comp]
    exact congrArg _ (by
      rw [tensorHom_id, id_tensorHom]; exact BraidedCategory.hexagon_reverse _ _ _)
  symmetry x y := by
    simp only [Functor.mapIso_hom, ← Functor.map_comp, id_eq_inclusion_map]
    -- `(x ⊗ y).of` is `x.of ⊗ y.of` by definition of `⊗`
    exact congrArg _ (SymmetricCategory.symmetry x.of y.of)

/-- The symmetry of $`S^{-1}S` is the image of the componentwise symmetry of $`S \times S`. -/
@[simp]
lemma loc_braiding_hom (x y : Loc S S) :
    (β_ x y).hom = (inclusion S (S × S)).map (β_ x.of y.of).hom :=
  (rfl)

/-- The inverse symmetry of $`S^{-1}S` is the image of the componentwise inverse symmetry of
$`S \times S`. -/
@[simp]
lemma loc_braiding_inv (x y : Loc S S) :
    (β_ x y).inv = (inclusion S (S × S)).map (β_ x.of y.of).inv :=
  (rfl)

variable (S) in
/-- The inclusion $`S \times S \longrightarrow S^{-1}S` is a strict symmetric monoidal functor. -/
instance : (inclusion S (S × S)).Braided where
  braided x y := by
    simp only [inclusion_μ, Category.id_comp, Category.comp_id, loc_braiding_hom]
    -- `((inclusion S (S × S)).obj x).of` is `x` by definition of the inclusion
    rfl

end Symmetric

end TauCeti.MonoidalActionCategory
