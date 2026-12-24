/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Sewing
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairings twisted by an object

Let $`V` be an object of a braided monoidal category. A *pairing of $`X` and $`Y` twisted by $`V`*
({forward}`TauCeti.TwistedPairing` of $`X`, $`Y` and $`V`) is a coevaluation
$`\eta : V \longrightarrow X \otimes Y` and an evaluation
$`\varepsilon : Y \otimes X \longrightarrow V` whose two zigzags are braidings with $`V`:

$`Y \otimes V \longrightarrow Y \otimes X \otimes Y \longrightarrow V \otimes Y` is $`\beta_{Y,V}`
and $`V \otimes X \longrightarrow X \otimes Y \otimes X \longrightarrow X \otimes V` is
$`\beta_{V,X}`.

For $`V = 𝟙` the braidings are unitors and this is an exact pairing in the sense of Mathlib's
{name}`CategoryTheory.ExactPairing` ({forward}`TauCeti.TwistedPairing.ofExactPairing`). Pairings
with values in a line other than the unit arise for orientation lines of Fredholm operators: two
determinant lines are paired into the orientation line of a tangent space rather than into the
ground ring, and the corresponding sewing map starts from that line.

* *Swap.* The braiding turns a pairing of $`X` and $`Y` twisted by $`V` into a pairing of $`Y` and
  $`X` twisted by $`V` ({forward}`TauCeti.TwistedPairing.swap`), with coevaluation
  $`\eta \gg \beta_{Y,X}^{-1}` and evaluation $`\beta_{X,Y} \gg \varepsilon`, exactly as Mathlib's
  {name}`CategoryTheory.BraidedCategory.exactPairing_swap` does for $`V = 𝟙`
  ({forward}`TauCeti.TwistedPairing.ofExactPairing_swap`). Where Mathlib's proof of
  {name (full := CategoryTheory.BraidedCategory.exactPairing_swap)}`exactPairing_swap` in
  {module}`Mathlib.CategoryTheory.Monoidal.Rigid.Braided` uses the Yang–Baxter equation, the zigzags
  here follow from the braid identities
  {name}`TauCeti.whiskerLeft_braiding_inv_comp_braiding_whiskerRight` and
  {name}`TauCeti.braiding_inv_whiskerRight_comp_whiskerLeft_braiding` and naturality of the
  braiding.
* *Tensor product with an exact pairing.* In a symmetric monoidal category, an exact pairing of
  $`X_1` and $`Y_1` and a pairing of $`X_2` and $`Y_2` twisted by $`V` give a pairing of
  $`X_1 \otimes X_2` and $`Y_2 \otimes Y_1` twisted by $`V`
  ({forward}`TauCeti.TwistedPairing.tensor`). The evaluation contracts $`Y_1 \otimes X_1` inside
  $`Y_2 \otimes X_2`, as in Mathlib's {name}`CategoryTheory.ExactPairing.tensor`; the coevaluation
  braids $`Y_1` past $`V` before expanding $`V` into $`X_2 \otimes Y_2`. For $`V = 𝟙` this is
  Mathlib's tensor product of exact pairings
  ({forward}`TauCeti.TwistedPairing.tensor_ofExactPairing`), and the zigzags are proved by sliding
  the inner evaluation past the outer coevaluation, as in Mathlib's proof for
  {name (full := CategoryTheory.ExactPairing.tensor)}`ExactPairing.tensor`, with one use of the
  symmetry of the braiding.
* *Sewing.* Morphisms $`F` out of $`A \otimes X` and $`G` out of $`Y \otimes Z` are sewn along a
  pairing of $`X` and $`Y` twisted by $`V` into a morphism out of $`A \otimes V \otimes Z`
  ({forward}`TauCeti.TwistedPairing.sewing`): the coevaluation expands $`V` into $`X \otimes Y`, and
  then $`F \otimes G` is applied. This is how counts of configurations broken at an intermediate end
  are composed when the two halves are glued through the orientation line $`V` of that end, rather
  than through the ground ring: the sewing map is the coevaluation. For the twisted pairing of an
  exact pairing and for maps into the unit, it agrees with the sewing
  {name}`TauCeti.ExactPairing.sewing` along the exact pairing up to the unitors
  ({forward}`TauCeti.TwistedPairing.sewing_ofExactPairing`). Sewing is natural in $`A`, $`Z` and the
  values of $`F` and $`G`, and associative by the interchange law alone
  ({forward}`TauCeti.TwistedPairing.sewing_assoc`). The zigzags of the pairing say that the
  evaluation $`Y \otimes X \longrightarrow V` is a unit for sewing on either side up to the braiding
  with $`V` ({forward}`TauCeti.TwistedPairing.sewing_evaluation_left`,
  {forward}`TauCeti.TwistedPairing.sewing_evaluation_right`), and so sewing with the functional
  $`T \triangleright X \gg \varepsilon` of a morphism $`T : A \longrightarrow Y`, or
  $`Y \triangleleft U \gg \varepsilon` of $`U : Z \longrightarrow X`, composes with that morphism
  ({forward}`TauCeti.TwistedPairing.sewing_whiskerRight_comp_evaluation`,
  {forward}`TauCeti.TwistedPairing.sewing_whiskerLeft_comp_evaluation`).

## Main definitions

* {forward}`TauCeti.TwistedPairing`: a pairing of $`X` and $`Y` twisted by $`V`.
* {forward}`TauCeti.TwistedPairing.ofExactPairing`: an exact pairing as a pairing twisted by the
  unit.
* {forward}`TauCeti.TwistedPairing.swap`: the braided swap of a twisted pairing.
* {forward}`TauCeti.TwistedPairing.tensor`: the tensor product of an exact pairing and a twisted
  pairing.
* {forward}`TauCeti.TwistedPairing.sewing`: the sewing of morphisms along a twisted pairing.

## Main results

* {forward}`TauCeti.TwistedPairing.sewing_evaluation_left`,
  {forward}`TauCeti.TwistedPairing.sewing_evaluation_right`: the twisted snake identities of sewing.
* {forward}`TauCeti.TwistedPairing.sewing_assoc`: sewing is associative.
* {forward}`TauCeti.TwistedPairing.sewing_ofExactPairing`: for the twisted pairing of an exact
  pairing and for maps into the unit, sewing agrees with the sewing along the exact pairing up to
  the unitors.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, _Tensor categories_, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, on exact pairings and the zigzag identities.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A *pairing of {lean}`X` and {lean}`Y` twisted by {lean}`V`*: a coevaluation
$`V \longrightarrow X \otimes Y` and an evaluation $`Y \otimes X \longrightarrow V` whose zigzags
$`Y \otimes V \longrightarrow V \otimes Y` and $`V \otimes X \longrightarrow X \otimes V` are the
braidings with {lean}`V`. For $`V = 𝟙` this is an exact pairing
({forward}`TauCeti.TwistedPairing.ofExactPairing`). -/
@[ext]
structure TwistedPairing (X Y V : C) where
  /-- The coevaluation $`V \longrightarrow X \otimes Y`. -/
  coevaluation : V ⟶ X ⊗ Y
  /-- The evaluation $`Y \otimes X \longrightarrow V`. -/
  evaluation : Y ⊗ X ⟶ V
  /-- The zigzag through {lean}`Y` is the braiding of {lean}`Y` past {lean}`V`. -/
  coevaluation_evaluation :
    Y ◁ coevaluation ≫ (α_ Y X Y).inv ≫ evaluation ▷ Y = (β_ Y V).hom
  /-- The zigzag through {lean}`X` is the braiding of {lean}`V` past {lean}`X`. -/
  evaluation_coevaluation :
    coevaluation ▷ X ≫ (α_ X Y X).hom ≫ X ◁ evaluation = (β_ V X).hom

namespace TwistedPairing

/-- An exact pairing of {lean}`X` and {lean}`Y` is a pairing of {lean}`X` and {lean}`Y` twisted by
the unit: the braidings of an object with the unit are the unitors. -/
def ofExactPairing (X Y : C) [ExactPairing X Y] : TwistedPairing X Y (𝟙_ C) where
  coevaluation := η_ X Y
  evaluation := ε_ X Y
  coevaluation_evaluation := by
    rw [ExactPairing.coevaluation_evaluation, braiding_tensorUnit_right]
  evaluation_coevaluation := by
    rw [ExactPairing.evaluation_coevaluation, braiding_tensorUnit_left]

/-- The coevaluation of an exact pairing as a twisted pairing. -/
@[simp]
theorem ofExactPairing_coevaluation (X Y : C) [ExactPairing X Y] :
    (ofExactPairing X Y).coevaluation = η_ X Y :=
  (rfl)

/-- The evaluation of an exact pairing as a twisted pairing. -/
@[simp]
theorem ofExactPairing_evaluation (X Y : C) [ExactPairing X Y] :
    (ofExactPairing X Y).evaluation = ε_ X Y :=
  (rfl)

variable {X Y V : C}

/-- The zigzag of the swap through {lean}`X`. -/
private theorem swap_coevaluation_evaluation_aux (P : TwistedPairing X Y V) :
    X ◁ (P.coevaluation ≫ (β_ Y X).inv) ≫ (α_ X Y X).inv ≫ ((β_ X Y).hom ≫ P.evaluation) ▷ X =
      (β_ X V).hom := by
  -- Trade the two crossings for braidings with `X ⊗ Y` and `Y ⊗ X`, which naturality turns into
  -- braidings with `V` around the other zigzag of `P`.
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    whiskerLeft_braiding_inv_comp_braiding_whiskerRight_assoc, braiding_naturality_right_assoc,
    ← braiding_inv_naturality_right, reassoc_of% P.evaluation_coevaluation, Iso.hom_inv_id,
    Category.comp_id]

/-- The zigzag of the swap through {lean}`Y`. -/
private theorem swap_evaluation_coevaluation_aux (P : TwistedPairing X Y V) :
    (P.coevaluation ≫ (β_ Y X).inv) ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ((β_ X Y).hom ≫ P.evaluation) =
      (β_ V Y).hom := by
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    braiding_inv_whiskerRight_comp_whiskerLeft_braiding_assoc, braiding_naturality_left_assoc,
    ← braiding_inv_naturality_left, reassoc_of% P.coevaluation_evaluation, Iso.hom_inv_id,
    Category.comp_id]

/-- The *swap* of a pairing of {lean}`X` and {lean}`Y` twisted by {lean}`V`: the pairing of
{lean}`Y` and {lean}`X` twisted by {lean}`V` with coevaluation $`\eta \gg \beta_{Y,X}^{-1}` and
evaluation $`\beta_{X,Y} \gg \varepsilon`. For an exact pairing this is Mathlib's
{name}`CategoryTheory.BraidedCategory.exactPairing_swap`
({forward}`TauCeti.TwistedPairing.ofExactPairing_swap`). -/
def swap (P : TwistedPairing X Y V) : TwistedPairing Y X V where
  coevaluation := P.coevaluation ≫ (β_ Y X).inv
  evaluation := (β_ X Y).hom ≫ P.evaluation
  coevaluation_evaluation := swap_coevaluation_evaluation_aux P
  evaluation_coevaluation := swap_evaluation_coevaluation_aux P

/-- The coevaluation of the swap is the coevaluation followed by the inverse braiding. -/
@[simp]
theorem swap_coevaluation (P : TwistedPairing X Y V) :
    P.swap.coevaluation = P.coevaluation ≫ (β_ Y X).inv :=
  (rfl)

/-- The evaluation of the swap is the braiding followed by the evaluation. -/
@[simp]
theorem swap_evaluation (P : TwistedPairing X Y V) :
    P.swap.evaluation = (β_ X Y).hom ≫ P.evaluation :=
  (rfl)

/-- For an exact pairing, the swap of the twisted pairing is the twisted pairing of Mathlib's
swapped exact pairing {name}`CategoryTheory.BraidedCategory.exactPairing_swap`. -/
theorem ofExactPairing_swap (X Y : C) [ExactPairing X Y] :
    (ofExactPairing X Y).swap = @ofExactPairing C _ _ _ Y X (exactPairing_swap X Y) :=
  (rfl)

/-! ### Sewing along a twisted pairing -/

variable {A A' Z Z' W W' W₁ W₂ : C}

/-- The *sewing* of a morphism {lean}`F` out of $`A \otimes X` and a morphism {lean}`G` out of
$`Y \otimes Z` along a pairing {lean}`P` of {lean}`X` and {lean}`Y` twisted by {lean}`V`: the
morphism out of $`A \otimes V \otimes Z` that expands {lean}`V` into $`X \otimes Y` by the
coevaluation of {lean}`P` and applies $`F \otimes G`:
$`A \otimes V \otimes Z \longrightarrow A \otimes (X \otimes Y) \otimes Z \cong (A \otimes X) \otimes (Y \otimes Z) \longrightarrow W \otimes W'`.
For the twisted pairing of an exact pairing and for maps into the unit, this agrees with the sewing
{name}`TauCeti.ExactPairing.sewing` along the exact pairing up to the unitors
({forward}`TauCeti.TwistedPairing.sewing_ofExactPairing`). -/
def sewing (P : TwistedPairing X Y V) (F : A ⊗ X ⟶ W) (G : Y ⊗ Z ⟶ W') :
    A ⊗ V ⊗ Z ⟶ W ⊗ W' :=
  A ◁ (P.coevaluation ▷ Z) ⊗≫ (F ⊗ₘ G)

/-- The sewing expands {lean}`V` by the coevaluation and applies $`F \otimes G`. -/
lemma sewing_def (P : TwistedPairing X Y V) (F : A ⊗ X ⟶ W) (G : Y ⊗ Z ⟶ W') :
    P.sewing F G = A ◁ (P.coevaluation ▷ Z) ⊗≫ (F ⊗ₘ G) :=
  (rfl)

/-- Sewing is natural in the first factor {lean}`A` of the source of {lean}`F`. -/
theorem sewing_whiskerRight_comp (P : TwistedPairing X Y V) (f : A' ⟶ A) (F : A ⊗ X ⟶ W)
    (G : Y ⊗ Z ⟶ W') : P.sewing (f ▷ X ≫ F) G = f ▷ (V ⊗ Z) ≫ P.sewing F G := by
  simp only [sewing_def, tensorHom_def, comp_whiskerRight]
  -- Move `f` below the coevaluation, which acts on the other factor.
  calc
    _ = 𝟙 _ ⊗≫ (A' ◁ (P.coevaluation ▷ Z) ≫ f ▷ ((X ⊗ Y) ⊗ Z)) ⊗≫ F ▷ (Y ⊗ Z) ≫ W ◁ G := by
      monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (V ⊗ Z) ≫ A ◁ (P.coevaluation ▷ Z)) ⊗≫ F ▷ (Y ⊗ Z) ≫ W ◁ G := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Sewing is natural in the last factor {lean}`Z` of the source of {lean}`G`. -/
theorem sewing_whiskerLeft_comp (P : TwistedPairing X Y V) (F : A ⊗ X ⟶ W) (g : Z' ⟶ Z)
    (G : Y ⊗ Z ⟶ W') : P.sewing F (Y ◁ g ≫ G) = A ◁ V ◁ g ≫ P.sewing F G := by
  simp only [sewing_def, tensorHom_def', MonoidalCategory.whiskerLeft_comp]
  -- Move `g` above the coevaluation, which acts on the other factor.
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (P.coevaluation ▷ Z' ≫ (X ⊗ Y) ◁ g) ⊗≫ A ◁ X ◁ G ⊗≫ F ▷ W' := by
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (V ◁ g ≫ P.coevaluation ▷ Z) ⊗≫ A ◁ X ◁ G ⊗≫ F ▷ W' := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Sewing commutes with morphisms applied to the values of {lean}`F` and {lean}`G`. -/
theorem sewing_comp_tensorHom (P : TwistedPairing X Y V) (F : A ⊗ X ⟶ W) (G : Y ⊗ Z ⟶ W')
    (h : W ⟶ W₁) (k : W' ⟶ W₂) : P.sewing F G ≫ (h ⊗ₘ k) = P.sewing (F ≫ h) (G ≫ k) := by
  simp only [sewing_def, monoidalComp, Category.assoc, tensorHom_comp_tensorHom]

/-- *The twisted snake identity on the left.* Sewing the evaluation $`Y \otimes X \longrightarrow V`
of {lean}`P` with a morphism {lean}`G` out of $`Y \otimes Z` braids {lean}`Y` past {lean}`V` and
applies {lean}`G`. For $`V = 𝟙` the braiding is a composite of unitors
({name}`CategoryTheory.braiding_tensorUnit_right`), so the evaluation is a left unit for sewing up
to unitors. -/
@[simp]
theorem sewing_evaluation_left (P : TwistedPairing X Y V) (G : Y ⊗ Z ⟶ W') :
    P.sewing P.evaluation G =
      (α_ Y V Z).inv ≫ (β_ Y V).hom ▷ Z ≫ (α_ V Y Z).hom ≫ V ◁ G := by
  rw [sewing_def, tensorHom_def]
  -- The coevaluation followed by the evaluation on `Y ⊗ X` is the zigzag of `P` through `Y`.
  calc
    _ = 𝟙 _ ⊗≫ (Y ◁ P.coevaluation ≫ (α_ Y X Y).inv ≫ P.evaluation ▷ Y) ▷ Z ⊗≫ V ◁ G := by
      monoidal
    _ = _ := by
      rw [P.coevaluation_evaluation]
      monoidal

/-- *The twisted snake identity on the right.* Sewing a morphism {lean}`F` out of $`A \otimes X`
with the evaluation $`Y \otimes X \longrightarrow V` of {lean}`P` braids {lean}`V` past {lean}`X`
and applies {lean}`F`. For $`V = 𝟙` the braiding is a composite of unitors
({name}`CategoryTheory.braiding_tensorUnit_left`), so the evaluation is a right unit for sewing up
to unitors. -/
@[simp]
theorem sewing_evaluation_right (P : TwistedPairing X Y V) (F : A ⊗ X ⟶ W) :
    P.sewing F P.evaluation = A ◁ (β_ V X).hom ≫ (α_ A X V).inv ≫ F ▷ V := by
  rw [sewing_def, tensorHom_def']
  -- The coevaluation followed by the evaluation on `Y ⊗ X` is the zigzag of `P` through `X`.
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (P.coevaluation ▷ X ≫ (α_ X Y X).hom ≫ X ◁ P.evaluation) ⊗≫ F ▷ V := by
      monoidal
    _ = _ := by
      rw [P.evaluation_coevaluation]
      monoidal

/-- *Sewing with the functional of a morphism on the left.* For $`T : A \longrightarrow Y`, sewing
the morphism $`T \triangleright X \gg \varepsilon` out of $`A \otimes X` with {lean}`G` is
{lean}`T`, followed by the braiding of {lean}`Y` past {lean}`V` and by {lean}`G`. -/
@[simp]
theorem sewing_whiskerRight_comp_evaluation (P : TwistedPairing X Y V) (T : A ⟶ Y)
    (G : Y ⊗ Z ⟶ W') :
    P.sewing (T ▷ X ≫ P.evaluation) G =
      T ▷ (V ⊗ Z) ≫ (α_ Y V Z).inv ≫ (β_ Y V).hom ▷ Z ≫ (α_ V Y Z).hom ≫ V ◁ G := by
  rw [sewing_whiskerRight_comp, sewing_evaluation_left]

/-- *Sewing with the functional of a morphism on the right.* For $`U : Z \longrightarrow X`, sewing
{lean}`F` with the morphism $`Y \triangleleft U \gg \varepsilon` out of $`Y \otimes Z` is {lean}`U`,
followed by the braiding of {lean}`V` past {lean}`X` and by {lean}`F`. -/
@[simp]
theorem sewing_whiskerLeft_comp_evaluation (P : TwistedPairing X Y V) (F : A ⊗ X ⟶ W)
    (U : Z ⟶ X) :
    P.sewing F (Y ◁ U ≫ P.evaluation) =
      A ◁ V ◁ U ≫ A ◁ (β_ V X).hom ≫ (α_ A X V).inv ≫ F ▷ V := by
  rw [sewing_whiskerLeft_comp, sewing_evaluation_right]

/-- *Sewing along an exact pairing.* For the twisted pairing of an exact pairing of {lean}`X` and
{lean}`Y`, sewing functionals {lean}`F` on $`A \otimes X` and {lean}`G` on $`Y \otimes Z` is the
sewing {name}`TauCeti.ExactPairing.sewing` of {lean}`F` and {lean}`G` along the exact pairing, up to
the unitors of the unit factors. -/
theorem sewing_ofExactPairing [ExactPairing X Y] (F : A ⊗ X ⟶ 𝟙_ C) (G : Y ⊗ Z ⟶ 𝟙_ C) :
    (ofExactPairing X Y).sewing F G ≫ (λ_ (𝟙_ C)).hom =
      A ◁ (λ_ Z).hom ≫ ExactPairing.sewing F G := by
  rw [sewing_def, ExactPairing.sewing_def, ofExactPairing_coevaluation]
  monoidal

/-- *Sewing is associative.* For pairings {lean}`P` of {lean}`X` and {lean}`Y` twisted by {lean}`V`
and {lean}`P'` of {lean}`X'` and {lean}`Y'` twisted by {lean}`V'`, and morphisms {lean}`F` out of
$`A \otimes X`, {lean}`G` out of $`Y \otimes X'` and {lean}`H` out of $`Y' \otimes Z`, sewing along
{lean}`P` and then along {lean}`P'` gives the same morphism out of
$`A \otimes V \otimes V' \otimes Z` as sewing along {lean}`P'` and then along {lean}`P`, up to the
associators. -/
theorem sewing_assoc {X' Y' V' W₃ : C} (P : TwistedPairing X Y V) (P' : TwistedPairing X' Y' V')
    (F : A ⊗ X ⟶ W₁) (G : Y ⊗ X' ⟶ W₂) (H : Y' ⊗ Z ⟶ W₃) :
    P'.sewing ((α_ A V X').hom ≫ P.sewing F G) H =
      (α_ A V (V' ⊗ Z)).hom ≫ P.sewing F (P'.sewing G H) ≫ (α_ W₁ W₂ W₃).inv := by
  -- Both sides expand `V` and `V'` and then apply `F`, `G` and `H`; they differ only in the order
  -- of independent steps, which the interchange law exchanges.
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (V ◁ P'.coevaluation ≫ P.coevaluation ▷ (X' ⊗ Y')) ▷ Z ⊗≫
          F ▷ (Y ⊗ X' ⊗ Y' ⊗ Z) ⊗≫ W₁ ◁ G ▷ (Y' ⊗ Z) ⊗≫ (W₁ ⊗ W₂) ◁ H := by
      simp only [sewing_def, tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (P.coevaluation ▷ V' ≫ (X ⊗ Y) ◁ P'.coevaluation) ▷ Z ⊗≫
          F ▷ (Y ⊗ X' ⊗ Y' ⊗ Z) ⊗≫ W₁ ◁ G ▷ (Y' ⊗ Z) ⊗≫ (W₁ ⊗ W₂) ◁ H := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ A ◁ P.coevaluation ▷ (V' ⊗ Z) ⊗≫
          ((A ⊗ X) ◁ (Y ◁ P'.coevaluation ▷ Z) ≫ F ▷ (Y ⊗ (X' ⊗ Y') ⊗ Z)) ⊗≫
            W₁ ◁ G ▷ (Y' ⊗ Z) ⊗≫ (W₁ ⊗ W₂) ◁ H := by
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ P.coevaluation ▷ (V' ⊗ Z) ⊗≫
          (F ▷ (Y ⊗ V' ⊗ Z) ≫ W₁ ◁ (Y ◁ P'.coevaluation ▷ Z)) ⊗≫
            W₁ ◁ G ▷ (Y' ⊗ Z) ⊗≫ (W₁ ⊗ W₂) ◁ H := by
      rw [whisker_exchange]
    _ = _ := by
      simp only [sewing_def, tensorHom_def]
      monoidal

end TwistedPairing

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace TwistedPairing

/-- In a symmetric monoidal category, swapping a twisted pairing twice gives it back. -/
@[simp]
theorem swap_swap {X Y V : C} (P : TwistedPairing X Y V) : P.swap.swap = P := by
  ext
  · rw [swap_coevaluation, swap_coevaluation, Category.assoc,
      ← SymmetricCategory.braiding_swap_eq_inv_braiding Y X, Iso.hom_inv_id, Category.comp_id]
  · simp

/-- The zigzag of the tensor product through $`Y_2 \otimes Y_1`. -/
private theorem tensor_coevaluation_evaluation_aux {X₁ Y₁ X₂ Y₂ V : C} [ExactPairing X₁ Y₁]
    (P : TwistedPairing X₂ Y₂ V) :
    (Y₂ ⊗ Y₁) ◁ ((λ_ V).inv ≫ η_ X₁ Y₁ ▷ V ⊗≫ X₁ ◁ ((β_ Y₁ V).hom ≫ P.coevaluation ▷ Y₁) ⊗≫
        𝟙 ((X₁ ⊗ X₂) ⊗ Y₂ ⊗ Y₁)) ≫ (α_ (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)).inv ≫
      (𝟙 ((Y₂ ⊗ Y₁) ⊗ X₁ ⊗ X₂) ⊗≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ P.evaluation) ▷ (Y₂ ⊗ Y₁) =
      (β_ (Y₂ ⊗ Y₁) V).hom := by
  -- Slide the evaluation of `Y₁ ⊗ X₁` before the coevaluation of `P`: the zigzag of `Y₁` closes,
  -- leaving the braiding of `Y₁` past `V` and the twisted zigzag of `Y₂`.
  calc
    _ = 𝟙 _ ⊗≫ (Y₂ ⊗ Y₁) ◁ η_ X₁ Y₁ ▷ V ⊗≫
          Y₂ ◁ ((Y₁ ⊗ X₁) ◁ ((β_ Y₁ V).hom ≫ P.coevaluation ▷ Y₁) ≫
            ε_ X₁ Y₁ ▷ ((X₂ ⊗ Y₂) ⊗ Y₁)) ⊗≫ P.evaluation ▷ (Y₂ ⊗ Y₁) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Y₂ ⊗ Y₁) ◁ η_ X₁ Y₁ ▷ V ⊗≫
          Y₂ ◁ (ε_ X₁ Y₁ ▷ (Y₁ ⊗ V) ≫ 𝟙_ C ◁ ((β_ Y₁ V).hom ≫ P.coevaluation ▷ Y₁)) ⊗≫
            P.evaluation ▷ (Y₂ ⊗ Y₁) := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₁ ◁ η_ X₁ Y₁ ⊗≫ ε_ X₁ Y₁ ▷ Y₁) ▷ V) ⊗≫ Y₂ ◁ (β_ Y₁ V).hom ⊗≫
          (Y₂ ◁ P.coevaluation ≫ (α_ Y₂ X₂ Y₂).inv ≫ P.evaluation ▷ Y₂) ▷ Y₁ ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'', P.coevaluation_evaluation,
        braiding_tensor_left_hom]
      monoidal

/-- The zigzag of the tensor product through $`X_1 \otimes X_2`. -/
private theorem tensor_evaluation_coevaluation_aux {X₁ Y₁ X₂ Y₂ V : C} [ExactPairing X₁ Y₁]
    (P : TwistedPairing X₂ Y₂ V) :
    ((λ_ V).inv ≫ η_ X₁ Y₁ ▷ V ⊗≫ X₁ ◁ ((β_ Y₁ V).hom ≫ P.coevaluation ▷ Y₁) ⊗≫
        𝟙 ((X₁ ⊗ X₂) ⊗ Y₂ ⊗ Y₁)) ▷ (X₁ ⊗ X₂) ≫ (α_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) (X₁ ⊗ X₂)).hom ≫
      (X₁ ⊗ X₂) ◁ (𝟙 ((Y₂ ⊗ Y₁) ⊗ X₁ ⊗ X₂) ⊗≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ P.evaluation) =
      (β_ V (X₁ ⊗ X₂)).hom := by
  -- Slide the evaluation of `Y₁ ⊗ X₁` before the coevaluation of `P` and past the braiding of
  -- `Y₁` and `V`, which becomes the braiding of `V` past `X₁` by symmetry; then the zigzag of
  -- `X₁` closes, leaving the twisted zigzag of `X₂`.
  calc
    _ = 𝟙 _ ⊗≫ η_ X₁ Y₁ ▷ (V ⊗ X₁ ⊗ X₂) ⊗≫ X₁ ◁ ((β_ Y₁ V).hom ▷ (X₁ ⊗ X₂)) ⊗≫
          X₁ ◁ ((P.coevaluation ▷ (Y₁ ⊗ X₁) ≫ (X₂ ⊗ Y₂) ◁ ε_ X₁ Y₁) ▷ X₂) ⊗≫
            (X₁ ⊗ X₂) ◁ P.evaluation := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ X₁ Y₁ ▷ (V ⊗ X₁ ⊗ X₂) ⊗≫ X₁ ◁ ((β_ Y₁ V).hom ▷ (X₁ ⊗ X₂)) ⊗≫
          X₁ ◁ ((V ◁ ε_ X₁ Y₁ ≫ P.coevaluation ▷ 𝟙_ C) ▷ X₂) ⊗≫
            (X₁ ⊗ X₂) ◁ P.evaluation := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ η_ X₁ Y₁ ▷ (V ⊗ X₁ ⊗ X₂) ⊗≫
          X₁ ◁ (((β_ Y₁ V).hom ▷ X₁ ≫ (α_ V Y₁ X₁).hom ≫ V ◁ ε_ X₁ Y₁) ▷ X₂) ⊗≫
            X₁ ◁ (P.coevaluation ▷ X₂ ≫ (α_ X₂ Y₂ X₂).hom ≫ X₂ ◁ P.evaluation) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ X₁ Y₁ ▷ (V ⊗ X₁) ≫ (X₁ ⊗ Y₁) ◁ (β_ X₁ V).inv) ▷ X₂ ⊗≫
          X₁ ◁ ε_ X₁ Y₁ ▷ V ▷ X₂ ⊗≫ X₁ ◁ (β_ V X₂).hom ⊗≫ 𝟙 _ := by
      rw [braiding_whiskerRight_comp_whiskerLeft, P.evaluation_coevaluation,
        braiding_tensorUnit_left]
      monoidal
    _ = 𝟙 _ ⊗≫ (β_ X₁ V).inv ▷ X₂ ⊗≫ ((η_ X₁ Y₁ ▷ X₁ ⊗≫ X₁ ◁ ε_ X₁ Y₁) ▷ V) ▷ X₂ ⊗≫
          X₁ ◁ (β_ V X₂).hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'',
        ← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_tensor_right_hom]
      monoidal

/-- The *tensor product* of an exact pairing of {lean}`X₁` and {lean}`Y₁` with a pairing of
{lean}`X₂` and {lean}`Y₂` twisted by {lean}`V`: the pairing of $`X_1 \otimes X_2` and
$`Y_2 \otimes Y_1` twisted by {lean}`V` whose evaluation contracts $`Y_1 \otimes X_1` and then
evaluates $`Y_2 \otimes X_2 \longrightarrow V`, and whose coevaluation expands
$`𝟙 \longrightarrow X_1 \otimes Y_1`, braids {lean}`Y₁` past {lean}`V` and then expands
$`V \longrightarrow X_2 \otimes Y_2`. For $`V = 𝟙` this is Mathlib's
{name}`CategoryTheory.ExactPairing.tensor`
({forward}`TauCeti.TwistedPairing.tensor_ofExactPairing`). -/
def tensor (X₁ Y₁ : C) {X₂ Y₂ V : C} [ExactPairing X₁ Y₁] (P : TwistedPairing X₂ Y₂ V) :
    TwistedPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) V where
  coevaluation :=
    (λ_ V).inv ≫ η_ X₁ Y₁ ▷ V ⊗≫ X₁ ◁ ((β_ Y₁ V).hom ≫ P.coevaluation ▷ Y₁) ⊗≫ 𝟙 _
  evaluation := 𝟙 _ ⊗≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ P.evaluation
  coevaluation_evaluation := tensor_coevaluation_evaluation_aux P
  evaluation_coevaluation := tensor_evaluation_coevaluation_aux P

/-- The coevaluation of the tensor product expands $`𝟙 \longrightarrow X_1 \otimes Y_1`, braids
{lean}`Y₁` past {lean}`V` and expands $`V \longrightarrow X_2 \otimes Y_2`. -/
@[simp]
theorem tensor_coevaluation {X₁ Y₁ X₂ Y₂ V : C} [ExactPairing X₁ Y₁] (P : TwistedPairing X₂ Y₂ V) :
    (P.tensor X₁ Y₁).coevaluation =
      (λ_ V).inv ≫ η_ X₁ Y₁ ▷ V ⊗≫ X₁ ◁ ((β_ Y₁ V).hom ≫ P.coevaluation ▷ Y₁) ⊗≫ 𝟙 _ :=
  (rfl)

/-- The evaluation of the tensor product contracts $`Y_1 \otimes X_1` and then evaluates
$`Y_2 \otimes X_2 \longrightarrow V`. -/
@[simp]
theorem tensor_evaluation {X₁ Y₁ X₂ Y₂ V : C} [ExactPairing X₁ Y₁] (P : TwistedPairing X₂ Y₂ V) :
    (P.tensor X₁ Y₁).evaluation =
      𝟙 _ ⊗≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ P.evaluation :=
  (rfl)

/-- For two exact pairings, the tensor product of twisted pairings is the twisted pairing of
Mathlib's tensor product of exact pairings {name}`CategoryTheory.ExactPairing.tensor`. -/
theorem tensor_ofExactPairing (X₁ Y₁ X₂ Y₂ : C) [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    (ofExactPairing X₂ Y₂).tensor X₁ Y₁ = ofExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
  ext
  · simp only [tensor_coevaluation, ofExactPairing_coevaluation,
      ExactPairing.tensor_coevaluation, braiding_tensorUnit_right]
    monoidal
  · simp [ExactPairing.tensor_evaluation]

end TwistedPairing

end Symmetric

end TauCeti
