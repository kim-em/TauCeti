/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.Combinatorics.PlanarMatching.Rigid
import scripts.DocRoles

set_option doc.verso true

/-!
# The rigid structure of the linear Temperley–Lieb category

Every object of the linear Temperley–Lieb category {forward_lean}`TauCeti.TLCat R δ` is its own
dual, so {forward_lean (ns := TauCeti.TLCat)}`TLCat R δ` is a rigid monoidal $`R`-linear category,
for every commutative ring $`R` and every loop value $`\delta : R`.

The self-duality of {forward_lean (ns := TauCeti.TLCat)}`TLCat.of n` is the image, under the strict
monoidal linearization functor
{forward_lean (ns := TauCeti.TLCat)}`(TauCeti.TLCat.linearize R δ : TLDiagCat ⥤ TLCat R δ)`, of the
self-duality of {forward_lean (ns := TauCeti.TLCat)}`TLDiagCat.of n` in the Temperley–Lieb diagram
category. Its coevaluation is the basis morphism of $`n` nested cups and its evaluation the basis
morphism of $`n` nested caps ({forward}`TauCeti.TLCat.coevaluation_eq_diagBasis`,
{forward}`TauCeti.TLCat.evaluation_eq_diagBasis`). On the generating object
{forward_lean (ns := TauCeti.TLCat)}`TLCat.of 1` they are the cup and the cap, and closing the
strand gives the loop value:
$`\eta \gg \varepsilon = \delta \cdot \mathbb{1}_{\mathbb{1}_{\operatorname{TLCat}(R, \delta)}}`
({forward}`TauCeti.TLCat.coevaluation_comp_evaluation_one`). So the generating object of
{forward_lean (ns := TauCeti.TLCat)}`TLCat R δ` is a self-duality with circle value $`\delta`, the
input of the $`R`-linear universal property of {forward_lean (ns := TauCeti.TLCat)}`TLCat R δ`.

Linearization is compatible with the rigid structures: it sends coevaluations, evaluations and right
adjoint mates in {forward_lean (ns := TauCeti.TLCat)}`TLDiagCat` to those in
{forward_lean (ns := TauCeti.TLCat)}`TLCat R δ`, and it sends the self-duality of each object of
{forward_lean (ns := TauCeti.TLCat)}`TLDiagCat` to that of its image along the identity
({forward}`TauCeti.TLCat.linearize_sendsSelfDuality`).

## Main definitions

* {forward}`TauCeti.TLCat.instExactPairing`: every object of
  {forward_lean (ns := TauCeti.TLCat)}`TLCat R δ` is self-dual.
* {forward}`TauCeti.TLCat.instRigidCategory`: {forward_lean (ns := TauCeti.TLCat)}`TLCat R δ` is
  rigid, with every object its own left and right dual.

## Main results

* {forward}`TauCeti.TLCat.coevaluation_eq_diagBasis`,
  {forward}`TauCeti.TLCat.evaluation_eq_diagBasis`: the coevaluation and evaluation of $`X` are the
  basis morphisms of
  {forward_lean (ns := TauCeti.TLCat)}`(X : TLCat R δ).as` nested cups and caps.
* {forward}`TauCeti.TLCat.coevaluation_one`, {forward}`TauCeti.TLCat.evaluation_one`: on
  {forward_lean (ns := TauCeti.TLCat)}`of 1` they are {name (full := TauCeti.TLCat.cup)}`cup` and
  {name (full := TauCeti.TLCat.cap)}`cap`.
* {forward}`TauCeti.TLCat.coevaluation_comp_evaluation_one`: the closed circle on the generating
  object is $`\delta` times the identity of the unit.
* {forward}`TauCeti.TLCat.whiskerLeft_cup_comp_cap_whiskerRight`,
  {forward}`TauCeti.TLCat.cup_whiskerRight_comp_whiskerLeft_cap`: the zigzag identities of the
  generating object, with the identity structural isomorphisms of
  {forward_lean (ns := TauCeti.TLCat)}`TLCat R δ` removed.
* {forward}`TauCeti.TLCat.linearize_map_coevaluation`,
  {forward}`TauCeti.TLCat.linearize_map_evaluation`,
  {forward}`TauCeti.TLCat.linearize_map_rightAdjointMate`: linearization preserves the rigid
  structure.
* {forward}`TauCeti.TLCat.linearize_mapRightDualIso`: the dual comparison isomorphism of
  linearization is the identity.
* {forward}`TauCeti.TLCat.linearize_sendsSelfDuality`: linearization sends each self-duality of
  {forward_lean (ns := TauCeti.TLCat)}`TLDiagCat` to the corresponding one of
  {forward_lean (ns := TauCeti.TLCat)}`TLCat R δ`.

## References

* J. Chen, _The Temperley–Lieb categories and skein modules_, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-- *Every object of {lean}`TLCat R δ` is self-dual*: the self-duality of {forward_lean}`of n` is
the image under {lean}`linearize R δ` of that of {forward_lean}`TLDiagCat.of n`, with coevaluation
$`n` nested cups and evaluation $`n` nested caps. The zigzag identities are the images of those in
{name}`TLDiagCat`. -/
noncomputable instance instExactPairing (X : TLCat R δ) : ExactPairing X X where
  coevaluation' := (linearize R δ).map (η_ (TLDiagCat.of X.as) (TLDiagCat.of X.as))
  evaluation' := (linearize R δ).map (ε_ (TLDiagCat.of X.as) (TLDiagCat.of X.as))
  coevaluation_evaluation' := by
    -- `linearize R δ` is strict monoidal, so it sends the zigzag identities of `TLDiagCat.of X.as`
    -- to those of its image `of X.as = X`.
    have h := congrArg (linearize R δ).map
      (ExactPairing.coevaluation_evaluation (TLDiagCat.of X.as) (TLDiagCat.of X.as))
    simp only [Functor.map_comp, linearize_map_whiskerLeft, linearize_map_whiskerRight,
      linearize_map_associator_inv, linearize_map_rightUnitor_hom,
      linearize_map_leftUnitor_inv] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg (linearize R δ).map
      (ExactPairing.evaluation_coevaluation (TLDiagCat.of X.as) (TLDiagCat.of X.as))
    simp only [Functor.map_comp, linearize_map_whiskerLeft, linearize_map_whiskerRight,
      linearize_map_associator_hom, linearize_map_leftUnitor_hom,
      linearize_map_rightUnitor_inv] at h
    exact h

/-- Linearization sends the coevaluation of an object of {name}`TLDiagCat` to the coevaluation of
its image. -/
@[simp]
theorem linearize_map_coevaluation (X : TLDiagCat) :
    (linearize R δ).map (η_ X X) = η_ ((linearize R δ).obj X) ((linearize R δ).obj X) :=
  -- The coevaluation of `(linearize R δ).obj X = of X.as` is by definition the image of the one of
  -- `TLDiagCat.of X.as`, which is `X` up to structure eta.
  (rfl)

/-- Linearization sends the evaluation of an object of {name}`TLDiagCat` to the evaluation of its
image. -/
@[simp]
theorem linearize_map_evaluation (X : TLDiagCat) :
    (linearize R δ).map (ε_ X X) = ε_ ((linearize R δ).obj X) ((linearize R δ).obj X) :=
  -- The evaluation of `(linearize R δ).obj X = of X.as` is by definition the image of the one of
  -- `TLDiagCat.of X.as`, which is `X` up to structure eta.
  (rfl)

/-- *The coevaluation of {lean}`X` is {lean}`X.as` nested cups*: the basis morphism of the matching
joining the top points $`i` and $`2n - 1 - i`, where $`n` is {lean}`X.as`. -/
theorem coevaluation_eq_diagBasis (X : TLCat R δ) :
    η_ X X = diagBasis (of 0) (X ⊗ X)
      (PlanarMatching.cast (Nat.zero_add _).symm (PlanarMatching.nested X.as)) := by
  rw [← of_as X, ← linearize_obj_of, ← linearize_map_coevaluation, linearize_map,
    TLDiagCat.diagram_coevaluation, pow_zero, one_smul]
  -- What remains is the projection of the matching from the anonymous diagram, with the objects
  -- `of (𝟙_ TLDiagCat).as = of 0` and `(linearize R δ).obj (TLDiagCat.of X.as) = of X.as`.
  rfl

/-- *The evaluation of {lean}`X` is {lean}`X.as` nested caps*: the basis morphism of the matching
joining the bottom points $`i` and $`2n - 1 - i`, where $`n` is {lean}`X.as`. -/
theorem evaluation_eq_diagBasis (X : TLCat R δ) :
    ε_ X X = diagBasis (X ⊗ X) (of 0)
      (PlanarMatching.cast (Nat.add_zero _).symm (PlanarMatching.nested X.as)) := by
  rw [← of_as X, ← linearize_obj_of, ← linearize_map_evaluation, linearize_map,
    TLDiagCat.diagram_evaluation, pow_zero, one_smul]
  -- What remains is the projection of the matching from the anonymous diagram, with the objects
  -- `of (𝟙_ TLDiagCat).as = of 0` and `(linearize R δ).obj (TLDiagCat.of X.as) = of X.as`.
  rfl

/-- The coevaluation of the generating object {lean}`of 1` is the cup. -/
@[simp]
theorem coevaluation_one : η_ (of 1 : TLCat R δ) (of 1) = cup := by
  refine (linearize_map_coevaluation (TLDiagCat.of 1)).symm.trans ?_
  rw [TLDiagCat.coevaluation_one, linearize_map_cup]

/-- The evaluation of the generating object {lean}`of 1` is the cap. -/
@[simp]
theorem evaluation_one : ε_ (of 1 : TLCat R δ) (of 1) = cap := by
  refine (linearize_map_evaluation (TLDiagCat.of 1)).symm.trans ?_
  rw [TLDiagCat.evaluation_one, linearize_map_cap]

/-- *The circle value of the generating self-duality*: closing the strand of {lean}`of 1` is
{lean}`δ` times the identity of the monoidal unit. -/
@[reassoc]
theorem coevaluation_comp_evaluation_one :
    η_ (of 1 : TLCat R δ) (of 1) ≫ ε_ (of 1) (of 1) = δ • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [coevaluation_one, evaluation_one, cup_comp_cap]
  -- The monoidal unit of `TLCat R δ` is `of 0` by definition.
  rfl

/-- *The first zigzag identity for one strand*: a cup on the right of a strand followed by a cap
on the left is a straight strand. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_cup_comp_cap_whiskerRight :
    (of 1 : TLCat R δ) ◁ cup ≫ cap ▷ of 1 = 𝟙 (of 1) := by
  -- Normalizing the objects makes the structural isomorphisms transports along `rfl`.
  simpa only [associator_inv, rightUnitor_hom, leftUnitor_inv, coevaluation_one, evaluation_one,
    tensorObj_of, tensorUnit_eq, Nat.add_zero, Nat.zero_add, eqToHom_refl, Category.id_comp,
    Category.comp_id] using ExactPairing.coevaluation_evaluation (of 1 : TLCat R δ) (of 1)

/-- *The second zigzag identity for one strand*: a cup on the left of a strand followed by a cap
on the right is a straight strand. -/
@[reassoc (attr := simp)]
theorem cup_whiskerRight_comp_whiskerLeft_cap :
    cup ▷ (of 1 : TLCat R δ) ≫ of 1 ◁ cap = 𝟙 (of 1) := by
  -- Normalizing the objects makes the structural isomorphisms transports along `rfl`.
  simpa only [associator_hom, rightUnitor_inv, leftUnitor_hom, coevaluation_one, evaluation_one,
    tensorObj_of, tensorUnit_eq, Nat.add_zero, Nat.zero_add, eqToHom_refl, Category.id_comp,
    Category.comp_id] using ExactPairing.evaluation_coevaluation (of 1 : TLCat R δ) (of 1)

/-- *The linear Temperley–Lieb category is rigid*: every object is its own left and right
dual. -/
noncomputable instance instRigidCategory : RigidCategory (TLCat R δ) where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

/-- Every object is its own right dual. -/
@[simp]
theorem rightDual_eq (X : TLCat R δ) : Xᘁ = X := (rfl)

/-- Every object is its own left dual. -/
@[simp]
theorem leftDual_eq (X : TLCat R δ) : (ᘁX : TLCat R δ) = X := (rfl)

/-- The dual comparison for linearization is the identity: both right duals of
{lean}`(linearize R δ).obj X` are given by the same exact pairing. -/
theorem linearize_mapRightDualIso (X : TLDiagCat) :
    (linearize R δ).mapRightDualIso X = Iso.refl _ := by
  refine Iso.ext (ExactPairing.rightHom_ext (X := (linearize R δ).obj X)
    (Y := ((linearize R δ).obj X)ᘁ)
    ((Functor.mapRightDualIso_hom_whiskerRight_evaluation X).trans ?_))
  simp only [linearize_μ, linearize_η, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  -- `simp` cannot apply `Category.comp_id`: the composite passes through
  -- `(linearize R δ).obj (𝟙_ TLDiagCat)`, while the identity is that of `𝟙_ (TLCat R δ)`. These
  -- objects agree only after unfolding `linearize` on objects, which `exact` does.
  exact (Category.comp_id _).trans (linearize_map_evaluation X)

/-- The forward dual comparison for linearization is the identity. -/
@[simp]
theorem linearize_mapRightDualIso_hom (X : TLDiagCat) :
    ((linearize R δ).mapRightDualIso X).hom = 𝟙 ((linearize R δ).obj Xᘁ) := by
  rw [linearize_mapRightDualIso, Iso.refl_hom]

/-- The inverse dual comparison for linearization is the identity. -/
@[simp]
theorem linearize_mapRightDualIso_inv (X : TLDiagCat) :
    ((linearize R δ).mapRightDualIso X).inv = 𝟙 ((linearize R δ).obj X)ᘁ :=
  -- `Iso.refl_inv` gives the identity of the image of the dual, which is the dual of the image
  -- up to unfolding the rigid structure of `TLCat R δ`.
  congrArg Iso.inv (linearize_mapRightDualIso X)

/-- Linearization sends the right adjoint mate of a morphism of {name}`TLDiagCat` to the right
adjoint mate of its image. -/
@[simp]
theorem linearize_map_rightAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) :
    (linearize R δ).map (fᘁ) = ((linearize R δ).map f)ᘁ := by
  simpa only [linearize_mapRightDualIso_hom, linearize_mapRightDualIso_inv, Category.comp_id,
    Category.id_comp] using Functor.mapRightDualIso_hom_naturality (F := linearize R δ) f

/-- *Linearization sends self-dualities to self-dualities*: it sends the self-duality of an
object {lean}`X` of {name}`TLDiagCat` to the self-duality of its image, along the identity. -/
theorem linearize_sendsSelfDuality (X : TLDiagCat) :
    SendsSelfDuality (linearize R δ) ((linearize R δ).obj X) (Iso.refl _) where
  coevaluation := by
    simp only [linearize_ε, linearize_μ, linearize_map_coevaluation, Iso.refl_inv,
      id_tensorHom_id, Category.id_comp, Category.comp_id]
  evaluation := by
    simp only [linearize_η, linearize_μ, linearize_map_evaluation, Iso.refl_inv,
      id_tensorHom_id, Category.id_comp]
    -- As in `linearize_mapRightDualIso`, `simp` cannot apply `Category.comp_id`: the composite
    -- passes through `(linearize R δ).obj (𝟙_ TLDiagCat)`, while the identity is that of
    -- `𝟙_ (TLCat R δ)`. These agree only after unfolding `linearize` on objects.
    exact Category.comp_id _

end TLCat

end TauCeti
