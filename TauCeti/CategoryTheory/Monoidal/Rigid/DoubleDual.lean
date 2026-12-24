/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The double-dual map in a closed braided monoidal category

Let $`C` be a braided monoidal category and $`Y` an object for which both $`Y` and its internal dual
$`Y^v := (Y \longrightarrow_{[C]} 𝟙_C)` are closed. The _double-dual map_

```
Y ⟶ (Yᵛ ⟶[C] 𝟙_ C)
```

is the transpose of the braided evaluation
$`Y^v \otimes Y \longrightarrow Y \otimes Y^v \longrightarrow 𝟙_C`. For modules over a commutative
ring it is the evaluation map $`m \mapsto (\varphi \mapsto \varphi m)` into the double dual,
{name (scope := "Mathlib.LinearAlgebra.Dual.Defs")}`Module.Dual.eval` in Mathlib; for sheaves
of modules it is the map
$`\mathcal{E} \longrightarrow \mathcal{H}om(\mathcal{H}om(\mathcal{E}, \mathcal{O}), \mathcal{O})`.

The map is natural in $`Y`, satisfies the triangle identity
$`Y^v \longrightarrow Y^{vvv} \longrightarrow Y^v` in a symmetric monoidal category, commutes with
braided monoidal functors up to their internal Hom comparisons, and it is an isomorphism whenever
$`Y` has a left or a right dual. So in a closed symmetric monoidal category such as
$`\operatorname{QCoh}(X)` or modules over a commutative ring, every dualizable object is canonically
isomorphic to its double dual, with the duals computed by internal homs into the unit. The
{name}`CategoryTheory.IsIso` instances are found by instance search, so
$`\operatorname{asIso}(\operatorname{doubleDualMap}(Y))` is available for any object with a
{name}`CategoryTheory.HasLeftDual` or {name}`CategoryTheory.HasRightDual` instance, for example a
finite projective module.

## Main declarations

* {forward}`TauCeti.doubleDualMap`: the canonical map
  $`Y \longrightarrow ((Y \longrightarrow[C] 𝟙_C) \longrightarrow[C] 𝟙_C)`, characterized by
  {forward}`TauCeti.whiskerLeft_doubleDualMap_comp_ev`;
* {forward}`TauCeti.doubleDualMap_comp_whiskerRight_comp_ev`: evaluating the double dual at a global
  section $`t` of the dual is the morphism $`Y \longrightarrow 𝟙_C` of $`t`;
* {forward}`TauCeti.doubleDualMap_naturality`: its naturality in $`Y`;
* {forward}`CategoryTheory.Functor.map_doubleDualMap_comp_ihomComparison_app`: a braided monoidal
  functor carries the double-dual map of $`Y` to that of its image, up to the comparisons of duals;
* {forward}`TauCeti.isIso_doubleDualMap_of_iso`: invertibility of the double-dual map transports
  along isomorphisms;
* {forward}`TauCeti.doubleDualMap_comp_pre_doubleDualMap`: in a symmetric monoidal category, the
  triangle identity relating the double-dual maps of $`Y` and of $`Y^v`;
* {forward}`TauCeti.doubleDualMap_comp_pre_ihomUnitIso_inv_app`: its form for a chosen left dual
  $`D`, the transpose of the braided pairing $`D \otimes Y \longrightarrow 𝟙_C`;
* {forward}`TauCeti.isIso_doubleDualMap_of_exactPairing`, {forward}`TauCeti.isIso_doubleDualMap` and
  {forward}`TauCeti.isIso_doubleDualMap_of_hasRightDual`: it is an isomorphism for an object with a
  left or a right dual;
* {forward}`TauCeti.isIso_doubleDualMap_ihomUnit`: in a symmetric monoidal category, if the
  double-dual map of $`Y` is an isomorphism, so is that of $`Y^v`.

## References

* {cite "doldpuppe1980"}[A. Dold and D. Puppe, _Duality, trace, and transfer_], §1
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C]

section Map

variable (Y : C) [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)]

/-- The canonical map $`Y \longrightarrow ((Y \longrightarrow[C] 𝟙_C) \longrightarrow[C] 𝟙_C)` from
an object to its double dual: the transpose of the evaluation
$`(Y \longrightarrow[C] 𝟙_C) \otimes Y \longrightarrow Y \otimes (Y \longrightarrow[C] 𝟙_C) \longrightarrow 𝟙_C`,
braided so that the dual acts on the left. -/
def doubleDualMap : Y ⟶ ((Y ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) :=
  curry ((β_ (Y ⟶[C] 𝟙_ C) Y).hom ≫ (ihom.ev Y).app (𝟙_ C))

/-- Evaluation characterizes the double-dual map: evaluating the double dual of $`y` at $`\varphi`
is evaluating $`\varphi` at $`y`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_doubleDualMap_comp_ev :
    (Y ⟶[C] 𝟙_ C) ◁ doubleDualMap Y ≫ (ihom.ev (Y ⟶[C] 𝟙_ C)).app (𝟙_ C) =
      (β_ (Y ⟶[C] 𝟙_ C) Y).hom ≫ (ihom.ev Y).app (𝟙_ C) :=
  whiskerLeft_curry_ihom_ev_app _ _ _

/-- Uncurrying the double-dual map gives the braided evaluation. -/
@[simp]
theorem uncurry_doubleDualMap :
    uncurry (doubleDualMap Y) = (β_ (Y ⟶[C] 𝟙_ C) Y).hom ≫ (ihom.ev Y).app (𝟙_ C) :=
  uncurry_curry _

/-- Evaluating the double dual at a global section
$`t : 𝟙_C \longrightarrow (Y \longrightarrow[C] 𝟙_C)` of the dual is the morphism
{lean}`uncurry' t : Y ⟶ 𝟙_ C` that {lean}`t` names: $`y \mapsto t(y)`. -/
theorem doubleDualMap_comp_whiskerRight_comp_ev (t : 𝟙_ C ⟶ (Y ⟶[C] 𝟙_ C)) :
    doubleDualMap Y ≫ (λ_ _).inv ≫ t ▷ _ ≫ (ihom.ev (Y ⟶[C] 𝟙_ C)).app (𝟙_ C) = uncurry' t := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whiskerLeft_doubleDualMap_comp_ev,
    braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc, uncurry', uncurry_eq]

end Map

/-- The double-dual map is natural: for $`f : Y \longrightarrow Y'`, following {lean}`f` by the
double-dual map of {lean}`Y'` is the double-dual map of {lean}`Y` followed by the double transpose
of {lean}`f`, obtained by precomposing twice. -/
theorem doubleDualMap_naturality {Y Y' : C} [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)] [Closed Y']
    [Closed (Y' ⟶[C] 𝟙_ C)] (f : Y ⟶ Y') :
    f ≫ doubleDualMap Y' =
      doubleDualMap Y ≫ (pre ((pre f).app (𝟙_ C))).app (𝟙_ C) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_doubleDualMap, uncurry_doubleDualMap,
    braiding_naturality_right_assoc, braiding_naturality_left_assoc, id_tensor_pre_app_comp_ev]

/-- Invertibility of the double-dual map transports along isomorphisms: by naturality, the
double-dual map of {lean}`Y'` is that of {lean}`Y` conjugated by {lean}`e` and its double transpose.
-/
theorem isIso_doubleDualMap_of_iso {Y Y' : C} [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)] [Closed Y']
    [Closed (Y' ⟶[C] 𝟙_ C)] (e : Y ≅ Y') [IsIso (doubleDualMap Y)] :
    IsIso (doubleDualMap Y') := by
  have h : doubleDualMap Y' =
      e.inv ≫ doubleDualMap Y ≫ (pre ((pre e.hom).app (𝟙_ C))).app (𝟙_ C) := by
    rw [← doubleDualMap_naturality, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- *The double-dual map under a braided monoidal functor.* For a braided monoidal functor
{lean}`F`, the image of the double-dual map of {lean}`Y`, followed by the comparison
$`F Y^{vv} \longrightarrow (F Y^v)^v` of duals, is the double-dual map of {lean}`F.obj Y` followed
by the dual of the comparison $`F Y^v \longrightarrow (F Y)^v`. The comparison of duals is the
internal Hom comparison {name}`Functor.ihomComparison` at the unit, followed by the unit comparison
$`F (𝟙_C) \longrightarrow 𝟙_D`. -/
@[reassoc]
theorem _root_.CategoryTheory.Functor.map_doubleDualMap_comp_ihomComparison_app {D : Type*}
    [Category D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] (Y : C)
    [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)] [Closed (F.obj Y)] [Closed (F.obj (Y ⟶[C] 𝟙_ C))]
    [Closed (F.obj Y ⟶[D] 𝟙_ D)] :
    F.map (doubleDualMap Y) ≫ (F.ihomComparison (Y ⟶[C] 𝟙_ C)).app (𝟙_ C) ≫
        (ihom (F.obj (Y ⟶[C] 𝟙_ C))).map (Functor.OplaxMonoidal.η F) =
      doubleDualMap (F.obj Y) ≫ (pre (B := F.obj (Y ⟶[C] 𝟙_ C))
        ((F.ihomComparison Y).app (𝟙_ C) ≫ (ihom (F.obj Y)).map (Functor.OplaxMonoidal.η F))).app
          (𝟙_ D) := by
  -- both sides evaluate `φ ⊗ y` to `F (φ y)`: compare the uncurried forms
  apply uncurry_injective
  rw [uncurry_eq, uncurry_eq, MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
    whiskerLeft_doubleDualMap_comp_ev, F.map_comp_assoc, Functor.LaxBraided.braided_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev, whisker_exchange_assoc,
    whiskerLeft_doubleDualMap_comp_ev, braiding_naturality_left_assoc,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev]

section IsIso

variable {Y : C} [Closed Y] [Closed (Y ⟶[C] 𝟙_ C)]

/-- For a left dual {lean}`D` of {lean}`Y`, identifying $`(Y \longrightarrow[C] 𝟙_C)` with {lean}`D`
through {name}`TauCeti.ihomUnitIso` turns the double-dual map into the transpose of the braided
pairing $`D \otimes Y \longrightarrow Y \otimes D \longrightarrow 𝟙_C`. -/
theorem doubleDualMap_comp_pre_ihomUnitIso_inv_app (D : C) [ExactPairing D Y] [Closed D] :
    doubleDualMap Y ≫ (pre (ihomUnitIso D Y).inv).app (𝟙_ C) =
      curry ((β_ D Y).hom ≫ ε_ D Y) := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_doubleDualMap, uncurry_curry, braiding_naturality_left_assoc,
    whiskerLeft_ihomUnitIso_inv_comp_ev]

/-- The double-dual map of an object with a left dual {lean}`D` is an isomorphism: {lean}`Y` is a
left dual of $`(Y \longrightarrow[C] 𝟙_C)`, and the double-dual map is the inverse of the comparison
{name}`TauCeti.ihomUnitIso` for that pairing. -/
theorem isIso_doubleDualMap_of_exactPairing (D : C) [ExactPairing D Y] :
    IsIso (doubleDualMap Y) := by
  -- `(Y ⟶[C] 𝟙_ C)` is a left dual of `Y` with the internal-hom evaluation; swap it.
  let := exactPairingIhomUnit D Y
  let := exactPairing_swap (Y ⟶[C] 𝟙_ C) Y
  have h : doubleDualMap Y = (ihomUnitIso Y (Y ⟶[C] 𝟙_ C)).inv := by
    rw [ihomUnitIso_inv, doubleDualMap]
    congr 1
    -- By definition of `exactPairing_swap`, the evaluation of the swapped pairing is the
    -- braiding followed by the evaluation of `exactPairingIhomUnit D Y`, which is the
    -- internal-hom evaluation.
    exact congrArg ((β_ (Y ⟶[C] 𝟙_ C) Y).hom ≫ ·) (exactPairingIhomUnit_evaluation D Y).symm
  rw [h]
  infer_instance

/-- The double-dual map of an object with a left dual is an isomorphism. -/
instance isIso_doubleDualMap [HasLeftDual Y] : IsIso (doubleDualMap Y) :=
  isIso_doubleDualMap_of_exactPairing (ᘁY)

/-- The double-dual map of an object with a right dual is an isomorphism. -/
instance isIso_doubleDualMap_of_hasRightDual [HasRightDual Y] : IsIso (doubleDualMap Y) :=
  letI : HasLeftDual Y := hasLeftDualOfHasRightDual
  isIso_doubleDualMap

end IsIso

end Braided

/-- *Triangle identity of dualization.* In a symmetric monoidal category, the double-dual map of the
dual $`Y^v` followed by the dual of the double-dual map of {lean}`Y` is the identity of $`Y^v`. -/
@[reassoc (attr := simp)]
theorem doubleDualMap_comp_pre_doubleDualMap [SymmetricCategory C] (Y : C) [Closed Y]
    [Closed (Y ⟶[C] 𝟙_ C)] [Closed ((Y ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)] :
    doubleDualMap (Y ⟶[C] 𝟙_ C) ≫ (pre (doubleDualMap Y)).app (𝟙_ C) = 𝟙 _ := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_doubleDualMap, braiding_naturality_left_assoc,
    whiskerLeft_doubleDualMap_comp_ev, SymmetricCategory.symmetry_assoc, uncurry_id_eq_ev]

/-- In a symmetric monoidal category, if the double-dual map of {lean}`Y` is an isomorphism then so
is that of its dual $`Y^v`: by the triangle identity it is the inverse of the dual of the
double-dual map of {lean}`Y`. -/
instance isIso_doubleDualMap_ihomUnit [SymmetricCategory C] (Y : C) [Closed Y]
    [Closed (Y ⟶[C] 𝟙_ C)] [Closed ((Y ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)] [IsIso (doubleDualMap Y)] :
    IsIso (doubleDualMap (Y ⟶[C] 𝟙_ C)) := by
  have h : doubleDualMap (Y ⟶[C] 𝟙_ C) = inv ((pre (doubleDualMap Y)).app (𝟙_ C)) := by
    rw [← cancel_mono ((pre (doubleDualMap Y)).app (𝟙_ C)), doubleDualMap_comp_pre_doubleDualMap,
      IsIso.inv_hom_id]
  rw [h]
  infer_instance

end TauCeti
