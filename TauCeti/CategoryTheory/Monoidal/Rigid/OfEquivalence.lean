/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Structure maps of duals pulled back along a monoidal equivalence

Mathlib's {name}`CategoryTheory.hasRightDualOfEquivalence` gives an object $`X` of $`C` a right dual
by pulling back the right dual of $`F(X)` along a monoidal equivalence $`F : C \to D`. Its
evaluation and coevaluation are defined as preimages under $`F`. This file records their images
under $`F`: the evaluation and coevaluation of $`(F(X), F(X)^{\vee})`, transported across the counit
of the equivalence and conjugated by the comparison maps of $`F`. The same holds for the left duals
of {name}`CategoryTheory.hasLeftDualOfEquivalence`.

These identities are how the structure maps of such a dual are computed. For instance, Mathlib makes
$`\operatorname{Action}(V, H)` left and right rigid this way, and its evaluations and coevaluations
are computed from them on underlying objects.

## Main results

* {forward}`CategoryTheory.map_evaluation_hasRightDualOfEquivalence`: the image under $`F` of the
  evaluation of the pulled-back right dual;
* {forward}`CategoryTheory.map_coevaluation_hasRightDualOfEquivalence`: the image under $`F` of the
  coevaluation of the pulled-back right dual;
* {forward}`CategoryTheory.map_evaluation_hasLeftDualOfEquivalence` and
  {forward}`CategoryTheory.map_coevaluation_hasLeftDualOfEquivalence`: the same for the pulled-back
  left dual.
-/

public section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G) [F.IsEquivalence]

/-- The evaluation of a right dual pulled back along a monoidal equivalence {lean}`F` is, by
definition, the preimage under {lean}`F` of the evaluation of the right dual of {lean}`F.obj X`
transported across the counit. -/
theorem map_evaluation_hasRightDualOfEquivalence (X : C) [HasRightDual (F.obj X)] :
    F.map (@ExactPairing.evaluation _ _ _ X _ (hasRightDualOfEquivalence adj X).exact) =
      δ F _ _ ≫ ((adj.toEquivalence.counitIso.app (F.obj X)ᘁ).hom ▷ F.obj X ≫
        ε_ (F.obj X) (F.obj X)ᘁ) ≫ ε F :=
  F.map_preimage _

/-- The coevaluation of a right dual pulled back along a monoidal equivalence {lean}`F` is, by
definition, the preimage under {lean}`F` of the coevaluation of the right dual of {lean}`F.obj X`
transported across the counit. -/
theorem map_coevaluation_hasRightDualOfEquivalence (X : C) [HasRightDual (F.obj X)] :
    F.map (@ExactPairing.coevaluation _ _ _ X _ (hasRightDualOfEquivalence adj X).exact) =
      η F ≫ (η_ (F.obj X) (F.obj X)ᘁ ≫
        F.obj X ◁ (adj.toEquivalence.counitIso.app (F.obj X)ᘁ).inv) ≫ μ F _ _ :=
  F.map_preimage _

/-- The evaluation of a left dual pulled back along a monoidal equivalence {lean}`F` is, by
definition, the preimage under {lean}`F` of the evaluation of the left dual of {lean}`F.obj X`
transported across the counit. -/
theorem map_evaluation_hasLeftDualOfEquivalence (X : C) [HasLeftDual (F.obj X)] :
    F.map (@ExactPairing.evaluation _ _ _ _ X (hasLeftDualOfEquivalence adj X).exact) =
      δ F _ _ ≫ (F.obj X ◁ (adj.toEquivalence.counitIso.app ᘁ(F.obj X)).hom ≫
        ε_ ᘁ(F.obj X) (F.obj X)) ≫ ε F :=
  F.map_preimage _

/-- The coevaluation of a left dual pulled back along a monoidal equivalence {lean}`F` is, by
definition, the preimage under {lean}`F` of the coevaluation of the left dual of {lean}`F.obj X`
transported across the counit. -/
theorem map_coevaluation_hasLeftDualOfEquivalence (X : C) [HasLeftDual (F.obj X)] :
    F.map (@ExactPairing.coevaluation _ _ _ _ X (hasLeftDualOfEquivalence adj X).exact) =
      η F ≫ (η_ ᘁ(F.obj X) (F.obj X) ≫
        (adj.toEquivalence.counitIso.app ᘁ(F.obj X)).inv ▷ F.obj X) ≫ μ F _ _ :=
  F.map_preimage _

end CategoryTheory
