/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.AlgebraicGeometry.Sites.Proetale.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# The étale to pro-étale comparison on {name}`AlgebraicGeometry.Scheme.toProEt` and on the constant
sheaf $`\mathbb{Z}/n`

Two checks on the morphism of sites $`\nu : X_{\text{proét}} \to X_{\text{ét}}` of a scheme $`X`:

* The inclusion {forward_lean}`AlgebraicGeometry.Scheme.toProEt X` sends an étale $`X`-scheme
  $`V \to X` to the same morphism, now regarded as weakly étale.
* The étale to pro-étale comparison for abelian groups sends the constant étale sheaf
  $`\mathbb{Z}/n` (in universe $`u`) to the constant pro-étale sheaf $`\mathbb{Z}/n` in universe
  $`u + 1`, and so does the comparison for modules over $`\mathbb{Z}/n`
  ({name}`AlgebraicGeometry.Scheme.proetaleComparison`), with $`\mathbb{Z}/n` regarded as a module
  over itself.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace TauCeti.Examples.ProetaleConstantSheaf

variable (X : Scheme.{u})

/-- `toProEt X` sends an étale `V → X` to the same `X`-scheme `V`. -/
example (V : X.Etale) : ((toProEt X).obj V).left = V.left := rfl

/-- `toProEt X` sends an étale `V → X` to the same structure morphism `V → X`. -/
example (V : X.Etale) : ((toProEt X).obj V).hom = V.hom := rfl

/-- *The comparison sends $`\mathbb{Z}/n` to $`\mathbb{Z}/n`.* The étale to pro-étale comparison for
abelian groups sends the constant étale sheaf with value $`\mathbb{Z}/n` to the constant pro-étale
sheaf with value $`\mathbb{Z}/n`, lifted to universe $`u + 1`. -/
noncomputable def proetaleComparisonZModIso (n : ℕ) :
    (proetaleComparisonAddCommGrp X).obj
        ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj
          (.of (ULift.{u} (ZMod n)))) ≅
      (constantSheaf (ProEt.topology X) AddCommGrpCat.{u + 1}).obj
        (.of (ULift.{u + 1} (ZMod n))) :=
  proetaleComparisonAddCommGrpConstantSheafIso X _ ≪≫
    (constantSheaf _ _).mapIso
      (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)).toAddCommGrpIso

/-- *The module comparison sends $`\mathbb{Z}/n` to $`\mathbb{Z}/n`.* The étale to pro-étale
comparison for modules over $`\mathbb{Z}/n` (lifted to universe $`u`) sends the constant étale sheaf
with value $`\mathbb{Z}/n` to the constant pro-étale sheaf with value $`\mathbb{Z}/n`, lifted to
universe $`u + 1`. -/
noncomputable def proetaleComparisonZModModuleIso (n : ℕ) :
    (proetaleComparison X (ULift.{u} (ZMod n))).obj
        ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} (ULift.{u} (ZMod n)))).obj
          (.of _ (ULift.{u} (ZMod n)))) ≅
      (constantSheaf (ProEt.topology X) (ModuleCat.{u + 1} (ULift.{u} (ZMod n)))).obj
        (.of _ (ULift.{u + 1} (ULift.{u} (ZMod n)))) :=
  proetaleComparisonConstantSheafIso X _ _

end TauCeti.Examples.ProetaleConstantSheaf
