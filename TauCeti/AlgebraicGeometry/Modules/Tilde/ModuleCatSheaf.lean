/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The sheaf of $`A`-modules associated with an $`A`-module

For a commutative ring $`A`, composing $`M \mapsto \widetilde{M}` with
{name}`AlgebraicGeometry.modulesSpecToSheaf`, which restricts the scalars of the sections of an
$`\mathcal{O}_{\operatorname{Spec} A}`-module along $`A \cong \Gamma(\operatorname{Spec} A, \top)`,
gives a functor from $`A`-modules to sheaves of $`A`-modules on the underlying space of
$`\operatorname{Spec} A`. This file shows that it is exact: after forgetting the module structures
it is the underlying abelian sheaf of the $`\mathcal{O}_{\operatorname{Spec} A}`-module
$`\widetilde{M}`, which is exact in $`M`
({name}`TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeFunctor`), and forgetting the module
structures of sheaves reflects finite limits and colimits.

## Main declarations

* {forward_lean}`TauCeti.AlgebraicGeometry.tildeSheafFunctor A`: the functor
  $`M \mapsto \widetilde{M}` from $`A`-modules to sheaves of $`A`-modules on
  $`\operatorname{Spec} A`.
* {forward}`TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeSheafFunctor`,
  {forward}`TauCeti.AlgebraicGeometry.preservesFiniteColimits_tildeSheafFunctor`: it is exact.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable (A : CommRingCat.{u})

/-- The functor $`M \mapsto \widetilde{M}` from {lean}`A`-modules to sheaves of {lean}`A`-modules on
the underlying topological space of {lean}`Spec A`. -/
abbrev tildeSheafFunctor : ModuleCat.{u} A ⥤ TopCat.Sheaf (ModuleCat.{u} A) (Spec A) :=
  tilde.functor A ⋙ modulesSpecToSheaf

/-- Forgetting the module structures of the sheaves of {lean}`A`-modules $`\widetilde{M}` gives the
underlying abelian sheaves of the $`\mathcal{O}_{\operatorname{Spec} A}`-modules $`\widetilde{M}`.
-/
private lemma tildeSheafFunctor_comp_sheafCompose_forget₂ :
    tildeSheafFunctor A ⋙ sheafCompose (Opens.grothendieckTopology (Spec A))
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat) =
      tilde.functor A ⋙ Scheme.Modules.toSheaf (Spec A) :=
  rfl

/-- The functor $`M \mapsto \widetilde{M}` to sheaves of {lean}`A`-modules preserves finite limits,
since it does after forgetting the module structures, which reflects finite limits. -/
instance preservesFiniteLimits_tildeSheafFunctor : PreservesFiniteLimits (tildeSheafFunctor A) :=
  have : PreservesFiniteLimits (tildeSheafFunctor A ⋙ sheafCompose
      (Opens.grothendieckTopology (Spec A)) (forget₂ (ModuleCat.{u} A) AddCommGrpCat)) := by
    rw [tildeSheafFunctor_comp_sheafCompose_forget₂]
    infer_instance
  preservesFiniteLimits_of_reflects_of_preserves _
    (sheafCompose (Opens.grothendieckTopology (Spec A)) (forget₂ (ModuleCat.{u} A) AddCommGrpCat))

/-- The functor $`M \mapsto \widetilde{M}` to sheaves of {lean}`A`-modules preserves finite
colimits, since it does after forgetting the module structures, which reflects finite colimits. -/
instance preservesFiniteColimits_tildeSheafFunctor :
    PreservesFiniteColimits (tildeSheafFunctor A) :=
  have : PreservesFiniteColimits (tildeSheafFunctor A ⋙ sheafCompose
      (Opens.grothendieckTopology (Spec A)) (forget₂ (ModuleCat.{u} A) AddCommGrpCat)) := by
    rw [tildeSheafFunctor_comp_sheafCompose_forget₂]
    infer_instance
  preservesFiniteColimits_of_reflects_of_preserves _
    (sheafCompose (Opens.grothendieckTopology (Spec A)) (forget₂ (ModuleCat.{u} A) AddCommGrpCat))

/-- The functor $`M \mapsto \widetilde{M}` to sheaves of {lean}`A`-modules is additive. -/
instance additive_tildeSheafFunctor : (tildeSheafFunctor A).Additive :=
  Functor.additive_of_preserves_binary_products _

end

end AlgebraicGeometry

end TauCeti
