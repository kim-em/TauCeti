/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.Automorphism.Outer.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: the outer action on $`\operatorname{Rep}(F_2, S_3)` lifts to
$`\operatorname{Hom}(F_2, S_3)` as an action on sets

For the free group $`F_2` on two generators and {forward_lean}`S₃ = Equiv.Perm (Fin 3)`, the based
action of $`\operatorname{MulAut}(F_2)` on $`\operatorname{Hom}(F_2, S_3)` does not descend to
$`\operatorname{OuterAut}(F_2)`
({name (scope := "TauCeti.GroupTheory.Automorphism.NonDescent.Examples")}`TauCeti.not_exists_outerAut_hom_perm_freeGroupSymThree`).
Nevertheless the action of $`\operatorname{OuterAut}(F_2)` on the $`11` classes of
$`\operatorname{Rep}(F_2, S_3)`
({name (scope := "TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple.Examples")}`TauCeti.FreeGroup.card_conjugacyClass_freeGroup_fin_two_perm_fin_three`)
lifts to an action on the $`36` points of $`\operatorname{Hom}(F_2, S_3)`
({name (scope := "TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple.Examples")}`TauCeti.FreeGroup.card_monoidHom_freeGroup_fin_two_perm_fin_three`)
making the quotient map equivariant
({name}`MonoidHom.ConjugacyClass.exists_hom_perm_lift_of_hom_outerAut`): a lift of the action on
sets always exists, and what fails is only that the based action is such a lift.

## Main results

* {forward}`TauCeti.Examples.OuterAutLift.exists_outerAut_hom_perm_lift`: the action of
  $`\operatorname{OuterAut}(F_2)` on $`\operatorname{Rep}(F_2, S_3)` lifts to
  $`\operatorname{Hom}(F_2, S_3)`.
-/

public section

namespace TauCeti.Examples.OuterAutLift

/-- *The outer action on $`\operatorname{Rep}(F_2, S_3)` lifts to $`\operatorname{Hom}(F_2, S_3)`*
as an action on sets, although the based action does not descend
({name (scope := "TauCeti.GroupTheory.Automorphism.NonDescent.Examples")}`TauCeti.not_exists_outerAut_hom_perm_freeGroupSymThree`).
-/
theorem exists_outerAut_hom_perm_lift :
    ∃ a : OuterAut (FreeGroup (Fin 2)) →* Equiv.Perm (FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)),
      ∀ φ ρ, (a φ ρ).conjugacyClass = φ • ρ.conjugacyClass :=
  MonoidHom.ConjugacyClass.exists_hom_perm_lift_of_hom_outerAut (MonoidHom.id _)

end TauCeti.Examples.OuterAutLift
