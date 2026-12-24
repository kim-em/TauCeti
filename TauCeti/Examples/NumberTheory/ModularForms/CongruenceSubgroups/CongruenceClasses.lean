/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Principal

set_option doc.verso true

/-!
# Checks for congruence classes: $`H^1_{\operatorname{cong}}(\Gamma(3), \mathbb{F}_5) = 0`

Multiplication by $`6 \cdot 3 = 18` is injective on $`\mathbb{F}_5`, so every congruence class of
$`\Gamma(3)` with values in $`\mathbb{F}_5` is zero, both as a character and as a class in
$`H^1(\Gamma(3), \mathbb{F}_5)` for the trivial action. Ordinary $`H^1(\Gamma(3), \mathbb{F}_5)` is
not zero, since $`\Gamma(3)` is free of rank three; so at level $`3` with $`\mathbb{F}_5`
coefficients a kernel consisting of congruence classes is zero.
-/

public section

open CongruenceSubgroup

namespace TauCeti.Examples.CongruenceClasses

/-- Multiplication by $`6 \cdot 3 = 18` is injective on $`\mathbb{F}_5`. -/
theorem isSMulRegular_zmod_five : IsSMulRegular (ZMod 5) (6 * 3) := by
  unfold IsSMulRegular Function.Injective
  decide

/-- The congruence classes of $`\Gamma(3)` with values in $`\mathbb{F}_5` are zero. -/
theorem congruenceClasses_Gamma_three_zmod_five :
    congruenceClasses (Gamma 3) (ZMod 5) (ZMod 5) = ⊥ :=
  congruenceClasses_Gamma_eq_bot isSMulRegular_zmod_five

/-- $`H^1_{\operatorname{cong}}(\Gamma(3), \mathbb{F}_5) = 0` for the trivial action of $`\Gamma(3)`
on $`\mathbb{F}_5`. -/
theorem congruenceClassesH1_Gamma_three_zmod_five :
    congruenceClassesH1 (Gamma 3) (Rep.trivial (ZMod 5) (Gamma 3) (ZMod 5)) = ⊥ :=
  congruenceClassesH1_Gamma_eq_bot _ isSMulRegular_zmod_five

end TauCeti.Examples.CongruenceClasses
