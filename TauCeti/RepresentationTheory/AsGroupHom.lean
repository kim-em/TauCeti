/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A representation as a homomorphism to the invertible endomorphisms

A representation $`\rho` of a group $`G` on a module $`V` over $`k` is also a group homomorphism
{name}`Representation.asGroupHom` from $`G` to the group $`\operatorname{End}_k(V)^\times` of
invertible endomorphisms of $`V`. This file collects basic facts about that homomorphism.

## Main results

* {forward}`Representation.asGroupHom_injective`: for a faithful representation the homomorphism to
  the invertible endomorphisms is injective.
-/

public section

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- A faithful representation of a group is injective as a homomorphism to the group of invertible
endomorphisms. -/
theorem asGroupHom_injective (hρ : Function.Injective ρ) : Function.Injective ρ.asGroupHom :=
  fun g h hgh ↦ hρ (by simpa only [asGroupHom_apply] using congrArg Units.val hgh)

end Representation
