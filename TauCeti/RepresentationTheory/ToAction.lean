/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.RepresentationTheory.Basic

set_option doc.verso true

/-!
# The $`G`-set underlying a representation

A representation $`\rho` of a monoid $`G` on a $`\Lambda`-module $`M` makes $`M` a $`G`-set, with
$`g` acting by $`\rho g`. This is {forward}`Representation.toAction` of $`\rho`, an object of
{name}`Action` over $`\mathrm{Type}\ u` and $`G`.

## Main definitions

* {forward}`Representation.toAction` of $`\rho`: the $`G`-set underlying a representation.
-/

public section

open CategoryTheory

universe u

namespace Representation

variable {G : Type u} [Monoid G] {Λ : Type*} [CommSemiring Λ] {M : Type u} [AddCommMonoid M]
  [Module Λ M] (ρ : Representation Λ G M)

/-- The {lean}`G`-set underlying a representation {lean}`ρ` of {lean}`G`: $`g` acts on {lean}`M` by
$`\rho g`. -/
@[expose]
def toAction : Action (Type u) G :=
  letI := MulAction.compHom M ρ
  Action.ofMulAction G M

/-- The underlying type of {lean}`ρ.toAction` is the module of {lean}`ρ`. -/
theorem toAction_V : ρ.toAction.V = M :=
  (rfl)

/-- In {lean}`ρ.toAction`, {lean}`g` acts by {lean}`ρ g`. -/
@[simp]
theorem toAction_ρ_apply (g : G) (m : ρ.toAction.V) : ρ.toAction.ρ g m = ρ g m :=
  (rfl)

end Representation
