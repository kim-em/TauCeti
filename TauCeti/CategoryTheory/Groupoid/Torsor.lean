/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Endomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms in a groupoid form a torsor under the vertex group

In any category the endomorphisms of $`Y` act on the morphisms $`X \longrightarrow Y` by
postcomposition, $`r \cdot f = f \gg r` (Mathlib's {name}`CategoryTheory.End.mulActionRight`). In a
groupoid this action is free and transitive: two morphisms $`f g : X \longrightarrow Y` differ by
the unique endomorphism $`f /_{s} g = g^{-1} \gg f` of $`Y`. So whenever $`X \longrightarrow Y` is
nonempty it is a torsor under the vertex group $`\operatorname{End} Y`
({forward}`CategoryTheory.End.torsorRight`).

For the fundamental groupoid of a space this says that the homotopy classes of paths from $`x` to
$`y` form a torsor under the fundamental group at $`y`. Applied to the fundamental groupoid of a
loop space, it says that the homotopy classes of null-homotopies of a contractible loop form a
torsor under the second homotopy group.
-/

public section

namespace CategoryTheory.End

variable {C : Type*} [Groupoid C] {X Y : C}

/-- The endomorphism of {lean}`Y` relating two morphisms $`f g : X \longrightarrow Y` of a groupoid:
$`f /_{s} g = g^{-1} \gg f`, so that {lean}`∀ f g : X ⟶ Y, (f /ₛ g) • g = f`. -/
instance sdivRight : SDiv (End Y) (X ⟶ Y) where
  sdiv f g := .of (Groupoid.inv g ≫ f)

@[simp]
theorem sdiv_asHom (f g : X ⟶ Y) : (f /ₛ g).asHom = inv g ≫ f :=
  congrArg (· ≫ f) (Groupoid.inv_eq_inv g)

/-- *Morphisms in a groupoid form a torsor under the vertex group.* If there is a morphism
$`X \longrightarrow Y`, then {lean}`End Y` acts freely and transitively on $`X \longrightarrow Y` by
postcomposition. -/
instance torsorRight [Nonempty (X ⟶ Y)] : Torsor (End Y) (X ⟶ Y) where
  sdiv_smul' f g := by simp [End.smul_right]
  smul_sdiv' r f := by ext; simp [End.smul_right]

end CategoryTheory.End
