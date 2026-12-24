/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.Nilpotent.Mass
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

set_option doc.verso true

/-!
# Masses of torsion modules in small length

The mass of the torsion modules of length $`1` over $`K[[t]]` is $`1 / (q - 1)`: the only such
module is $`K`, with automorphism group $`K^\times`. Summed over the $`\#X(\mathbb{F}_q)` rational
points of a curve $`X` this is the coefficient $`\#X(\mathbb{F}_q) / (q - 1)` of $`s` in the mass
series of torsion sheaves.

Over $`\mathbb{F}_2` the torsion modules of length $`2` are $`\mathbb{F}_2[[t]] / (t^2)`, with $`2`
automorphisms, and $`\mathbb{F}_2 \oplus \mathbb{F}_2`, with
$`|\operatorname{GL}_2(\mathbb{F}_2)| = 6` automorphisms, so their mass is $`1/2 + 1/6 = 2/3`. On
the projective line over $`\mathbb{F}_2` the three rational points thus contribute
$`3 \cdot 2/3 = 2` to the coefficient of $`s^2` in the mass series of torsion sheaves.
-/

public section

namespace TauCeti.NilpotentMassExamples

/-- In length one the mass is $`1 / (q - 1)`. -/
theorem nilpotentMass_fin_one (K : Type*) [Field K] [Finite K] :
    nilpotentMass K (Fin 1 → K) = ((Nat.card K : ℚ) - 1)⁻¹ := by
  rw [nilpotentMass_eq, Module.finrank_fin_fun, natCard_GL K, Fintype.card_fin]
  simp [Nat.cast_sub Nat.card_pos]

/-- Over $`\mathbb{F}_2` in length two the mass is $`2 / 3`. -/
theorem nilpotentMass_zmod_two_fin_two : nilpotentMass (ZMod 2) (Fin 2 → ZMod 2) = 2 / 3 := by
  rw [nilpotentMass_eq, Module.finrank_fin_fun,
    natCard_GL_fin_two_of_card_eq_two (Nat.card_zmod 2)]
  norm_num [Nat.card_zmod]

end TauCeti.NilpotentMassExamples
