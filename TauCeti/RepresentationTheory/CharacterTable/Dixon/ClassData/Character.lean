/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Fusion
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters at the class representatives

Characters over any commutative ring are class functions. Class data $`d` of type
{name}`TauCeti.ClassData` $`G` lists one representative $`\operatorname{rep}_d(i)` of every
conjugacy class. So two characters of $`G` agree as soon as they agree at the representatives
{name}`TauCeti.ClassData.rep` $`i` of $`d`: an identity of characters reduces to finitely many
checks, one per numbered class.

## Main results

* {forward}`TauCeti.ClassData.character_rep_index`: a character takes at each element its value at
  the representative of the class of that element.
* {forward}`TauCeti.ClassData.character_rep_fusion`: a restricted character takes at each
  representative of $`d_H` the value of the original character at the fused representative in
  $`d_G`.
* {forward}`TauCeti.ClassData.character_eq_of_rep`: two characters agreeing at the class
  representatives of $`d` are equal.
* {forward}`TauCeti.ClassData.finrank_intertwiningMap_of_character_rep`: in characteristic zero, the
  dimension of the space of intertwiners between two representations whose characters take
  integer values at the class representatives is the pairing of those values.
-/

public section

namespace TauCeti.ClassData

variable {k G V W : Type*}

section CommRing

variable [CommRing k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A character takes at each element {lean}`g` its value at the representative
{lean}`d.rep (d.index g)` of the class of {lean}`g`, since characters are class functions. -/
theorem character_rep_index [DecidableRel (IsConj : G → G → Prop)] (d : ClassData G)
    (ρ : Representation k G V) (g : G) :
    ρ.character (d.rep (d.index g)) = ρ.character g := by
  simpa only [ClassFunction.ofCharacter_apply] using
    ClassFunction.eq_of_isConj (ClassFunction.ofCharacter ρ) (d.isConj_rep_index g)

/-- *Character restriction along a fusion map*: the character of {lean}`ρ.comp φ` at the
{lean}`i`-th representative of {lean}`dH` equals the character of {lean}`ρ` at the fused
representative in {lean}`dG`. -/
theorem character_rep_fusion {H : Type*} [Group H] (dH : ClassData H) (dG : ClassData G)
    [DecidableRel (IsConj : G → G → Prop)] (φ : H →* G) (ρ : Representation k G V)
    (i : Fin dH.numClasses) :
    Representation.character (ρ.comp φ) (dH.rep i) =
      ρ.character (dG.rep (dH.fusion dG φ i)) :=
  (dG.character_rep_index ρ (φ (dH.rep i))).symm

/-- *Characters are determined at the class representatives* of class data {lean}`d`: characters are
class functions and every element is conjugate to some {name}`TauCeti.ClassData.rep` $`i` of $`d`.
-/
theorem character_eq_of_rep (d : ClassData G) {ρ : Representation k G V}
    {ρ' : Representation k G W} (h : ∀ i, ρ.character (d.rep i) = ρ'.character (d.rep i)) :
    ρ.character = ρ'.character := by
  classical
  funext g
  rw [← d.character_rep_index ρ, ← d.character_rep_index ρ', h]

end CommRing

variable [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- *Hom-dimensions from the characters at the class representatives*: in characteristic zero, if
the characters of {lean}`ρ` and {lean}`σ` take the integer values {lean}`a` and {lean}`b` at the
class representatives of {lean}`d`, the space of intertwiners from {lean}`ρ` to {lean}`σ` has
dimension {lean}`n` as soon as the pairing $`\sum_g b(g) a(g^{-1})` of these values over {lean}`G`
is $`|G| n`. -/
theorem finrank_intertwiningMap_of_character_rep [CharZero k] [Fintype G]
    [DecidableRel (IsConj : G → G → Prop)] [FiniteDimensional k V] [FiniteDimensional k W]
    (d : ClassData G) {ρ : Representation k G V} {σ : Representation k G W}
    (a b : Fin d.numClasses → ℤ) (n : ℕ) (hρ : ∀ j, ρ.character (d.rep j) = a j)
    (hσ : ∀ j, σ.character (d.rep j) = b j)
    (hab : ∑ g : G, b (d.index g) * a (d.index g⁻¹) = Fintype.card G * n) :
    Module.finrank k (ρ.IntertwiningMap σ) = n := by
  have hρ' (g : G) := (d.character_rep_index ρ g).symm.trans (hρ _)
  have hσ' (g : G) := (d.character_rep_index σ g).symm.trans (hσ _)
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero)
  apply Nat.cast_injective (R := k)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp_rw [hσ', hρ', ← Int.cast_mul]
  rw [← Int.cast_sum, hab, Nat.card_eq_fintype_card]
  push_cast
  rw [inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

end TauCeti.ClassData
