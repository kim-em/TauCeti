/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.GroupTheory.Perm.AlternatingCharacter
public import TauCeti.RepresentationTheory.Induction.Inertia
public import TauCeti.RepresentationTheory.Induction.LinearCharacter
public import TauCeti.RepresentationTheory.Induction.Mackey.LinearCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Clifford theory along $`A_4 \triangleleft S_4`: the inertia group of a linear character

The alternating group is normal in the symmetric group, so Clifford theory applies to the pair
$`\operatorname{alternatingGroup}(\alpha) \triangleleft \operatorname{Perm}(\alpha)`, and the
first thing it asks for is the *inertia group* of a representation of the normal subgroup. This
file computes it for a linear character: for a _nontrivial_ monoid homomorphism $`\chi` from
{name}`alternatingGroup` $`\alpha` to the units $`k^\times`,

$`\operatorname{inertia}(\operatorname{FDRep.ofLinearCharacter}(\chi)) = \operatorname{alternatingGroup}(\alpha)`,

the smallest value Clifford theory allows, {name}`TauCeti.le_inertia` giving the other inclusion for
free. The computation is the group theory of
{module}`TauCeti.GroupTheory.Perm.AlternatingCharacter`: an odd permutation inverts every linear
character of the alternating group, so it moves a nontrivial one, and $`\chi` and $`\chi^{-1}` are
two distinct characters making up one conjugation orbit.

A minimal inertia group is exactly what the Mackey irreducibility criterion for an induced linear
character wants, so $`\operatorname{Ind}` of a nontrivial $`\chi` is irreducible; and induction from
a subgroup of index two doubles the dimension, so what it produces is a *two-dimensional irreducible
representation* of {forward_lean}`Equiv.Perm α`. That dimension count needs nothing new:
{name}`TauCeti.finrank_indFDRep_ofLinearCharacter` and {name}`alternatingGroup.index_eq_two` give it
in one step wherever it is wanted.

For {forward_lean}`Nat.card α = 4` this is the $`A_4 \triangleleft S_4` case, and it is not vacuous:
{name}`TauCeti.exists_monoidHom_alternatingGroup_ne_one` produces a nontrivial linear character of
$`A_4` from the identification of its commutator subgroup with the Klein four subgroup. The
{name (full := Lean.Parser.Command.example)}`example` closing the file records that case: over an
algebraically closed field of characteristic zero, $`S_4` has a two-dimensional irreducible
representation induced from $`A_4`.

That the nontrivial linear characters of $`A_4` are _exactly_ $`\chi` and $`\chi^{-1}`, and so form
a single $`S_4`-orbit rather than merely a pair inside one, is the character count
{name}`TauCeti.card_monoidHom_alternatingGroup` and its consequence
{name}`TauCeti.exists_comp_conjNormal_alternatingGroup_eq`, proved with the rest of the group theory
in {module}`TauCeti.GroupTheory.Perm.AlternatingCharacter`. One further fact about the pair
$`A_4 \triangleleft S_4` lies outside the scope of this file: that the three-dimensional irreducible
of $`A_4` is $`S_4`-fixed, the case of the Clifford correspondence complementary to the one treated
here.

## Main statements

* {forward}`TauCeti.inertia_ofLinearCharacter_alternatingGroup`: *the inertia group of a nontrivial
  linear character of the alternating group is the alternating group.*
* {forward}`TauCeti.simple_indFDRep_ofLinearCharacter_alternatingGroup`: *a nontrivial linear
  character of the alternating group induces irreducibly* to the symmetric group.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Chapter 8.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

section Inertia

variable {α k : Type u} [DecidableEq α] [Fintype α] [CommRing k]

/-- *The inertia group of a nontrivial linear character of the alternating group is the
alternating group itself*, the smallest value Clifford theory allows. This is the hypothesis the
Mackey irreducibility criterion for an induced linear character asks for. -/
theorem inertia_ofLinearCharacter_alternatingGroup {χ : alternatingGroup α →* kˣ} (hχ : χ ≠ 1) :
    inertia (FDRep.ofLinearCharacter (k := k) χ) = alternatingGroup α := by
  refine le_antisymm (fun g hg => ?_) (le_inertia _)
  by_contra hgnot
  rw [mem_inertia_iff, nonempty_iso_conjNormalFDRep_ofLinearCharacter_iff] at hg
  obtain ⟨x, hx⟩ :=
    χ.exists_map_conjNormal_alternatingGroup_ne hχ
      (s := g⁻¹) fun hmem => hgnot (by simpa using inv_mem hmem)
  exact hx (hg x)

end Inertia

section Irreducible

variable {α k : Type u} [DecidableEq α] [Fintype α] [Field k] [IsAlgClosed k] [CharZero k]

/-- *A nontrivial linear character of the alternating group induces irreducibly to the symmetric
group.* What it induces to is two-dimensional, by {name}`TauCeti.finrank_indFDRep_ofLinearCharacter`
and {name}`alternatingGroup.index_eq_two`, so this exhibits a two-dimensional irreducible
representation of the symmetric group. -/
theorem simple_indFDRep_ofLinearCharacter_alternatingGroup {χ : alternatingGroup α →* kˣ}
    (hχ : χ ≠ 1) : Simple (indFDRep (FDRep.ofLinearCharacter (k := k) χ)) :=
  (simple_indFDRep_ofLinearCharacter_iff χ).mpr fun _ hs =>
    χ.exists_map_conjNormal_alternatingGroup_ne hχ hs

/- The `A₄ ◁ S₄` case, recorded without claiming a name for it: over an algebraically closed field
of characteristic zero `A₄` has a nontrivial linear character, its inertia group in `S₄` is `A₄`,
and what it induces to is the two-dimensional irreducible representation of `S₄`. The conjuncts
are `inertia_ofLinearCharacter_alternatingGroup` and
`simple_indFDRep_ofLinearCharacter_alternatingGroup`, applied to a character supplied by
`exists_monoidHom_alternatingGroup_ne_one`, together with `finrank_indFDRep_ofLinearCharacter` and
`alternatingGroup.index_eq_two`. -/
example (hα : Nat.card α = 4) :
    ∃ χ : alternatingGroup α →* kˣ,
      inertia (FDRep.ofLinearCharacter (k := k) χ) = alternatingGroup α ∧
        Simple (indFDRep (FDRep.ofLinearCharacter (k := k) χ)) ∧
        Module.finrank k (indFDRep (FDRep.ofLinearCharacter (k := k) χ)) = 2 := by
  have hnt : Nontrivial α := by
    rw [← Finite.one_lt_card_iff_nontrivial, hα]
    norm_num
  have _ : NeZero ((Monoid.exponent (Group.Abelianization (alternatingGroup α)) : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ := exists_monoidHom_alternatingGroup_ne_one (α := α) k hα
  refine ⟨χ, inertia_ofLinearCharacter_alternatingGroup hχ,
    simple_indFDRep_ofLinearCharacter_alternatingGroup hχ, ?_⟩
  rw [finrank_indFDRep_ofLinearCharacter, alternatingGroup.index_eq_two]

end Irreducible

end TauCeti
