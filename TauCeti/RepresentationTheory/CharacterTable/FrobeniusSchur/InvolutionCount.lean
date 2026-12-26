/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.SquareRoot
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Trichotomy
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius-Schur involution count

Let $`G` be a finite group and $`k` an algebraically closed field in which $`|G|` is invertible.
Counting the square roots of a group element,

$`\theta(x) = \#\{g \in G : g^2 = x\}`,

produces a class function: conjugation carries the square roots of $`x` bijectively onto those of
$`h x h^{-1}` ({module}`TauCeti.Algebra.Group.SquareRoot`). Expanding $`\theta` in the basis of
irreducible characters therefore makes sense, and this file computes the expansion. The coefficient
of an irreducible character $`\chi` is the pairing $`\langle\chi, \theta\rangle`, and that pairing
telescopes: summing $`\chi(x) \theta(x^{-1})` over $`x` groups the group elements by the value of
$`g \mapsto (g^2)^{-1}`, so the sum collapses to $`\sum_g \chi(g^{-2}) = \sum_g \chi(g^2)`, which is
$`|G|` times the *Frobenius-Schur indicator* $`\nu_2(\chi)`. Hence

$`\#\{g \in G : g^2 = x\} = \sum_\chi \nu_2(\chi) \chi(x)`,

the sum of the irreducible characters weighted by their indicators. At $`x = 1` the left side counts
the solutions of $`g^2 = 1` — the involutions of $`G` together with the identity — and the right
side becomes $`\sum_{\chi} \nu_2(\chi) \chi(1)`, weighted by the *degrees*; it is not the raw sum
$`\sum_{\chi} \nu_2(\chi)`, which in characteristic zero is the number of orthogonal irreducibles
minus the number of symplectic ones.

Only one input is genuinely about the indicator, namely that the pairing of a character against
$`\theta` _is_ $`\nu_2`
({forward}`TauCeti.ClassFunction.characterPairing_ofCharacter_squareRootCount_eq_frobeniusSchurIndicator`);
everything else is the expansion of a class function in the basis of irreducible characters, which
{module}`TauCeti.RepresentationTheory.CharacterTable.Completeness` supplies. The identity holds over
every algebraically closed field in which $`|G|` is invertible, characteristic zero included but not
required: nothing here uses the trichotomy, so the values $`\nu_2` takes are irrelevant to the
count.

## Main statements

* {forward}`TauCeti.ClassFunction.squareRootCount`: the class function
  $`x \mapsto \#\{g \in G : g^2 = x\}`.
* {forward}`TauCeti.ClassFunction.characterPairing_ofCharacter_squareRootCount_eq_frobeniusSchurIndicator`:
  *pairing a character against the square-root count returns the Frobenius-Schur indicator*, for an
  arbitrary representation; for an irreducible one the pairing is moreover the coefficient of its
  character in the expansion of the square-root count.
* {forward}`TauCeti.ClassFunction.card_squareRoot_eq_sum_frobeniusSchurIndicator`: *the
  involution-counting formula* $`\#\{g : g^2 = x\} = \sum_\chi \nu_2(\chi) \chi(x)`, over a complete
  family of irreducibles.
* {forward}`TauCeti.frobeniusSchurIndicatorRow`: the indicator of the $`i`-th row of
  {name}`TauCeti.characterTable`, and
  {forward}`TauCeti.frobeniusSchurIndicatorRow_eq_inv_mul_sum_characterTable` reading it off the
  table; the trivial row has indicator $`1`
  ({forward}`TauCeti.frobeniusSchurIndicatorRow_eq_one_of_irreducibleCharacter_eq_one`).
* {forward}`TauCeti.card_squareRoot_eq_sum_frobeniusSchurIndicatorRow_mul_characterTable`: the same
  formula read off the rows of {name}`TauCeti.characterTable`, and
  {forward}`TauCeti.card_squareRoot_one_eq_sum_frobeniusSchurIndicatorRow_mul_characterDegree` its
  value at $`x = 1`, weighted by the degrees.

## Implementation notes

{name}`Nat.card` is used for the count, so no {forward_lean}`DecidableEq G` is needed to state the
results; the {name}`Finset.filter`s that the proofs run through are introduced classically and
inside the proofs. {forward}`TauCeti.ClassFunction.squareRootCount` is therefore defined for an
arbitrary group, at the price of {name}`Nat.card`'s junk value: on a group with an element having
infinitely many square roots it returns $`0` there. The pairing and counting formulas assume
{forward_lean}`Fintype G`, where no such degeneracy arises; only the evaluation lemma
{forward}`TauCeti.ClassFunction.squareRootCount_apply`, which merely reads off the {name}`Nat.card`,
holds for an arbitrary group.

The field is taken in {lean}`Type` rather than an arbitrary universe, matching
{name}`TauCeti.Representation.frobeniusSchurIndicator` in the sibling module
{module}`TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic`.

## References

See I. M. Isaacs, _Character Theory of Finite Groups_ (1976), Corollary 4.6, or J.-P. Serre,
_Linear Representations of Finite Groups_, GTM 42 (1977), §13.2, Proposition 39.
-/

public section

namespace TauCeti

universe v w

namespace ClassFunction

/-! ### The square-root counting class function -/

section Count

variable (k : Type) (G : Type v) [Semiring k] [Group G]

/-- *The square-root counting class function* $`x \mapsto \#\{g \in G : g^2 = x\}`, with values in
{lean}`k`. It is a class function by {name}`TauCeti.card_squareRoot_conj`.

The count is a {name}`Nat.card`, so on a group with an element having infinitely many square roots
the value there is {name}`Nat.card`'s junk value $`0` rather than a count; the pairing and counting
formulas below assume {lean}`Fintype G`. -/
noncomputable def squareRootCount : ClassFunction k G :=
  ⟨fun x => (Nat.card {g : G // g * g = x} : k),
    mem_iff.mpr fun x h => by rw [card_squareRoot_conj]⟩

variable {k G}

/-- The square-root counting class function evaluates to {lean}`Nat.card {g // g * g = x}`: the
number of square roots of {lean}`x` when there are finitely many, and {name}`Nat.card`'s junk value
$`0` otherwise. No finiteness of {lean}`G` is needed. -/
@[simp]
theorem squareRootCount_apply (x : G) :
    (squareRootCount k G).val x = (Nat.card {g : G // g * g = x} : k) :=
  (rfl)

end Count

/-! ### The indicator as a pairing coefficient -/

section Pairing

variable {k : Type} {G : Type v} [Field k] [Group G] [Fintype G]

/-- *Pairing the character of {lean}`ρ` against the square-root count returns the Frobenius-Schur
indicator* $`\nu_2(\rho) = |G|^{-1} \sum_g \chi(g^2)`.

This is the only input to the involution-counting formula below that is about the indicator; the
rest is the expansion of a class function in the basis of irreducible characters. The equality needs
no irreducibility or finite-dimensionality of {lean}`ρ`; it is only for irreducible {lean}`ρ` that
the pairing is in addition the coefficient of {lean}`ρ`'s character in that expansion. -/
theorem characterPairing_ofCharacter_squareRootCount_eq_frobeniusSchurIndicator
    {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    characterPairing (ofCharacter ρ) (squareRootCount k G) =
      Representation.frobeniusSchurIndicator ρ := by
  classical
  have hcard : ∀ x : G, Nat.card {g : G // g * g = x⁻¹} =
      ({g ∈ Finset.univ | (g * g)⁻¹ = x} : Finset G).card := by
    intro x
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card
      (Finset.filter_congr fun g _ => (inv_eq_iff_eq_inv (a := g * g) (b := x)).symm)
  rw [characterPairing_apply, Representation.frobeniusSchurIndicator_def]
  refine congrArg _ ?_
  calc ∑ x : G, (ofCharacter ρ).val x * (squareRootCount k G).val x⁻¹
      = ∑ x : G, ∑ _g ∈ {g ∈ Finset.univ | (g * g)⁻¹ = x}, ρ.character x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ofCharacter_apply, squareRootCount_apply, hcard x, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    _ = ∑ g : G, ρ.character ((g * g)⁻¹) :=
        Finset.sum_fiberwise' Finset.univ (fun g : G => (g * g)⁻¹) fun x => ρ.character x
    _ = ∑ g : G, ρ.character (g ^ 2) := by
        refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
        rw [Equiv.inv_apply, sq, ← mul_inv_rev]

end Pairing

/-! ### The involution-counting formula -/

section Formula

variable {k : Type} {G : Type v} [Field k] [Group G] [Fintype G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)] {ι : Type*} [Fintype ι] {V : ι → Type w}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- *The involution-counting formula* $`\#\{g : g^2 = x\} = \sum_\chi \nu_2(\chi) \chi(x)`, summed
over a complete family of pairwise inequivalent irreducible representations: the square-root count
is the class function whose coordinates in the basis of irreducible characters are the
Frobenius-Schur indicators. -/
theorem card_squareRoot_eq_sum_frobeniusSchurIndicator (x : G) :
    (Nat.card {g : G // g * g = x} : k) =
      ∑ i, Representation.frobeniusSchurIndicator (ρ i) * (ρ i).character x := by
  have hexp := apply_eq_sum_characterPairing_mul_character ρ hind hcard (squareRootCount k G) x
  rw [squareRootCount_apply] at hexp
  refine hexp.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [characterPairing_ofCharacter_squareRootCount_eq_frobeniusSchurIndicator]

end Formula

end ClassFunction

/-! ### The formula on the character table -/

section Table

variable (k : Type) (G : Type v) [Field k] [Group G] [Fintype G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)]

variable {G} in
/-- *The Frobenius-Schur indicator of the {lean}`i`-th row of the character table*: the indicator of
a representation affording the {lean}`i`-th irreducible character. -/
noncomputable def frobeniusSchurIndicatorRow (i : Fin (Nat.card (ConjClasses G))) : k :=
  Representation.frobeniusSchurIndicator (irreducibleRepresentation k i)

variable {G} in
/-- The defining equation of the row indicator. The definition is not {attr}`@[expose]`d, so this is
how it unfolds outside this file. -/
theorem frobeniusSchurIndicatorRow_def (i : Fin (Nat.card (ConjClasses G))) :
    frobeniusSchurIndicatorRow k i =
      Representation.frobeniusSchurIndicator (irreducibleRepresentation k i) :=
  (rfl)

variable {G} in
/-- *The row indicator is an average of the row over the squares*:
$`\nu_2 = |G|^{-1} \sum_g \chi(g^2)`, read off the character table itself. Together with
{name}`TauCeti.characterTable_apply` this determines the row indicator from the table alone, without
mentioning the representation {name}`TauCeti.irreducibleRepresentation` chosen to afford the row. -/
theorem frobeniusSchurIndicatorRow_eq_inv_mul_sum_characterTable
    (i : Fin (Nat.card (ConjClasses G))) :
    frobeniusSchurIndicatorRow k i =
      (Nat.card G : k)⁻¹ * ∑ g : G, characterTable k G i (ConjClasses.mk (g ^ 2)) := by
  rw [frobeniusSchurIndicatorRow_def, Representation.frobeniusSchurIndicator_def]
  simp

variable {G} in
/-- *The trivial row has Frobenius-Schur indicator $`1`*: a row of the character table whose
character is the constant $`1` averages to $`1` over the squares. -/
theorem frobeniusSchurIndicatorRow_eq_one_of_irreducibleCharacter_eq_one
    {i : Fin (Nat.card (ConjClasses G))} (hi : irreducibleCharacter k i = fun _ => 1) :
    frobeniusSchurIndicatorRow k i = 1 := by
  rw [frobeniusSchurIndicatorRow_eq_inv_mul_sum_characterTable]
  simp only [characterTable_apply, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  exact inv_mul_cancel_of_invertible _

variable {G} in
/-- *The row indicator takes only the values $`1`, $`0` and $`-1`* for a finite group over an
algebraically closed field in which $`|G|` is invertible, without assuming characteristic zero. -/
theorem frobeniusSchurIndicatorRow_eq_one_or_eq_zero_or_eq_neg_one
    (i : Fin (Nat.card (ConjClasses G))) :
    frobeniusSchurIndicatorRow k i = 1 ∨ frobeniusSchurIndicatorRow k i = 0 ∨
      frobeniusSchurIndicatorRow k i = -1 := by
  rw [frobeniusSchurIndicatorRow_def]
  exact Representation.frobeniusSchurIndicator_eq_one_or_eq_zero_or_eq_neg_one
    (irreducibleRepresentation k i)

/-- *The involution-counting formula on the character table*: the number of square roots of
{lean}`x` is the sum over the rows of the character table of the row's Frobenius-Schur indicator
times the entry in the column of the class of {lean}`x`. -/
theorem card_squareRoot_eq_sum_frobeniusSchurIndicatorRow_mul_characterTable (x : G) :
    (Nat.card {g : G // g * g = x} : k) =
      ∑ i, frobeniusSchurIndicatorRow k i * characterTable k G i (ConjClasses.mk x) := by
  have hsum := ClassFunction.card_squareRoot_eq_sum_frobeniusSchurIndicator
    (irreducibleRepresentation k) (pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp) x
  refine hsum.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [frobeniusSchurIndicatorRow_def, characterTable_apply,
    ← character_irreducibleRepresentation k i]

/-- *The count of the solutions of $`g^2 = 1`*, the involutions of {lean}`G` together with the
identity: it is the sum of the Frobenius-Schur indicators of the rows of the character table, each
weighted by the *degree* of its character. The unweighted sum $`\sum_i \nu_2(\chi_i)` is a different
quantity; in characteristic zero, where the indicator takes only the values $`1`, $`0` and $`-1`, it
counts the orthogonal irreducibles minus the symplectic ones. -/
theorem card_squareRoot_one_eq_sum_frobeniusSchurIndicatorRow_mul_characterDegree :
    (Nat.card {g : G // g * g = 1} : k) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        frobeniusSchurIndicatorRow k i * (characterDegree k i : k) := by
  have hsum := card_squareRoot_eq_sum_frobeniusSchurIndicatorRow_mul_characterTable k G (1 : G)
  refine hsum.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [characterTable_one]

end Table

end TauCeti
