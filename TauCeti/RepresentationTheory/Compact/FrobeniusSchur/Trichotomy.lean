/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.FrobeniusSchur.InvariantTensors
public import TauCeti.RepresentationTheory.Continuous.Square.Invariants
-- the fundamental theorem of algebra, for the `IsAlgClosed ℂ` instance that
-- `ContRepresentation.finrank_invariants_squares_le_one` needs; used in proofs only
import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius-Schur reality trichotomy for compact groups

For an irreducible unitary representation $`\pi` of a compact group on a finite-dimensional complex
inner product space, the Frobenius-Schur indicator takes only the three values

$`\nu_2(\pi) = 1`, $`\nu_2(\pi) = 0`, $`\nu_2(\pi) = -1`,

and which value occurs is read off the invariants of the symmetric and of the exterior square. This
is the compact-group form of the finite-group
{name (scope := "TauCeti.RepresentationTheory.FDRep.FrobeniusSchur")}`TauCeti.Representation.frobeniusSchurIndicator_eq_one_or_eq_zero_or_eq_neg_one`.

Everything analytic is already done.
{name}`ContRepresentation.frobeniusSchurIndicator_eq_sub_finrank_invariants`, in
{module}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.InvariantTensors`, integrates the
character identity and reads the indicator as the signed count of invariant tensors,

$`\nu_2(\pi) = \dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`.

What remained was the bound on the two counts, and that is pure linear algebra plus Schur's lemma:
{name}`ContRepresentation.finrank_invariants_squares_le_one`, in
{module}`TauCeti.RepresentationTheory.Continuous.Square.Invariants`, says the two dimensions add up
to at most $`1`, because the invariants of the tensor square of an irreducible are at most a line
and the two squares meet in $`0`. A difference of two non-negative integers whose sum is at most
$`1` is $`1`, $`0` or $`-1`, and each value is pinned by which of the two squares carries the
invariant.

The trichotomy is stated here for the indicator and the two invariant counts only. Its refinement
into the invariant-form dictionary -- that $`\nu_2 = 1` is the existence of a nonzero invariant
_symmetric_ bilinear form and $`\nu_2 = -1` that of an invariant _alternating_ one -- is
{module -checked}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.InvariantForm`, which reads
the two invariant counts off invariant forms through
{module -checked}`TauCeti.RepresentationTheory.Continuous.Square.BilinearForm`; the finite-group
version of that dictionary is
{module -checked}`TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Trichotomy`. What is
still _not_ established is the structure-map reformulation over $`\mathbb{R}`, which reads the three
values as the *real*, *complex* and *quaternionic* types.

## Main statements

* {forward}`ContRepresentation.frobeniusSchurIndicator_trichotomy`: *the indicator of an irreducible
  unitary representation of a compact group is $`1`, $`0` or $`-1`.*
* {forward}`ContRepresentation.frobeniusSchurIndicator_eq_one_iff_finrank_invariants_symmetricSquare`,
  {forward}`ContRepresentation.frobeniusSchurIndicator_eq_neg_one_iff_finrank_invariants_exteriorSquare`
  and {forward}`ContRepresentation.frobeniusSchurIndicator_eq_zero_iff_finrank_invariants_squares`:
  which of the three values occurs, read off the invariants of the two squares.

## References

The mathematical development follows Daniel Bump, _Lie Groups_,
second edition, Chapter 2, and T. Bröcker and T. tom Dieck, *Representations of Compact Lie
Groups*, Springer GTM 98 (1985), Chapter II.
-/

public section

open _root_.ContRepresentation

open Module TauCeti

namespace ContRepresentation

/-- The two invariant counts of an irreducible unitary representation are $`(1, 0)`, $`(0, 0)` or
$`(0, 1)`: they are non-negative and add up to at most $`1`. This is the arithmetic behind every
statement below. -/
private theorem finrank_invariants_squares_cases {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hunitary : IsUnitary π)
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    (finrank ℂ (symmetricSquare π).invariants = 1 ∧ finrank ℂ (exteriorSquare π).invariants = 0) ∨
      (finrank ℂ (symmetricSquare π).invariants = 0 ∧
        finrank ℂ (exteriorSquare π).invariants = 0) ∨
      (finrank ℂ (symmetricSquare π).invariants = 0 ∧
        finrank ℂ (exteriorSquare π).invariants = 1) := by
  have hle := finrank_invariants_squares_le_one hunitary hirr
  omega

section CompactGroup

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (π : ContRepresentation ℂ G V) (hπ : Continuous π)

include hπ

/-- *The Frobenius-Schur reality trichotomy for compact groups.* The indicator of an irreducible
unitary representation of a compact group on a finite-dimensional complex inner product space is
$`1`, $`0` or $`-1`.

The indicator is the difference $`\dim (\operatorname{Sym}^2 V)^G - \dim (\Lambda^2 V)^G`
({name}`ContRepresentation.frobeniusSchurIndicator_eq_sub_finrank_invariants`) and those two
dimensions add up to at most $`1` ({name}`ContRepresentation.finrank_invariants_squares_le_one`), so
the difference is one of the three values. -/
theorem frobeniusSchurIndicator_trichotomy (hunitary : IsUnitary π)
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    frobeniusSchurIndicator π hπ = 1 ∨ frobeniusSchurIndicator π hπ = 0 ∨
      frobeniusSchurIndicator π hπ = -1 := by
  rw [frobeniusSchurIndicator_eq_sub_finrank_invariants π hπ]
  rcases finrank_invariants_squares_cases π hunitary hirr with
    ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> rw [hs, ha] <;> norm_num

/-- *The indicator is $`1` exactly when the symmetric square carries a line of invariants.* -/
theorem frobeniusSchurIndicator_eq_one_iff_finrank_invariants_symmetricSquare
    (hunitary : IsUnitary π) (hirr : Representation.IsIrreducible π.toRepresentation) :
    frobeniusSchurIndicator π hπ = 1 ↔ finrank ℂ (symmetricSquare π).invariants = 1 := by
  rw [frobeniusSchurIndicator_eq_sub_finrank_invariants π hπ]
  rcases finrank_invariants_squares_cases π hunitary hirr with
    ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> rw [hs, ha] <;> norm_num

/-- *The indicator is $`-1` exactly when the exterior square carries a line of invariants.* -/
theorem frobeniusSchurIndicator_eq_neg_one_iff_finrank_invariants_exteriorSquare
    (hunitary : IsUnitary π) (hirr : Representation.IsIrreducible π.toRepresentation) :
    frobeniusSchurIndicator π hπ = -1 ↔ finrank ℂ (exteriorSquare π).invariants = 1 := by
  rw [frobeniusSchurIndicator_eq_sub_finrank_invariants π hπ]
  rcases finrank_invariants_squares_cases π hunitary hirr with
    ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> rw [hs, ha] <;> norm_num

/-- *The indicator is $`0` exactly when neither square carries an invariant tensor.* -/
theorem frobeniusSchurIndicator_eq_zero_iff_finrank_invariants_squares (hunitary : IsUnitary π)
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    frobeniusSchurIndicator π hπ = 0 ↔
      finrank ℂ (symmetricSquare π).invariants = 0 ∧
        finrank ℂ (exteriorSquare π).invariants = 0 := by
  rw [frobeniusSchurIndicator_eq_sub_finrank_invariants π hπ]
  rcases finrank_invariants_squares_cases π hunitary hirr with
    ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> rw [hs, ha] <;> norm_num

end CompactGroup

end ContRepresentation
