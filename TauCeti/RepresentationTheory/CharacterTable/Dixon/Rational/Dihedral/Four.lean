/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Dihedral
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Dihedral
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.Solver
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational Dixon computation for the dihedral group of order eight

This file runs the rational stage of the Dixon--Schneider character-table algorithm for
{lean}`DihedralGroup 4`. The class data are numbered by {lean}`TauCeti.dihedralClassData 4`, whose
class sizes are $`[1, 1, 2, 2, 2]`. Reducing modulo the certified good prime $`5`, the simultaneous
eigenvector search returns exactly the reductions of the five rows displayed in
{forward}`TauCeti.dihedralGroupFourCentralCharacterTable`.

Completeness is not established by evaluating the exponentially sized search. Each displayed row is
verified against the structure constants, while
{name}`TauCeti.ClassData.card_centralCharacterSearch_of_isGoodDixonPrime` proves that the search has
only five elements. Equality follows from those two facts. The entries lie strictly between
$`-5 / 2` and $`5 / 2`, so {name}`ZMod.valMinAbs` reconstructs the displayed integral rows without
any cyclotomic ambiguity. Dividing by the class sizes and multiplying by the degrees gives the usual
displayed ordinary table of the dihedral group of order eight. This file checks its degree identity,
degree-square sum, and weighted row orthogonality, and proves that the assembled rational solver
succeeds on the resulting exact certificate.

## Main definitions

* {forward}`TauCeti.dihedralGroupFourCentralCharacterTable`: the five integral central-character
  rows.
* {forward}`TauCeti.dihedralGroupFourCharacterDegrees`: the displayed degrees $`1`, $`1`, $`1`,
  $`1`, and $`2`.
* {forward}`TauCeti.dihedralGroupFourCharacterTable`: the displayed ordinary integral table.

## Main results

* {forward}`TauCeti.dihedralGroupFour_centralCharacterSearch`: the modular search returns exactly
  the five displayed reductions.
* {forward}`TauCeti.dihedralGroupFour_liftedCentralRows`: signed least representatives recover
  exactly the integral central-character rows.
* {forward}`TauCeti.dihedralGroupFour_degree_mul_centralCharacterTable`: the division-free
  conversion from the central-character table to the ordinary character table.
* {forward}`TauCeti.isIntegerCharacterTableSpec_dihedralGroupFour`: the exact tables pass the
  executable checker and hence satisfy the complex character-table specification.
* {forward}`TauCeti.isSome_dixonRationalCharacterTable_dihedralGroupFour`: the assembled rational
  solver succeeds on the certified prime.

## References

* J. D. Dixon, _High speed computation of group characters_, Numerische Mathematik 10 (1967),
  446--450.
* G. Schneider, _Dixon's character table algorithm revisited_, J. Symbolic Comput. 9 (1990),
  601--606.
-/

public section

namespace TauCeti

open Matrix

/-- The numbered conjugacy classes of the dihedral group of order eight. -/
abbrev DihedralGroupFourClassIndex := Fin (dihedralClassData 4).numClasses

/-- *The integral central-character table of the dihedral group of order eight.* Columns follow the
numbering of {lean}`TauCeti.dihedralClassData 4`: identity, central rotation, one reflection class,
the rotations of order four, and the other reflection class. -/
def dihedralGroupFourCentralCharacterTable :
    Matrix DihedralGroupFourClassIndex DihedralGroupFourClassIndex ℤ :=
  !![1,  1,  2,  2,  2;
     1,  1,  2, -2, -2;
     1,  1, -2,  2, -2;
     1,  1, -2, -2,  2;
     1, -1,  0,  0,  0]

/-- The entries of the integral central-character table. -/
@[simp]
theorem dihedralGroupFourCentralCharacterTable_apply (i j : DihedralGroupFourClassIndex) :
    dihedralGroupFourCentralCharacterTable i j =
      !![1,  1,  2,  2,  2;
         1,  1,  2, -2, -2;
         1,  1, -2,  2, -2;
         1,  1, -2, -2,  2;
         1, -1,  0,  0,  0] i j := by
  rfl

/-- Every displayed integral row is a simultaneous eigenrow of the integral class-multiplication
matrices.  In particular, the modular verification below is the reduction of an honest
characteristic-zero central character, rather than an eigenrow created by reduction. -/
theorem isModularEigenrow_dihedralGroupFourCentralCharacterTable_int
    (i : DihedralGroupFourClassIndex) :
    (dihedralClassData 4).IsModularEigenrow
      (fun j => dihedralGroupFourCentralCharacterTable i j) := by
  rw [(dihedralClassData 4).isModularEigenrow_iff]
  fin_cases i <;> decide

/-- Reindexing a displayed integral row by the actual conjugacy classes gives a class-algebra
eigenrow. -/
theorem isClassEigenrow_dihedralGroupFourCentralCharacterTable
    (i : DihedralGroupFourClassIndex) :
    IsClassEigenrow ((dihedralClassData 4).reindexModularRow
      fun j => dihedralGroupFourCentralCharacterTable i j) :=
  ((dihedralClassData 4).isModularEigenrow_iff_isClassEigenrow _).mp
    (isModularEigenrow_dihedralGroupFourCentralCharacterTable_int i)

/-- Every displayed reduction is a simultaneous eigenrow of the reduced class-multiplication
matrices. -/
theorem isModularEigenrow_dihedralGroupFourCentralCharacterTable_zmod
    (i : DihedralGroupFourClassIndex) :
    (dihedralClassData 4).IsModularEigenrow
      (fun j => (dihedralGroupFourCentralCharacterTable i j :
        ZMod dihedralGroupFourDixonPrimeData.p)) :=
  (isModularEigenrow_dihedralGroupFourCentralCharacterTable_int i).map
    (Int.castRingHom (ZMod dihedralGroupFourDixonPrimeData.p))

/-- The explicit set of modular rows has five elements. -/
@[simp]
theorem card_dihedralGroupFourModularCentralRows :
    ((dihedralClassData 4).rowsOfMap (fun x : ℤ => (x : ZMod 5))
      dihedralGroupFourCentralCharacterTable).card = (dihedralClassData 4).numClasses := by
  decide

/-- *The executable modular central-character search for {lean}`DihedralGroup 4` returns precisely
the five reductions in {name}`TauCeti.dihedralGroupFourCentralCharacterTable`.* -/
theorem dihedralGroupFour_centralCharacterSearch :
    (dihedralClassData 4).centralCharacterSearch
        (F := ZMod dihedralGroupFourDixonPrimeData.p) =
      (dihedralClassData 4).rowsOfMap
        (fun x : ℤ => (x : ZMod dihedralGroupFourDixonPrimeData.p))
        dihedralGroupFourCentralCharacterTable :=
  (dihedralClassData 4).centralCharacterSearch_eq_rowsOfMap
    (fun x : ℤ => (x : ZMod dihedralGroupFourDixonPrimeData.p))
    dihedralGroupFourCentralCharacterTable
    (by intro i; fin_cases i <;> decide)
    isModularEigenrow_dihedralGroupFourCentralCharacterTable_zmod
    (by
      have hcard := card_dihedralGroupFourModularCentralRows
      rw [← dihedralGroupFourDixonPrimeData_p] at hcard
      exact hcard)

/-- *The rational lift of the modular search is exactly the displayed integral central-character
table, up to the irrelevant order of its rows.* -/
theorem dihedralGroupFour_liftedCentralRows :
    (dihedralClassData 4).liftedCentralRows dihedralGroupFourDixonPrimeData.p =
      Finset.univ.image fun i => dihedralGroupFourCentralCharacterTable i := by
  apply (dihedralClassData 4).liftedCentralRows_eq_image_of_centralCharacterSearch_eq
    dihedralGroupFourCentralCharacterTable dihedralGroupFour_centralCharacterSearch
  intro i j
  rw [dihedralGroupFourDixonPrimeData_p, dihedralGroupFourCentralCharacterTable_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- The displayed degrees attached to the five central-character rows. -/
def dihedralGroupFourCharacterDegrees : DihedralGroupFourClassIndex → ℕ :=
  ![1, 1, 1, 1, 2]

/-- The degrees attached to the central-character rows, entrywise. -/
@[simp]
theorem dihedralGroupFourCharacterDegrees_apply (i : DihedralGroupFourClassIndex) :
    dihedralGroupFourCharacterDegrees i = ![1, 1, 1, 1, 2] i := by
  rfl

/-- *The displayed integral ordinary table for the dihedral group of order eight.* The columns use
the same class numbering as {name}`TauCeti.dihedralGroupFourCentralCharacterTable`. Its consistency
with the lifted central-character rows is checked below; this definition is not itself derived from
the search or identified here with {name}`TauCeti.characterTable`. -/
def dihedralGroupFourCharacterTable :
    Matrix DihedralGroupFourClassIndex DihedralGroupFourClassIndex ℤ :=
  !![1,  1,  1,  1,  1;
     1,  1,  1, -1, -1;
     1,  1, -1,  1, -1;
     1,  1, -1, -1,  1;
     2, -2,  0,  0,  0]

/-- The entries of the ordinary integral character table. -/
@[simp]
theorem dihedralGroupFourCharacterTable_apply (i j : DihedralGroupFourClassIndex) :
    dihedralGroupFourCharacterTable i j =
      !![1,  1,  1,  1,  1;
         1,  1,  1, -1, -1;
         1,  1, -1,  1, -1;
         1,  1, -1, -1,  1;
         2, -2,  0,  0,  0] i j := by
  rfl

/-- *The displayed central-character and ordinary tables satisfy the division-free conversion
identity.* For every row {lean}`i` and numbered conjugacy class {lean}`j`,
$`\operatorname{degree}(i) \cdot \omega(i, j) = |K_j| \cdot \chi(i, j)`. -/
theorem dihedralGroupFour_degree_mul_centralCharacterTable
    (i j : DihedralGroupFourClassIndex) :
    (dihedralGroupFourCharacterDegrees i : ℤ) *
        dihedralGroupFourCentralCharacterTable i j =
      ((dihedralClassData 4).classFinset j).card * dihedralGroupFourCharacterTable i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The displayed degrees are positive and divide the order of {lean}`DihedralGroup 4`. -/
theorem dihedralGroupFour_characterDegrees_pos_and_dvd (i : DihedralGroupFourClassIndex) :
    0 < dihedralGroupFourCharacterDegrees i ∧
      dihedralGroupFourCharacterDegrees i ∣ Nat.card (DihedralGroup 4) := by
  rw [DihedralGroup.nat_card]
  fin_cases i <;> decide

/-- The squares of the displayed degrees sum to the group order. -/
theorem dihedralGroupFour_sum_characterDegrees_sq :
    ∑ i, dihedralGroupFourCharacterDegrees i ^ 2 = Nat.card (DihedralGroup 4) := by
  rw [DihedralGroup.nat_card]
  decide

/-- The displayed ordinary character rows satisfy the class-size weighted orthogonality
relations. -/
theorem dihedralGroupFour_characterTable_orthogonal (i j : DihedralGroupFourClassIndex) :
    ∑ k, ((dihedralClassData 4).classFinset k).card *
        dihedralGroupFourCharacterTable i k * dihedralGroupFourCharacterTable j k =
      if i = j then Nat.card (DihedralGroup 4) else 0 := by
  rw [DihedralGroup.nat_card]
  fin_cases i <;> fin_cases j <;> decide

/-- *The rational Dixon output for the dihedral group of order eight has an exact character-table
certificate.* Every condition is a finite equality or inequality over $`\mathbb{N}` or
$`\mathbb{Z}`; in particular this theorem can be checked by kernel evaluation through
{name}`TauCeti.ClassData.integerCharacterTableChecker`. -/
theorem isIntegerCharacterTableSpec_dihedralGroupFour :
    (dihedralClassData 4).IsIntegerCharacterTableSpec
      dihedralGroupFourCentralCharacterTable dihedralGroupFourCharacterTable
      dihedralGroupFourCharacterDegrees where
  central_one i := by fin_cases i <;> decide
  central_eigen := isModularEigenrow_dihedralGroupFourCentralCharacterTable_int
  degree_pos i := (dihedralGroupFour_characterDegrees_pos_and_dvd i).1
  degree_dvd i := by
    simpa only [Nat.card_eq_fintype_card] using
      (dihedralGroupFour_characterDegrees_pos_and_dvd i).2
  sum_degree_sq := by
    simpa only [Nat.card_eq_fintype_card] using dihedralGroupFour_sum_characterDegrees_sq
  degree_mul_central := dihedralGroupFour_degree_mul_centralCharacterTable
  row_orthogonal i j := by
    simpa only [Nat.card_eq_fintype_card, Nat.cast_ite, Nat.cast_zero] using
      dihedralGroupFour_characterTable_orthogonal i j

/-- The executable exact checker accepts the rational Dixon output for {lean}`DihedralGroup 4`. -/
theorem integerCharacterTableChecker_dihedralGroupFour :
    (dihedralClassData 4).integerCharacterTableChecker
      dihedralGroupFourCentralCharacterTable dihedralGroupFourCharacterTable
      dihedralGroupFourCharacterDegrees = true := by
  rw [(dihedralClassData 4).integerCharacterTableChecker_eq_true_iff]
  exact isIntegerCharacterTableSpec_dihedralGroupFour

/-- *The assembled rational Dixon--Schneider solver succeeds on the certified prime for
{lean}`DihedralGroup 4`.* -/
theorem isSome_dixonRationalCharacterTable_dihedralGroupFour :
    ((dihedralClassData 4).dixonRationalCharacterTable?
      dihedralGroupFourDixonPrimeData.p).isSome = true := by
  rw [(dihedralClassData 4).isSome_dixonRationalCharacterTable_iff]
  refine ⟨⟨dihedralGroupFourCentralCharacterTable, dihedralGroupFourCharacterTable,
    dihedralGroupFourCharacterDegrees⟩, ?_, isIntegerCharacterTableSpec_dihedralGroupFour⟩
  intro i
  rw [dihedralGroupFour_liftedCentralRows]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- *The exact rational Dixon output for {lean}`DihedralGroup 4`, cast to $`\mathbb{C}`, satisfies
the character table specification.* Consequently it is the ordinary complex character table up to a
row permutation. -/
theorem isCharacterTableSpec_dihedralGroupFour :
    IsCharacterTableSpec (DihedralGroup 4)
      ((dihedralClassData 4).complexTableOfInteger dihedralGroupFourCharacterTable) :=
  isIntegerCharacterTableSpec_dihedralGroupFour.isCharacterTableSpec

end TauCeti
