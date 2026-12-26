/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.Dihedral.Four
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Induced
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.TotallyOrthogonal
public import TauCeti.RepresentationTheory.FDRep.FrobeniusSchur
public import TauCeti.RepresentationTheory.Induction.Mackey.Dihedral
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius-Schur indicators of $`D_4`

The rotation subgroup of $`D_4` has index two and is inverted by every reflection, so the
Frobenius-Schur indicator of the representation induced from a linear character of it is given by
{name}`TauCeti.frobeniusSchurIndicator_indFDRep_ofLinearCharacter_eq_apply_sq_of_conj_eq_inv`. This
file evaluates that formula at the faithful character sending
{lean}`(DihedralGroup.r 1 : DihedralGroup 4)` to $`i`, whose induced representation is the
two-dimensional irreducible of $`D_4` by
{name}`TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar`: the indicator is
$`1`.

The same conclusion holds for every row of the character table. $`D_4` has six solutions of
$`g^2 = 1`, the identity, the central rotation and the four reflections, and its character degrees
sum to $`1 + 1 + 1 + 1 + 2 = 6`. By the involution count
$`\#\{g : g^2 = 1\} = \sum_{\chi} \nu_2(\chi) \chi(1)`, $`D_4` is totally orthogonal: every row has
indicator $`1`. The unweighted sum $`\sum_{\chi} \nu_2(\chi)` is therefore $`5`, against the
degree-weighted sum $`6`.

## Main statements

* {forward}`TauCeti.frobeniusSchurIndicator_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar_eq_one`:
  *the representation of $`D_4` induced from the faithful character of its rotation subgroup has
  Frobenius-Schur indicator $`1`.* It is a {tactic}`simp` lemma, stated on the underlying
  representation so that it matches after
  {name (scope := "TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic")}`FDRep.frobeniusSchurIndicator_def`
  has fired.
* {forward}`TauCeti.frobeniusSchurIndicatorRow_dihedralGroupFour_eq_one`: every row of the character
  table of $`D_4` has indicator $`1`.
* {forward}`TauCeti.sum_frobeniusSchurIndicatorRow_dihedralGroupFour`: the unweighted sum of the row
  indicators of $`D_4` is $`5`.
* {forward}`TauCeti.frobeniusSchurIndicator_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar_two`:
  the categorical second indicator of the two-dimensional irreducible object of
  $`\operatorname{FDRep}(\mathbb{C}, D_4)`, for the standard pivotal structure, is $`1`.

## References

* I. M. Isaacs, _Character Theory of Finite Groups_ (1976), Chapter 4.
* J.-P. Serre, _Linear Representations of Finite Groups_, GTM 42 (1977), §13.2.
-/

public section

namespace TauCeti

/-- *The representation of $`D_4` over $`\mathbb{C}` induced from the faithful linear character of
the rotation subgroup sending {lean}`(DihedralGroup.r 1 : DihedralGroup 4)` to $`i` has
Frobenius-Schur indicator $`1`.* That representation is the two-dimensional irreducible of $`D_4`,
by {name}`TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar` and
{name}`TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar`. The value is
stated on the module spine, which is where the {tactic}`simp` lemma
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic")}`FDRep.frobeniusSchurIndicator_def`
sends the {name}`FDRep`-level indicator, so {tactic}`simp` normalizes either spelling to $`1`. -/
@[simp]
theorem frobeniusSchurIndicator_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar_eq_one :
    Representation.frobeniusSchurIndicator
      (indFDRep (FDRep.ofLinearCharacter dihedralGroupFourRotationChar)).ρ = 1 := by
  have hcard : (Nat.card (DihedralGroup 4) : ℂ) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]; norm_num
  -- Irreducibility of the induced representation is exactly the failure of some value of the
  -- character to square to `1`, so the witness comes from the Mackey criterion already proved.
  have hψ : dihedralGroupFourRotationChar ^ 2 ≠ 1 := by
    obtain ⟨x, hx⟩ := (simple_indFDRep_ofLinearCharacter_dihedralRotations_iff
      dihedralGroupFourRotationChar).mp
      simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar
    exact fun hcontra => hx (by
      simpa using congrFun (congrArg DFunLike.coe hcontra) x)
  have hsq : (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 := by
    rw [pow_two, DihedralGroup.sr_mul_sr]; simp
  -- The reflection `sr 0` squares to the identity, so the value the general formula returns is
  -- that of the character at `1`.
  have hone : (⟨(DihedralGroup.sr (0 : ZMod 4)) ^ 2,
      Subgroup.sq_mem_of_index_two (index_dihedralRotations 4) _⟩ : dihedralRotations 4) = 1 :=
    Subtype.ext hsq
  rw [← FDRep.frobeniusSchurIndicator_def,
    frobeniusSchurIndicator_indFDRep_ofLinearCharacter_eq_apply_sq_of_conj_eq_inv
      (s := DihedralGroup.sr (0 : ZMod 4)) (index_dihedralRotations 4)
      (fun _ hx => conj_eq_inv_of_notMem_dihedralRotations (sr_notMem_dihedralRotations 0) hx)
      (isUnit_iff_ne_zero.mpr (by rw [hcard]; norm_num)) hψ]
  rw [hone, map_one, Units.val_one]

/-- $`D_4` has six solutions of $`g^2 = 1`: the identity, the central rotation
{lean}`(DihedralGroup.r 2 : DihedralGroup 4)` and the four reflections. -/
theorem card_squareRoot_one_dihedralGroupFour :
    Nat.card {g : DihedralGroup 4 // g * g = 1} = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- The character degrees of $`D_4` sum to $`6`. -/
@[simp]
theorem sum_characterDegree_dihedralGroupFour :
    ∑ i, characterDegree ℂ (G := DihedralGroup 4) i = 6 := by
  rw [isIntegerCharacterTableSpec_dihedralGroupFour.sum_characterDegree_eq_sum_degree]
  simp only [dihedralGroupFourCharacterDegrees_apply]
  decide

/-- *$`D_4` is totally orthogonal*: every row of the character table of {lean}`DihedralGroup 4`, the
two-dimensional one included, has Frobenius-Schur indicator $`1`. -/
@[simp]
theorem frobeniusSchurIndicatorRow_dihedralGroupFour_eq_one
    (i : Fin (Nat.card (ConjClasses (DihedralGroup 4)))) :
    frobeniusSchurIndicatorRow ℂ i = 1 :=
  (card_squareRoot_one_eq_sum_characterDegree_iff ℂ (DihedralGroup 4)).mp
    (by rw [card_squareRoot_one_dihedralGroupFour, sum_characterDegree_dihedralGroupFour]) i

/-- *The unweighted sum of the row indicators of $`D_4` is $`5`*, the number of rows, whereas the
degree-weighted sum is $`\#\{g : g^2 = 1\} = 6`. -/
theorem sum_frobeniusSchurIndicatorRow_dihedralGroupFour :
    ∑ i : Fin (Nat.card (ConjClasses (DihedralGroup 4))), frobeniusSchurIndicatorRow ℂ i = 5 := by
  simp only [frobeniusSchurIndicatorRow_dihedralGroupFour_eq_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, card_conjClasses_dihedralGroup_four, nsmul_eq_mul, mul_one]
  norm_num

/-- *The categorical second Frobenius-Schur indicator of the two-dimensional irreducible
representation of $`D_4` is $`1`*, as is its character-theoretic indicator. -/
@[simp]
theorem frobeniusSchurIndicator_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar_two :
    TauCeti.frobeniusSchurIndicator ℂ
      (indFDRep (FDRep.ofLinearCharacter dihedralGroupFourRotationChar)) 2 = 1 := by
  rw [FDRep.frobeniusSchurIndicator_fdRep_two]
  simp

end TauCeti
