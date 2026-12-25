/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Examples.Lists
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.GaloisGroup
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
import TauCeti.Analysis.Complex.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathbb{Q}(\sqrt{-}21)` genus-field worked example

The genus field of $`\mathbb{Q}(\sqrt{-}21)` is $`\mathbb{Q}(\sqrt{-}1, \sqrt{-}3, \sqrt{-}7)`,
attached to the prime-discriminant list $`[-4, -3, -7]` (recorded, with its arithmetic witnesses, in
{module}`TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Examples.Lists`). This file collects
the field-theoretic content of that example: the concrete complex roots $`i`, $`i\sqrt{3}`,
$`i\sqrt{7}` and their squaring lemmas, the degree
$`[\mathbb{Q}(i, \sqrt{-}3, \sqrt{-}7) : \mathbb{Q}] = 8`, and the Galois-group cardinality
$`|\operatorname{Gal}(\mathbb{Q}(i, \sqrt{-}3, \sqrt{-}7)/\mathbb{Q})| = 8`.

Both the degree and the Galois-group readings are instances of the field-generic prime-discriminant
packages {name}`TauCeti.Multiquadratic.finrank_adjoin_roots_primeDiscriminantRadicands` and
{name}`TauCeti.Multiquadratic.card_aut_adjoin_roots_primeDiscriminantRadicands`, fed the arithmetic
witnesses for $`[-4, -3, -7]` and the square roots supplied here. The purely integer-valued
Legendre-character criteria for the same list live in
{module -checked}`TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Examples`; keeping
them there means the character-theory files, and the complete-splitting example that consumes it,
need not depend on {name}`Complex`/{name}`Real.sqrt`.

The prime-discriminant convention follows Cox's _Primes of the Form x² + ny²_ and Lemmermeyer's
_Reciprocity Laws_.

## Main results

* {forward}`TauCeti.Multiquadratic.finrank_adjoin_I_sqrt_neg_three_sqrt_neg_seven`:
  $`[\mathbb{Q}(i, \sqrt{-}3, \sqrt{-}7) : \mathbb{Q}] = 8`.
* {forward}`TauCeti.Multiquadratic.card_aut_adjoin_I_sqrt_neg_three_sqrt_neg_seven`:
  $`|\operatorname{Gal}(\mathbb{Q}(i, \sqrt{-}3, \sqrt{-}7)/\mathbb{Q})| = 8`.
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

/-- The chosen complex square root of $`-3`, namely $`i\sqrt{3}`. -/
noncomputable abbrev sqrtNegThree : ℂ :=
  Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)

/-- The chosen root {name}`sqrtNegThree` squares to $`-3`. -/
@[simp]
theorem sqrtNegThree_sq : sqrtNegThree ^ 2 = (-3 : ℂ) := by
  simpa [sqrtNegThree] using Complex.I_mul_ofReal_sqrt_sq (x := 3) (by norm_num)

/-- The chosen complex square root of $`-7`, namely $`i\sqrt{7}`. -/
noncomputable abbrev sqrtNegSeven : ℂ :=
  Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)

/-- The chosen root {name}`sqrtNegSeven` squares to $`-7`. -/
@[simp]
theorem sqrtNegSeven_sq : sqrtNegSeven ^ 2 = (-7 : ℂ) := by
  simpa [sqrtNegSeven] using Complex.I_mul_ofReal_sqrt_sq (x := 7) (by norm_num)

/-- The three radicands $`-1`, $`-3`, and $`-7` associated to the prime discriminants in
the $`\mathbb{Q}(\sqrt{-}21)` genus-field example. -/
def minusTwentyOneRadicand : Fin 3 → ℚ :=
  ![-1, -3, -7]

/-- Chosen complex roots $`i`, $`i\sqrt{3}`, and $`i\sqrt{7}` of the radicands in the
$`\mathbb{Q}(\sqrt{-}21)` genus-field example. -/
noncomputable def minusTwentyOneRoot : Fin 3 → ℂ :=
  ![Complex.I, sqrtNegThree, sqrtNegSeven]

@[simp] theorem minusTwentyOneRadicand_zero : minusTwentyOneRadicand 0 = -1 := (rfl)

@[simp] theorem minusTwentyOneRadicand_one : minusTwentyOneRadicand 1 = -3 := (rfl)

@[simp] theorem minusTwentyOneRadicand_two : minusTwentyOneRadicand 2 = -7 := (rfl)

@[simp] theorem minusTwentyOneRoot_zero : minusTwentyOneRoot 0 = Complex.I := (rfl)

@[simp] theorem minusTwentyOneRoot_one : minusTwentyOneRoot 1 = sqrtNegThree := (rfl)

@[simp] theorem minusTwentyOneRoot_two : minusTwentyOneRoot 2 = sqrtNegSeven := (rfl)

/-- The radicands for the $`\mathbb{Q}(\sqrt{-}21)` example agree with those associated to its three
prime discriminants. -/
theorem minusTwentyOneRadicand_eq_primeDiscriminantRadicand (i : Fin 3) :
    minusTwentyOneRadicand i =
      ((primeDiscriminantRadicand
        (negFourNegThreeNegSevenPrimeDiscriminants i) : ℤ) : ℚ) := by
  fin_cases i <;> simp [negFourNegThreeNegSevenPrimeDiscriminants,
    primeDiscriminantRadicand]

/-- Each chosen root for the $`\mathbb{Q}(\sqrt{-}21)` example squares to its corresponding
radicand. -/
@[simp] theorem minusTwentyOneRoot_sq (i : Fin 3) :
    minusTwentyOneRoot i ^ 2 = algebraMap ℚ ℂ (minusTwentyOneRadicand i) := by
  fin_cases i
  · simp [Complex.I_sq]
  · simp
  · simp

/-- The complex square root data for the prime discriminants $`-4`, $`-3`, and $`-7`: the associated
radicands are $`-1`, $`-3`, and $`-7`, with roots {lean}`i`, $`i\sqrt{3}`, and $`i\sqrt{7}`. -/
private theorem root_neg_four_neg_three_neg_seven_sq (i : Fin 3) :
    minusTwentyOneRoot i ^ 2 =
      algebraMap ℚ ℂ
        (((primeDiscriminantRadicand
          (negFourNegThreeNegSevenPrimeDiscriminants i) : ℤ) : ℚ)) := by
  rw [← minusTwentyOneRadicand_eq_primeDiscriminantRadicand]
  exact minusTwentyOneRoot_sq i

/-- The range of the chosen prime-discriminant root family for the $`\mathbb{Q}(\sqrt{-}21)` example
is $`\{i, \sqrt{-3}, \sqrt{-7}\}`. -/
private theorem range_roots_neg_four_neg_three_neg_seven :
    Set.range minusTwentyOneRoot
      = {Complex.I, sqrtNegThree, sqrtNegSeven} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases hx with ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hx
    rcases hx with hx | hx | hx
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp [hx]⟩
    · exact ⟨2, by simp [hx]⟩

/-- *Worked example: $`[\mathbb{Q}(i, \sqrt{-}3, \sqrt{-}7) : \mathbb{Q}] = 8`.* This is the degree
of the multiquadratic field generated by the prime-discriminant radicands $`-1`, $`-3`, and $`-7`,
the genus-field generator list for $`\mathbb{Q}(\sqrt{-}21)`. -/
theorem finrank_adjoin_I_sqrt_neg_three_sqrt_neg_seven :
    Module.finrank ℚ
      (adjoin ℚ ({Complex.I, sqrtNegThree, sqrtNegSeven} : Set ℂ) : IntermediateField ℚ ℂ)
      = 8 := by
  have h := finrank_adjoin_roots_primeDiscriminantRadicands
    negFourNegThreeNegSevenPrimeDiscriminants
    isPrimeDiscriminant_negFourNegThreeNegSevenPrimeDiscriminants
    injective_negFourNegThreeNegSevenPrimeDiscriminants
    not_all_three_evenPrimeDiscriminants_negFourNegThreeNegSevenPrimeDiscriminants
    minusTwentyOneRoot
    root_neg_four_neg_three_neg_seven_sq
  rw [range_roots_neg_four_neg_three_neg_seven] at h
  exact h.trans (by norm_num [Nat.card_fin])

/-- *Worked example: $`|\operatorname{Gal}(\mathbb{Q}(i, \sqrt{-}3, \sqrt{-}7)/\mathbb{Q})| = 8`.*
This is the Galois group of the multiquadratic field $`\mathbb{Q}(\sqrt{-}1, \sqrt{-}3, \sqrt{-}7)`
attached to the prime discriminants $`-4`, $`-3`, and $`-7` in the genus-field example for
$`\mathbb{Q}(\sqrt{-}21)`. -/
theorem card_aut_adjoin_I_sqrt_neg_three_sqrt_neg_seven :
    Nat.card
      ((adjoin ℚ ({Complex.I, sqrtNegThree, sqrtNegSeven} : Set ℂ) :
          IntermediateField ℚ ℂ)
          ≃ₐ[ℚ]
        (adjoin ℚ ({Complex.I, sqrtNegThree, sqrtNegSeven} : Set ℂ) :
          IntermediateField ℚ ℂ))
      = 8 := by
  have h := card_aut_adjoin_roots_primeDiscriminantRadicands
    negFourNegThreeNegSevenPrimeDiscriminants
    isPrimeDiscriminant_negFourNegThreeNegSevenPrimeDiscriminants
    injective_negFourNegThreeNegSevenPrimeDiscriminants
    not_all_three_evenPrimeDiscriminants_negFourNegThreeNegSevenPrimeDiscriminants
    minusTwentyOneRoot
    root_neg_four_neg_three_neg_seven_sq
  rw [← range_roots_neg_four_neg_three_neg_seven]
  exact h.trans (by norm_num [Nat.card_fin])

end TauCeti.Multiquadratic
