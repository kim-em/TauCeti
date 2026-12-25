/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.OddPrime

set_option doc.verso true

/-!
# The prime-discriminant compositum of $`\mathbb{Q}(\sqrt{3})`

The factorization $`12 = (-4) \cdot (-3)` identifies the candidate narrow genus field with
$`\mathbb{Q}(i, \sqrt{3})`. This concrete presentation is used to identify the narrow Hilbert class
field; unlike the ordinary genus field, it allows ramification at the real places.

Both calculations specialize the odd-prime results
{name (full := TauCeti.Multiquadratic.genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant)}`genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant`
and
{name (full := TauCeti.Multiquadratic.candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant)}`candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant`
at $`p = 3`, as the corresponding $`\mathbb{Q}(\sqrt{-}5)` results
{name (scope := "TauCeti.NumberTheory.Multiquadratic.MinusFive.GenusField")}`TauCeti.Multiquadratic.genusPrimeDiscriminants_neg_five`
and
{name (scope := "TauCeti.NumberTheory.Multiquadratic.MinusFive.GenusField")}`TauCeti.Multiquadratic.candidateGenusField_neg_five_eq`
in {module -checked}`TauCeti.NumberTheory.Multiquadratic.MinusFive.GenusField` do at $`p = 5`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §6.A.
* F. Lemmermeyer, _Reciprocity Laws: From Euler to Eisenstein_, §2.2.
-/

public noncomputable section

open IntermediateField

namespace TauCeti.Multiquadratic

/-- The prime-discriminant factorization of the discriminant of $`\mathbb{Q}(\sqrt{3})` is
$`12 = (-4)\cdot(-3)`. -/
@[simp] theorem genusPrimeDiscriminants_three (hd : Squarefree (3 : ℤ)) :
    genusPrimeDiscriminants hd = {-4, -3} := by
  rw [genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant Nat.prime_three (by decide) hd
    (by norm_num), oddPrimeDiscriminant_of_mod_four_eq_three (by norm_num)]
  norm_num

/-- The prime-discriminant compositum of $`\mathbb{Q}(\sqrt{3})` is $`\mathbb{Q}(i, \sqrt{3})`. -/
@[simp] theorem candidateGenusField_three_eq (hd : Squarefree (3 : ℤ)) :
    candidateGenusField hd = adjoin ℚ ({Complex.I, (Real.sqrt 3 : ℂ)} : Set ℂ) := by
  simpa using candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant Nat.prime_three (by decide) hd
    (by norm_num)

end TauCeti.Multiquadratic
