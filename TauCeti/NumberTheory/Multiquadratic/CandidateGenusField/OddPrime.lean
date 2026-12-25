/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Degree
import TauCeti.NumberTheory.Multiquadratic.CMField.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# The prime-discriminant compositum of $`\mathbb{Q}(\sqrt{-}p^*)`

Let $`p` be an odd prime with odd prime discriminant $`p^* = \pm p`, so that
$`p^* \equiv 1 (\operatorname{mod}(4))`. The squarefree integer $`d = -p^*` is then
$`\equiv 3 (\operatorname{mod}(4))`, and the fundamental discriminant $`4d` of
$`\mathbb{Q}(\sqrt{d})` factors as $`(-4) \cdot p^*`. The prime-discriminant compositum is
$`\mathbb{Q}(i, \sqrt{p})`: the radicand of $`-4` is $`-1`, with square root $`i`, and the radicand
$`p^*` has square root $`\sqrt{p}` or $`i\sqrt{p}`.

This covers both signatures: $`p = 3` gives the real field $`\mathbb{Q}(\sqrt{3})` and $`p = 5` the
imaginary field $`\mathbb{Q}(\sqrt{-}5)`. The proofs generalize the calculation for
$`\mathbb{Q}(\sqrt{-}5)` that was first formalized in
{module -checked}`TauCeti.NumberTheory.Multiquadratic.MinusFive.GenusField`.

## Main results

* {forward}`TauCeti.Multiquadratic.genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant`: the
  prime discriminants of $`\mathbb{Q}(\sqrt{-}p^*)` are $`-4` and $`p^*`.
* {forward}`TauCeti.Multiquadratic.candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant`: the
  prime-discriminant compositum of $`\mathbb{Q}(\sqrt{-}p^*)` is $`\mathbb{Q}(i, \sqrt{p})`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §6.A.
* F. Lemmermeyer, _Reciprocity Laws: From Euler to Eisenstein_, §2.2.
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

/-- For an odd prime {lean}`p`, the prime-discriminant factorization of the discriminant of
$`\mathbb{Q}(\sqrt{-}p^*)` is $`-4p^* = (-4) \cdot p^*`. -/
theorem genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) {d : ℤ} (hd : Squarefree d) (hdp : d = -oddPrimeDiscriminant p) :
    genusPrimeDiscriminants hd = {-4, oddPrimeDiscriminant p} := by
  subst hdp
  exact genusPrimeDiscriminants_eq hd (by simp [isPrimeDiscriminant_oddPrimeDiscriminant hp hodd])
    (prod_neg_four_oddPrimeDiscriminant hodd)

/-- For an odd prime {lean}`p`, the prime-discriminant compositum of $`\mathbb{Q}(\sqrt{-}p^*)` is
$`\mathbb{Q}(i, \sqrt{p})`. -/
theorem candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) {d : ℤ} (hd : Squarefree d) (hdp : d = -oddPrimeDiscriminant p) :
    candidateGenusField hd = adjoin ℚ ({Complex.I, (Real.sqrt p : ℂ)} : Set ℂ) := by
  have hdeg := finrank_adjoin_I_sqrt_prime p hp
  have := Module.finite_of_finrank_pos (hdeg ▸ (by norm_num : 0 < 4))
  have hgenus := genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant hp hodd hd hdp
  apply IntermediateField.eq_of_le_of_finrank_eq
  · rw [candidateGenusField_def]
    refine TauCeti.IntermediateField.adjoin_le_of_forall_sq_eq ?_
    rintro _ ⟨P, rfl⟩
    have hI : Complex.I ∈ adjoin ℚ ({Complex.I, (Real.sqrt p : ℂ)} : Set ℂ) :=
      subset_adjoin ℚ _ (by simp)
    have hsqrt : (Real.sqrt p : ℂ) ∈ adjoin ℚ ({Complex.I, (Real.sqrt p : ℂ)} : Set ℂ) :=
      subset_adjoin ℚ _ (by simp)
    have hsq : (Real.sqrt p : ℂ) ^ 2 = p := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    have hP : P.val ∈ ({-4, oddPrimeDiscriminant p} : Finset ℤ) := by
      simpa only [hgenus] using P.property
    rw [genusFieldRoot_sq]
    rcases Finset.mem_insert.1 hP with hP | hP
    · exact ⟨Complex.I, hI, by simp [hP]⟩
    · rw [Finset.mem_singleton.1 hP, primeDiscriminantRadicand_oddPrimeDiscriminant hodd]
      rcases oddPrimeDiscriminant_eq_or_eq_neg (p := p) with h | h
      · exact ⟨_, hsqrt, by rw [hsq, h]; push_cast; ring⟩
      · exact ⟨_, mul_mem hI hsqrt, by rw [mul_pow, hsq, h]; push_cast; simp⟩
  · have hne : (-4 : ℤ) ≠ oddPrimeDiscriminant p := by
      have := oddPrimeDiscriminant_mod_four_eq_one_iff.2 hodd
      omega
    rw [finrank_candidateGenusField, hgenus, hdeg, Finset.card_pair hne]
    norm_num

end TauCeti.Multiquadratic
