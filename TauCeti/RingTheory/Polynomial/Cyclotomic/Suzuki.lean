/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Algebra.Polynomial.Comp.NegX
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.CompNegX
import TauCeti.RingTheory.Polynomial.Cyclotomic.Schur
import scripts.DocRoles

set_option doc.verso true

/-!
# Suzuki's theorem: every integer is a coefficient of a cyclotomic polynomial

For every integer $`z` there are $`n \ge 1` and $`i \le \deg \Phi_n` with $`[x^i] \Phi_n = z`
({forward}`Polynomial.exists_coeff_cyclotomic_eq`, J. Suzuki 1987); in particular the coefficients
of the cyclotomic polynomials are unbounded ({forward}`Polynomial.exists_lt_abs_coeff_cyclotomic`).

For odd $`t \ge 3`, take $`t` primes in which the sum of any two distinct elements exceeds every
element ({name}`Polynomial.exists_primes_schur`), with largest element $`M` and product $`n`. By
Schur's theorem ({name}`Polynomial.coeff_cyclotomic_prod_of_isGreatest`) the coefficients of $`x^M`
and $`x^{M-2}` in $`\Phi_n` are $`1 - t` and $`2 - t`. The prime $`2` is not among them, so $`n` and
$`M` are odd, and by $`\Phi_{2n}(x) = \Phi_n(-x)` ({name}`Polynomial.cyclotomic_two_mul_of_odd`) the
same coefficients of $`\Phi_{2n}` are $`t - 1` and $`t - 2`
({forward}`Polynomial.exists_coeff_cyclotomic_of_odd`; for $`t = 1` the four values $`0, 1, 0, -1`
are coefficients of $`\Phi_1 = x - 1`). As $`t` runs over the odd numbers, these values cover every
integer. A nonzero coefficient sits at an index not exceeding the degree; the value $`0` is taken
there by $`\Phi_4 = x^2 + 1` at $`x^1`.

The proofs are adapted from
[POLY/Cyclotomic/Coefficients.lean](https://github.com/bjbraams/lean-POLY/blob/HEAD/POLY/Cyclotomic/Coefficients.lean)
of B. Braams, [bjbraams/lean-POLY](https://github.com/bjbraams/lean-POLY),
{url}`https://github.com/bjbraams/lean-POLY`.

## References

* V. V. Prasolov, _Polynomials_, Algorithms and Computation in Mathematics 11, Springer, 2004,
  §3.3.7, pp. 96–97.
* J. Suzuki, _On coefficients of cyclotomic polynomials_, Proc. Japan Acad. Ser. A Math. Sci. 63
  (1987), 279–280.
-/

public section

namespace Polynomial

/-- For odd {lean}`t`, each of $`1 - t`, $`2 - t`, $`t - 1` and $`t - 2` is a coefficient of some
$`\Phi_n` with $`n \ge 1`. -/
theorem exists_coeff_cyclotomic_of_odd {t : ℕ} (hodd : Odd t) :
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = 1 - t) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = 2 - t) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = t - 1) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = t - 2) := by
  obtain rfl | ht : t = 1 ∨ 3 ≤ t := by obtain ⟨a, rfl⟩ := hodd; omega
  · -- `t = 1`: the values `0, 1, 0, -1` are coefficients of `Φ₁ = X - 1`
    exact ⟨⟨1, 2, one_pos, by simp [coeff_X, coeff_one]⟩, ⟨1, 1, one_pos, by simp [coeff_one]⟩,
      ⟨1, 2, one_pos, by simp [coeff_X, coeff_one]⟩, ⟨1, 0, one_pos, by simp⟩⟩
  obtain ⟨s, rfl, hs, hsum⟩ := exists_primes_schur t
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  set M := s.max' hne
  have hM : IsGreatest (s : Set ℕ) M := s.isGreatest_max' hne
  have hsumM : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q := fun p hp q hq ↦ hsum p hp q hq M hM.1
  obtain ⟨c1, c2⟩ := coeff_cyclotomic_prod_of_isGreatest (R := ℤ) hs hodd hM hsumM
  have hprimes : ∀ p ∈ s, Odd p := fun _ hp ↦ TauCeti.odd_of_mem_primes_schur hs ht hM hsumM hp
  have hMo := hprimes M hM.1
  have hM3 : 3 ≤ M := by
    have := (hs M hM.1).two_le
    obtain ⟨a, ha⟩ := hMo
    omega
  have hn0 : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp ↦ (hs p hp).pos
  have hn1 : 1 < ∏ p ∈ s, p :=
    (by omega : 1 < M).trans_le (Nat.le_of_dvd hn0 (Finset.dvd_prod_of_mem _ hM.1))
  have hnodd : Odd (∏ p ∈ s, p) :=
    Finset.prod_induction (fun p ↦ p) Odd (fun _ _ ↦ Odd.mul) odd_one hprimes
  have hneg := cyclotomic_two_mul_of_odd hnodd hn1 ℤ
  refine ⟨⟨_, _, hn0, c1⟩, ⟨_, _, hn0, c2⟩, ⟨2 * ∏ p ∈ s, p, M, by omega, ?_⟩,
    ⟨2 * ∏ p ∈ s, p, M - 2, by omega, ?_⟩⟩
  · rw [hneg, coeff_comp_neg_X, c1, hMo.neg_one_pow]
    ring
  · rw [hneg, coeff_comp_neg_X, c2, (Nat.Odd.sub_even (by omega) hMo even_two).neg_one_pow]
    ring

/-- *Suzuki's theorem*: every integer is a coefficient of some $`\Phi_n`, $`n \ge 1`, at an index
not exceeding its degree. -/
theorem exists_coeff_cyclotomic_eq (z : ℤ) :
    ∃ n i : ℕ, 0 < n ∧ i ≤ (cyclotomic n ℤ).natDegree ∧ (cyclotomic n ℤ).coeff i = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hdeg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    exact ⟨4, 1, by norm_num, by rw [TauCeti.cyclotomic_four, hdeg]; exact one_le_two,
      by simp [coeff_one]⟩
  suffices h : ∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = z by
    obtain ⟨n, i, hn, h⟩ := h
    exact ⟨n, i, hn, le_natDegree_of_ne_zero (h ▸ hz), h⟩
  rcases le_or_gt z 1 with hz1 | hz1
  · obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 1 - z)
    rcases Nat.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
    · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 1) ⟨a, by omega⟩).2.1
      exact ⟨n, i, hn, by rw [h]; push_cast; omega⟩
    · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u) ⟨a, ha⟩).1
      exact ⟨n, i, hn, by rw [h]; omega⟩
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  rcases Nat.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 1)
      ⟨a, by omega⟩).2.2.1
    exact ⟨n, i, hn, by rw [h]; push_cast; ring⟩
  · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 2)
      ⟨a + 1, by omega⟩).2.2.2
    exact ⟨n, i, hn, by rw [h]; push_cast; ring⟩

/-- *Unbounded coefficients*: for every bound {lean}`B` some $`\Phi_n`, $`n \ge 1`, has a
coefficient of absolute value greater than {lean}`B`. -/
theorem exists_lt_abs_coeff_cyclotomic (B : ℤ) :
    ∃ n i : ℕ, 0 < n ∧ B < |(cyclotomic n ℤ).coeff i| := by
  obtain ⟨n, i, hn, -, h⟩ := exists_coeff_cyclotomic_eq (|B| + 1)
  refine ⟨n, i, hn, ?_⟩
  rw [h, abs_of_nonneg (by positivity)]
  have := le_abs_self B
  omega

end Polynomial
