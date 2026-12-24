/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility from divisibility of all powers up to a fixed factor

If $`d^{m + 1}` divides $`c \cdot i^{m + 1}` for every $`m`, with $`c` nonzero, then $`d` divides
$`i`. At each prime $`p` the hypothesis gives $`(m + 1) v_p(d) \le v_p(c) + (m + 1) v_p(i)`, and for
$`m + 1 > v_p(c)` this forces $`v_p(d) \le v_p(i)`. The fixed factor $`c` is thus washed out by
taking powers. This is how the tensor-power argument turns $`\chi(1)^m \mid |Z| \cdot |H : Z|^m` for
all $`m` into $`\chi(1) \mid |H : Z|`.

## Main results

* {forward}`Nat.dvd_of_forall_pow_dvd_mul_pow`: if $`d^{m + 1} \mid c \cdot i^{m + 1}` for every
  $`m`, with $`c \ne 0`, then $`d \mid i`.
* {forward}`Nat.pow_dvd_of_pow_add_dvd_mul`: if $`\mathcal{l}^{n + d} \mid d \cdot e` with
  $`d \ne 0`, then $`\mathcal{l}^n \mid e`.
-/

public section

namespace Nat

/-- *A fixed factor does not survive taking powers.* If $`d^{m + 1}` divides $`c \cdot i^{m + 1}`
for every $`m`, with {lean}`c` nonzero, then {lean}`d` divides {lean}`i`: for each prime the
exponent in {lean}`d` exceeds that in {lean}`i` by at most $`v_p(c) / (m + 1)`. -/
theorem dvd_of_forall_pow_dvd_mul_pow {d c i : ℕ} (hc : c ≠ 0)
    (h : ∀ m : ℕ, d ^ (m + 1) ∣ c * i ^ (m + 1)) : d ∣ i := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact dvd_zero d
  rcases eq_or_ne d 0 with rfl | hd
  · -- `0 ∣ c * i` would force `i = 0`
    simpa [hc, hi] using h 0
  rw [← factorization_le_iff_dvd hd hi]
  intro p
  have hm := (factorization_le_iff_dvd (pow_ne_zero _ hd)
    (mul_ne_zero hc (pow_ne_zero _ hi))).mpr (h (c.factorization p)) p
  rw [factorization_mul hc (pow_ne_zero _ hi), factorization_pow, factorization_pow] at hm
  simp only [smul_apply, smul_eq_mul, add_apply] at hm
  by_contra hlt
  nlinarith [not_le.mp hlt]

/-- *A fixed factor is absorbed by its own size.* If $`\mathcal{l}^{n + d} \mid d \cdot e` with
$`d \ne 0`, then $`\mathcal{l}^n \mid e`: at each prime $`p`, the exponent of $`p` in {lean}`d` is
less than {lean}`d`. -/
theorem pow_dvd_of_pow_add_dvd_mul {ℓ n d e : ℕ} (hd : d ≠ 0)
    (h : ℓ ^ (n + d) ∣ d * e) : ℓ ^ n ∣ e := by
  rcases eq_or_ne e 0 with rfl | he
  · exact dvd_zero _
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [zero_pow (by omega), zero_dvd_iff, mul_eq_zero] at h
    exact absurd (h.resolve_left hd) he
  rw [← factorization_le_iff_dvd (pow_ne_zero _ hℓ) he]
  rw [← factorization_le_iff_dvd (pow_ne_zero _ hℓ) (mul_ne_zero hd he)] at h
  intro p
  have hp := h p
  have hdp := factorization_lt p hd
  simp only [factorization_pow, factorization_mul hd he, smul_apply, smul_eq_mul,
    add_apply] at hp ⊢
  rcases eq_zero_or_pos (ℓ.factorization p) with h0 | h0
  · simp [h0]
  nlinarith

end Nat
