/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.SelbergSieve
import scripts.DocRoles

set_option doc.verso true

/-!
# The truncated remainder mass of a sieve

For a Mathlib bounding sieve with sifting product $`P`, approximate mass $`X`, density $`\nu` and
remainders $`R_d = A_d - \nu(d) X`, the remainder mass below a real cutoff $`D` is
$`\sum_{d \mid P, d < D} |R_d|`, the sum over the positive divisors of $`P` strictly below $`D`. It
is the error term of a combinatorial sieve whose coefficients are bounded and supported on $`d < D`,
such as Brun's sieve: for coefficients $`c` with $`|c(d)| \le L` the error
{forward_lean (ns := BoundingSieve)}`errSum c` is at most $`L \cdot \operatorname{remainderMass}(D)`
({forward}`BoundingSieve.errSum_le_mul_remainderMass`). Combined with Mathlib's
{name}`BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius`, this bounds the sifted sum $`S`
above by its main term plus $`L \cdot \operatorname{remainderMass}(D)` for upper bound coefficients.

The cutoff is strict, every divisor including $`d = 1` contributes once $`D > 1`, and no
normalization $`X = A_1` is assumed, so the remainder $`R_1 = A_1 - X` is retained. Signed
cancellation between remainders plays no role.

## Main definitions

* {forward_lean}`BoundingSieve.remainderMass s D`: the sum $`\sum_{d \mid P, d < D} |R_d|`.

## Main results

* {forward}`BoundingSieve.remainderMass_nonneg`, {forward}`BoundingSieve.remainderMass_mono`: the
  remainder mass is nonnegative and monotone in the cutoff.
* {forward}`BoundingSieve.remainderMass_eq_zero_of_le_one`: it vanishes for $`D \le 1`.
* {forward}`BoundingSieve.abs_rem_le_remainderMass`: each $`|R_d|` with $`d \mid P` and $`d < D` is
  at most the remainder mass.
* {forward}`BoundingSieve.remainderMass_congr`: it depends only on the sifting product and the
  remainders at its divisors.
* {forward}`BoundingSieve.errSum_le_mul_remainderMass`: coefficients $`c` with $`|c(d)| \le L` for
  $`d < D` and $`c(d) = 0` for $`d \ge D` have error
  $`\operatorname{errSum}(c) \le L \cdot \operatorname{remainderMass}(D)`.

## References

* K. S. Kedlaya, _Notes on analytic number theory_, Chapter 12, §12.2: the remainder sum
  $`R(x, y)` and the error estimate for Brun's coefficients.
-/

public section

open Finset

namespace BoundingSieve

variable (s : BoundingSieve) {D : ℝ}

/-- The remainder mass of a sieve below a real cutoff {lean}`D`: the sum
$`\sum_{d \mid P, d < D} |R_d|` of the absolute remainders over the positive divisors of the sifting
product strictly below {lean}`D`. -/
noncomputable def remainderMass (D : ℝ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |s.rem d|

/-- The defining formula of {name}`BoundingSieve.remainderMass`. -/
theorem remainderMass_def (D : ℝ) :
    s.remainderMass D =
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |s.rem d| :=
  (rfl)

/-- The remainder mass is nonnegative. -/
theorem remainderMass_nonneg (D : ℝ) : 0 ≤ s.remainderMass D :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The remainder mass is monotone in the cutoff. -/
theorem remainderMass_mono : Monotone s.remainderMass := fun _ _ hDE ↦
  sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
    obtain ⟨hd, hdD⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨hd, hdD.trans_le hDE⟩) fun _ _ _ ↦ abs_nonneg _

/-- The remainder mass vanishes below the cutoff one: every positive divisor is at least one. -/
theorem remainderMass_eq_zero_of_le_one (hD : D ≤ 1) : s.remainderMass D = 0 := by
  refine sum_eq_zero fun d hd ↦ ?_
  obtain ⟨hd, hdD⟩ := mem_filter.1 hd
  have h1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_mem_divisors hd)
  linarith

/-- Each absolute remainder at a divisor of the sifting product below the cutoff is at most the
remainder mass. -/
theorem abs_rem_le_remainderMass {d : ℕ} (hd : d ∣ s.prodPrimes) (hdD : (d : ℝ) < D) :
    |s.rem d| ≤ s.remainderMass D :=
  (remainderMass_def s D).symm ▸ single_le_sum (f := fun d ↦ |s.rem d|) (fun _ _ ↦ abs_nonneg _)
    (mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd, s.prodPrimes_ne_zero⟩, hdD⟩)

/-- The remainder mass depends only on the sifting product and the remainders at its divisors. -/
theorem remainderMass_congr {t : BoundingSieve} (hP : s.prodPrimes = t.prodPrimes)
    (hrem : ∀ d, d ∣ s.prodPrimes → s.rem d = t.rem d) (D : ℝ) :
    s.remainderMass D = t.remainderMass D := by
  rw [remainderMass_def, remainderMass_def, hP]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [hrem d (hP ▸ Nat.dvd_of_mem_divisors (mem_filter.1 hd).1)]

/-- *The error of bounded truncated coefficients.* If the coefficients {lean}`c` vanish on the
divisors $`d \ge D` of the sifting product and satisfy $`|c(d)| \le L` on its divisors $`d < D`,
then
$`\operatorname{errSum}(c) = \sum_{d \mid P} |c(d)| |R_d| \le L \cdot \sum_{d \mid P, d < D} |R_d|`.
-/
theorem errSum_le_mul_remainderMass {c : ℕ → ℝ} {L : ℝ}
    (hsupp : ∀ d, d ∣ s.prodPrimes → D ≤ d → c d = 0)
    (hc : ∀ d, d ∣ s.prodPrimes → (d : ℝ) < D → |c d| ≤ L) :
    s.errSum c ≤ L * s.remainderMass D := by
  rw [errSum, ← sum_filter_add_sum_filter_not _ fun d : ℕ ↦ (d : ℝ) < D, remainderMass_def,
    mul_sum]
  rw [sum_eq_zero (s := s.prodPrimes.divisors.filter fun d : ℕ ↦ ¬(d : ℝ) < D) fun d hd ↦ by
    obtain ⟨hd, hdD⟩ := mem_filter.1 hd
    simp [hsupp d (Nat.dvd_of_mem_divisors hd) (not_lt.1 hdD)], add_zero]
  refine sum_le_sum fun d hd ↦ ?_
  obtain ⟨hd, hdD⟩ := mem_filter.1 hd
  exact mul_le_mul_of_nonneg_right (hc d (Nat.dvd_of_mem_divisors hd) hdD) (abs_nonneg _)

end BoundingSieve
