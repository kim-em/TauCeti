/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.NumberTheory.Padics.Basic
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Basic

set_option doc.verso true

/-!
# Taylor bounds for the difference between a scalar and a dilation

For the negative logarithm $`g` of a normalized even theta function, the positive-degree
coefficients of $`g''` are those of the translated elliptic coordinate. Bounds on these coefficients
give low-degree bounds for $`qg(z) - g(\pi z)`. In the inert case $`q = p^2` and $`\pi = p`, the
quadratic coefficient cancels exactly. In the ramified case $`q = p` and $`|\pi|^2 = |p|`, it is
controlled separately.

The theta application is from the source's lemma bounding the coefficients of the scaled negative
logarithm of theta minus its rescaling in
[New/Derivatives/FormalGroup/FrobeniusCongruence.lean][FrobeniusCongruence] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).

[FrobeniusCongruence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean
-/

public section

namespace PowerSeries

section Seminormed

variable {K : Type*} [SeminormedCommRing K]

variable [IsUltrametricDist K] in
/-- In degree $`n \ge m`, subtracting the dilation by {lean}`π` from multiplication by {lean}`c`
scales the coefficient norm by at most $`\|\pi\|^m` when $`\|\pi\| \le 1` and
$`\|c\| \le \|\pi\|^m`. -/
theorem norm_coeff_smul_sub_rescale_le (g : K⟦X⟧) {c π : K} {m n : ℕ}
    (hc : ‖c‖ ≤ ‖π‖ ^ m) (hπ : ‖π‖ ≤ 1) (hmn : m ≤ n) :
    ‖coeff n (c • g - rescale π g)‖ ≤ ‖π‖ ^ m * ‖coeff n g‖ := by
  simp only [map_sub, coeff_smul, coeff_rescale, smul_eq_mul]
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  · calc
      ‖π ^ n * coeff n g‖ ≤ ‖π‖ ^ n * ‖coeff n g‖ := by
        simpa only [mul_comm] using TauCeti.norm_mul_pow_le (coeff n g) π n
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg _) hπ hmn) (norm_nonneg _)

variable [NormMulClass K] [IsUltrametricDist K]

/-- The $`n+2` coefficient of a scalar-minus-dilation difference is bounded by $`\|\pi\|` times the
norm of the second derivative's {lean}`n` coefficient, provided $`\|c\| \le \|\pi\|^2` and the
product of the two consecutive denominators has norm at least $`\|\pi\|`. -/
theorem norm_coeff_add_two_smul_sub_rescale_le (g : K⟦X⟧) {c π : K} {n : ℕ}
    (hc : ‖c‖ ≤ ‖π‖ ^ 2) (hden : ‖π‖ ≤ ‖(((n + 1) * (n + 2) : ℕ) : K)‖) :
    ‖coeff (n + 2) (c • g - rescale π g)‖ ≤ ‖π‖ * ‖coeff n (derivative (derivative g))‖ := by
  have hπ : ‖π‖ ≤ 1 := hden.trans <| TauCeti.norm_le_one_of_normOneClass fun _ ↦
    IsUltrametricDist.norm_natCast_le_one K _
  have hcoeff : coeff n (derivative (derivative g)) =
      (((n + 1) * (n + 2) : ℕ) : K) * coeff (n + 2) g := by
    simp only [coeff_derivative, Nat.add_assoc, Nat.reduceAdd]
    push_cast
    ring
  refine (g.norm_coeff_smul_sub_rescale_le hc hπ (by omega)).trans ?_
  rw [hcoeff, norm_mul, pow_two, mul_assoc]
  gcongr

end Seminormed

section Padic

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- In the inert-prime dilation $`z \mapsto pz`, coefficients of $`p^2g(z) - g(pz)` below degree
$`p^2` are bounded by $`\|p\|` if {lean}`g` starts in degree two and the relevant positive-degree
coefficients of $`g''` are integral. No bound on the quadratic coefficient of {lean}`g` is needed.
-/
theorem norm_coeff_prime_sq_smul_sub_rescale_le (g : K⟦X⟧) (hg : X ^ 2 ∣ g)
    (hD : ∀ k, 0 < k → k + 2 < p ^ 2 → ‖coeff k (derivative (derivative g))‖ ≤ 1)
    {n : ℕ} (hn : n < p ^ 2) :
    ‖coeff n ((p : K) ^ 2 • g - rescale (p : K) g)‖ ≤ ‖(p : K)‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  by_cases hn₂ : n < 2
  · simp [coeff_rescale, X_pow_dvd_iff.mp hg n hn₂]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [coeff_rescale]
  refine (g.norm_coeff_add_two_smul_sub_rescale_le (norm_pow _ _).le ?_).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hD k hk hn))
  exact TauCeti.norm_natCast_p_le_norm_natCast_mul_succ_of_lt_sq (K := K) (Nat.succ_pos k) hn

/-- In the ramified-prime case $`\|\pi\|^2 = \|p\|`, coefficients of $`pg(z) - g(\pi z)` below
degree {lean}`p` are bounded by $`\|\pi\|` if {lean}`g` starts in degree two, the positive-degree
coefficients of $`g''` in degrees $`k` with $`k + 2 < p` are integral, and
{lean}`‖π‖ * ‖coeff 2 g‖ ≤ 1` when $`p > 2`. -/
theorem norm_coeff_prime_smul_sub_rescale_le (g : K⟦X⟧) (hg : X ^ 2 ∣ g) {π : K}
    (hπ : ‖π‖ ^ 2 = ‖(p : K)‖) (h₂ : 2 < p → ‖π‖ * ‖coeff 2 g‖ ≤ 1)
    (hD : ∀ k, 0 < k → k + 2 < p → ‖coeff k (derivative (derivative g))‖ ≤ 1)
    {n : ℕ} (hn : n < p) :
    ‖coeff n ((p : K) • g - rescale π g)‖ ≤ ‖π‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hp : p.Prime := Fact.out
  have hπ₁ : ‖π‖ ≤ 1 := by
    have hb := IsUltrametricDist.norm_natCast_le_one K p
    nlinarith [norm_nonneg π]
  by_cases hn₂ : n < 2
  · simp [coeff_rescale, X_pow_dvd_iff.mp hg n hn₂]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · have hb := g.norm_coeff_smul_sub_rescale_le hπ.ge hπ₁ (le_refl 2)
    simpa only [zero_add, Nat.cast_smul_eq_nsmul] using hb.trans (by
      simpa only [pow_two, mul_assoc, mul_one] using
        mul_le_mul_of_nonneg_left (h₂ hn) (norm_nonneg π))
  refine (g.norm_coeff_add_two_smul_sub_rescale_le hπ.ge ?_).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hD k hk hn))
  rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Nat.cast_mul, norm_mul,
    Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_of_lt_prime (by omega) (by omega) hp),
    Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_of_lt_prime (by omega) hn hp), mul_one]
  exact hπ₁

end Padic

end PowerSeries
