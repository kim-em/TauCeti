/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Siegel's divisor sum for $`\zeta_F(-1)`

For a real quadratic field $`F` of discriminant $`D`, Siegel's formula expresses the value at $`-1`
of the Dedekind zeta function as a finite divisor sum,
$`\zeta_F(-1) = \frac{1}{60} \sum \sigma_1((D - b^2) / 4)`, the sum running over the integers $`b`
with $`b^2 < D` and $`b \equiv D \pmod 2`. Twice this value is the volume of the quotient of
$`\mathbb{H} \times \mathbb{H}` by $`\operatorname{PSL}_2(\mathcal{O}_F)`, the main term of
Hirzebruch's formulas for the Euler number and the self-intersection of the canonical class of a
Hilbert modular surface.

This file defines the two sides of the arithmetic half of that formula: the natural number
{forward_lean}`TauCeti.HilbertModular.siegelDivisorSum D` and the rational number
{forward_lean}`TauCeti.HilbertModular.siegelZetaMinusOne D`, which is that sum divided by $`60`. It
proves that the divisor sum is positive exactly when $`D \ge 4`, so the Siegel value is positive for
every fundamental discriminant $`D > 1` and vanishes at $`D = 1`, and computes the values of the
Siegel sum for the first fourteen real quadratic discriminants.

For a discriminant $`D \equiv 0, 1 \pmod 4` the integer division in $`(D - b^2) / 4` is exact, since
$`b^2 \equiv D \pmod 4` when $`b \equiv D \pmod 2`.

The identification of {forward_lean (ns := TauCeti.HilbertModular)}`siegelZetaMinusOne D` with
$`\zeta_F(-1)` is the theorem of Siegel and Zagier, which is not proved here. Its analytic side is
{name (scope := "TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic")}`TauCeti.LFunctions.dedekindZetaC_neg_one`,
which computes $`\zeta_F(-1) = B_2,\chi_D / 24` through the generalized Bernoulli number of the
quadratic character of $`F`; what remains is the identity
$`B_2,\chi_D / 24 = \operatorname{siegelZetaMinusOne}(D)`.

## Main definitions

* {forward}`TauCeti.HilbertModular.siegelDivisorSum`:
  $`\sum_{b^2 < D, b \equiv D (2)} \sigma_1((D - b^2) / 4)`.
* {forward}`TauCeti.HilbertModular.siegelZetaMinusOne`: the same sum divided by $`60`.

## Main results

* {forward}`TauCeti.HilbertModular.siegelDivisorSum_pos_iff`: the sum is positive iff $`4 \le D`.
* {forward}`TauCeti.HilbertModular.siegelZetaMinusOne_pos_iff`: the same for the Siegel value.
* {forward}`TauCeti.HilbertModular.siegelZetaMinusOne_five` and the following values:
  $`1/30, 1/12, 1/6, 1/6, 1/3, 1/3, 1/2, 2/3, 1/2, 1, 5/6, 7/6, 4/3, 7/6` at
  $`D = 5, 8, 12, 13, 17, 21, 24, 28, 29, 33, 37, 40, 41, 44`.

## References

* C. L. Siegel, _Berechnung von Zetafunktionen an ganzzahligen Stellen_, Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II (1969), 87–102.
* D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic
  field*, Enseign. Math. (2) *22* (1976), 55–95, §3.
* G. van der Geer, _Hilbert Modular Surfaces_, Springer (1988), Chapter IV, §2.
-/

public section

open ArithmeticFunction

namespace TauCeti.HilbertModular

/-- The finite set of integers $`b` with $`b^2 < D` and $`b \equiv D \pmod 2`, over which Siegel's
divisor sum runs. Every such $`b` satisfies $`|b| \le D`, so the set is cut out of $`[-D, D]`. -/
def siegelIndexSet (D : ℕ) : Finset ℤ :=
  (Finset.Icc (-(D : ℤ)) D).filter fun b ↦ b ^ 2 < D ∧ b % 2 = D % 2

/-- *Siegel's divisor sum* $`\sum_{b^2 < D,\ b \equiv D \pmod 2} \sigma_1((D - b^2) / 4)`. Siegel's
formula identifies it with $`60 \zeta_F(-1)` for a real quadratic field $`F` of discriminant
{lean}`D`. The division by $`4` is integer division, which is exact when $`D \equiv 0, 1 \pmod 4`.
-/
def siegelDivisorSum (D : ℕ) : ℕ :=
  ∑ b ∈ siegelIndexSet D, sigma 1 (((D : ℤ) - b ^ 2) / 4).toNat

/-- *Siegel's value* $`\frac{1}{60} \sum_{b^2 < D,\ b \equiv D \pmod 2} \sigma_1((D - b^2) / 4)`.
Siegel's formula identifies it with $`\zeta_F(-1)` for a real quadratic field $`F` of discriminant
{lean}`D`. -/
def siegelZetaMinusOne (D : ℕ) : ℚ :=
  siegelDivisorSum D / 60

@[simp]
theorem mem_siegelIndexSet {D : ℕ} {b : ℤ} :
    b ∈ siegelIndexSet D ↔ b ^ 2 < D ∧ b % 2 = D % 2 := by
  rw [siegelIndexSet, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hb, -⟩
  constructor <;> nlinarith [sq_nonneg (b + 1), sq_nonneg (b - 1)]

theorem siegelDivisorSum_def (D : ℕ) :
    siegelDivisorSum D = ∑ b ∈ siegelIndexSet D, sigma 1 (((D : ℤ) - b ^ 2) / 4).toNat := (rfl)

theorem siegelZetaMinusOne_def (D : ℕ) : siegelZetaMinusOne D = siegelDivisorSum D / 60 := (rfl)

/-- The Siegel value has denominator dividing $`60`: sixty times it is the natural number
{lean}`TauCeti.HilbertModular.siegelDivisorSum D`. -/
@[simp]
theorem sixty_mul_siegelZetaMinusOne (D : ℕ) :
    60 * siegelZetaMinusOne D = siegelDivisorSum D := by
  rw [siegelZetaMinusOne_def]
  ring

/-- The Siegel value is nonnegative. -/
theorem siegelZetaMinusOne_nonneg (D : ℕ) : 0 ≤ siegelZetaMinusOne D := by
  rw [siegelZetaMinusOne_def]
  positivity

/-- *Siegel's divisor sum is positive exactly from $`D = 4` on*; it vanishes for $`D \le 3`. -/
theorem siegelDivisorSum_pos_iff {D : ℕ} : 0 < siegelDivisorSum D ↔ 4 ≤ D := by
  rw [siegelDivisorSum_def]
  constructor
  · intro h
    by_contra hD
    obtain ⟨b, hb, hpos⟩ := Finset.exists_lt_of_sum_lt (s := siegelIndexSet D)
      (f := fun _ ↦ 0) (by simpa using h)
    rw [mem_siegelIndexSet] at hb
    have : ((D : ℤ) - b ^ 2) / 4 = 0 := by
      have := sq_nonneg b
      omega
    simp [this] at hpos
  · intro hD
    -- the summand at `b = D mod 2` is already positive
    obtain ⟨b, hb, hpos⟩ : ∃ b ∈ siegelIndexSet D, 0 < ((D : ℤ) - b ^ 2) / 4 := by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' D
      · exact ⟨0, mem_siegelIndexSet.mpr (by push_cast; omega), by push_cast; omega⟩
      · exact ⟨1, mem_siegelIndexSet.mpr (by push_cast; omega), by push_cast; omega⟩
    have hb' : (((D : ℤ) - b ^ 2) / 4).toNat ≠ 0 := by omega
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨b, hb, sigma_pos 1 _ hb'⟩

/-- The Siegel value is positive exactly when $`4 \le D`. In particular it is positive for every
fundamental discriminant $`D > 1`, while {lean}`siegelZetaMinusOne 1 = 0`. -/
theorem siegelZetaMinusOne_pos_iff {D : ℕ} : 0 < siegelZetaMinusOne D ↔ 4 ≤ D := by
  rw [siegelZetaMinusOne_def, ← siegelDivisorSum_pos_iff, div_pos_iff_of_pos_right (by norm_num),
    Nat.cast_pos]

/-! ### Values at the first real quadratic discriminants -/

/-- At $`D = 5` the integers $`b = \pm1` contribute $`\sigma_1(1) + \sigma_1(1) = 2`, giving the
Siegel value $`1/30` of $`\zeta_{\mathbb{Q}(\sqrt{5})}(-1)`. -/
theorem siegelZetaMinusOne_five : siegelZetaMinusOne 5 = 1 / 30 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 5 = 2 by decide +kernel]
  norm_num

/-- At $`D = 8` the integers $`b = 0, \pm2` contribute
$`\sigma_1(2) + \sigma_1(1) + \sigma_1(1) = 5`, giving the Siegel value $`1/12` of
$`\zeta_{\mathbb{Q}(\sqrt{2})}(-1)`. -/
theorem siegelZetaMinusOne_eight : siegelZetaMinusOne 8 = 1 / 12 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 8 = 5 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_twelve : siegelZetaMinusOne 12 = 1 / 6 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 12 = 10 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_thirteen : siegelZetaMinusOne 13 = 1 / 6 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 13 = 10 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_seventeen : siegelZetaMinusOne 17 = 1 / 3 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 17 = 20 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_twentyOne : siegelZetaMinusOne 21 = 1 / 3 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 21 = 20 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_twentyFour : siegelZetaMinusOne 24 = 1 / 2 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 24 = 30 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_twentyEight : siegelZetaMinusOne 28 = 2 / 3 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 28 = 40 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_twentyNine : siegelZetaMinusOne 29 = 1 / 2 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 29 = 30 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_thirtyThree : siegelZetaMinusOne 33 = 1 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 33 = 60 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_thirtySeven : siegelZetaMinusOne 37 = 5 / 6 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 37 = 50 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_forty : siegelZetaMinusOne 40 = 7 / 6 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 40 = 70 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_fortyOne : siegelZetaMinusOne 41 = 4 / 3 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 41 = 80 by decide +kernel]
  norm_num

theorem siegelZetaMinusOne_fortyFour : siegelZetaMinusOne 44 = 7 / 6 := by
  rw [siegelZetaMinusOne_def, show siegelDivisorSum 44 = 70 by decide +kernel]
  norm_num

end TauCeti.HilbertModular
