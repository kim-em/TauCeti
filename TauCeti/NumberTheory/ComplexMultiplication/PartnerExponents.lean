/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.NumberTheory.LegendreSymbol.NegOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The valuation of $`\pi_p` and the partner exponents at a prime

Let $`d` be a prime and $`\chi = (\cdot / d)` the Legendre symbol $`\operatorname{legendreSym}(d)`.
At a natural number $`p`, the theta-function estimates of $`\mathbb{Q}(\sqrt{-}d)` and the local
prime sums of the Legendre symbol modulo $`d` use the same weight and the same exponents of $`p`:

* $`\operatorname{piPrimeValuation}(d, p) = v(\pi_p)`: the weight $`1 / 2` if $`p = d` and $`1`
  otherwise. For a prime $`p`, it is the valuation of the number $`\pi_p`
  ({name (scope := "TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime")}`TauCeti.ComplexMultiplication.piPrime`)
  normalised by $`v(p) = 1`.
* {forward}`TauCeti.ComplexMultiplication.partnerExponents` $`d`, $`p` $`= I_p^\circ`: all
  $`e \ge 0` if $`p = d`, the odd $`e \ge 0` if $`(p / d) = -1`, and no $`e` otherwise;
  {forward}`TauCeti.ComplexMultiplication.positivePartnerExponents` $`d`, $`p` $`= I_p` is its
  subset of positive exponents.

This file computes the two exponent sets in the three cases.

## Main definitions

* {forward}`TauCeti.ComplexMultiplication.piPrimeValuation`,
  {forward}`TauCeti.ComplexMultiplication.partnerExponents`,
  {forward}`TauCeti.ComplexMultiplication.positivePartnerExponents`.

## References

* The definitions follow the formal proof in the folder grh of https://github.com/lsernau/grh-lean
  at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  [src/Lib/CM/FormalGroup/PrimeNotation.lean][PrimeNotation] (New.piPrimeValuation,
  New.partnerExponents, New.positivePartnerExponents).

[PrimeNotation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/PrimeNotation.lean
-/

public section

namespace TauCeti.ComplexMultiplication

variable (d p : ℕ)

/-- $`v(\pi_p)`: the weight $`1 / 2` if $`p = d` and $`1` otherwise. For a prime {lean}`p`, it is
the valuation of $`\pi_p` at {lean}`p` normalised by $`v(p) = 1`
({name (scope := "TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime")}`TauCeti.ComplexMultiplication.norm_map_piPrime`).
-/
noncomputable def piPrimeValuation : ℝ := if p = d then 1 / 2 else 1

section Valuation

variable {d p}

theorem piPrimeValuation_def : piPrimeValuation d p = if p = d then 1 / 2 else 1 := by
  rw [piPrimeValuation]

@[simp] theorem piPrimeValuation_self : piPrimeValuation d d = 1 / 2 := by
  simp [piPrimeValuation]

theorem piPrimeValuation_of_ne (h : p ≠ d) : piPrimeValuation d p = 1 := by
  simp [piPrimeValuation, h]

theorem piPrimeValuation_pos : 0 < piPrimeValuation d p := by
  unfold piPrimeValuation
  split_ifs <;> norm_num

theorem piPrimeValuation_le_one : piPrimeValuation d p ≤ 1 := by
  unfold piPrimeValuation
  split_ifs <;> norm_num

end Valuation

variable [Fact d.Prime]

/-- $`I_p^\circ`: all $`e` if $`p = d`, the odd $`e` if $`(p / d) = -1`, and no $`e` otherwise. -/
def partnerExponents : Set ℕ := {e | p = d ∨ legendreSym d p = -1 ∧ Odd e}

/-- $`I_p`: the positive elements of $`I_p^\circ`. -/
def positivePartnerExponents : Set ℕ := {e | e ∈ partnerExponents d p ∧ 0 < e}

variable {d p}

@[simp] theorem mem_partnerExponents_iff {e : ℕ} :
    e ∈ partnerExponents d p ↔ p = d ∨ legendreSym d p = -1 ∧ Odd e := by
  rw [partnerExponents, Set.mem_ofPred_eq]

@[simp] theorem mem_positivePartnerExponents_iff {e : ℕ} :
    e ∈ positivePartnerExponents d p ↔ e ∈ partnerExponents d p ∧ 0 < e := by
  rw [positivePartnerExponents, Set.mem_ofPred_eq]

/-- If $`I_p^\circ` is not empty, then $`1 < p`. -/
theorem one_lt_of_mem_partnerExponents {e : ℕ} (he : e ∈ partnerExponents d p) : 1 < p := by
  rcases mem_partnerExponents_iff.mp he with rfl | ⟨h, -⟩
  · exact (Fact.out : p.Prime).one_lt
  · exact two_le_of_legendreSym_eq_neg_one h

/-- $`I_p^\circ = \emptyset` when $`p \ne d` and $`(p / d) \ne -1`. -/
theorem partnerExponents_of_ne_of_legendreSym_ne_neg_one (h₁ : p ≠ d)
    (h₂ : legendreSym d p ≠ -1) : partnerExponents d p = ∅ := by
  ext e
  simp [mem_partnerExponents_iff, h₁, h₂]

/-- $`I_p = \emptyset` when $`p \ne d` and $`(p / d) \ne -1`. -/
theorem positivePartnerExponents_of_ne_of_legendreSym_ne_neg_one (h₁ : p ≠ d)
    (h₂ : legendreSym d p ≠ -1) : positivePartnerExponents d p = ∅ := by
  ext e
  simp [mem_positivePartnerExponents_iff, partnerExponents_of_ne_of_legendreSym_ne_neg_one h₁ h₂]

/-- $`I_p^\circ` is the set of odd exponents when $`(p / d) = -1`. -/
theorem partnerExponents_of_legendreSym_eq_neg_one (h : legendreSym d p = -1) :
    partnerExponents d p = {e | Odd e} := by
  ext e
  simp [mem_partnerExponents_iff, ne_of_legendreSym_eq_neg_one h, h]

/-- When $`(p / d) = -1`, the elements of $`I_p` are the odd exponents. -/
theorem mem_positivePartnerExponents_iff_odd (h : legendreSym d p = -1) {e : ℕ} :
    e ∈ positivePartnerExponents d p ↔ Odd e := by
  rw [mem_positivePartnerExponents_iff, partnerExponents_of_legendreSym_eq_neg_one h,
    Set.mem_ofPred_eq, and_iff_left_of_imp Odd.pos]

/-- When $`(p / d) = -1`, $`I_p` is the set of odd exponents $`2k + 1`; for
$`d \equiv 3 (\operatorname{mod}(4))` and a prime {lean}`p`, this is the case of {lean}`p` inert in
$`\mathbb{Q}(\sqrt{-}d)`. -/
theorem positivePartnerExponents_of_legendreSym_eq_neg_one (h : legendreSym d p = -1) :
    positivePartnerExponents d p = Set.range (fun k : ℕ ↦ 2 * k + 1) := by
  ext e
  rw [mem_positivePartnerExponents_iff_odd h, odd_iff_exists_bit1, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- $`I_d^\circ` is the set of all exponents in the ramified case $`p = d`. -/
@[simp] theorem partnerExponents_self : partnerExponents d d = Set.univ := by
  ext e
  simp [mem_partnerExponents_iff]

/-- For $`p = d`, $`I_p` is the set of exponents $`k + 1`. -/
theorem positivePartnerExponents_self :
    positivePartnerExponents d d = Set.range (fun k : ℕ ↦ k + 1) := by
  ext e
  rw [Nat.range_succ, mem_positivePartnerExponents_iff, partnerExponents_self]
  simp

end TauCeti.ComplexMultiplication
