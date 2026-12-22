/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# The coefficientwise quotient of an integer polynomial by an integer

For $`a \in \mathbb{Z}[X]` and $`c \in \mathbb{Z}`, the sum
{forward_lean (ns := Polynomial)}`∑ i ∈ (a : Polynomial ℤ).support, monomial i (a.coeff i / (c : ℤ))`
divides each coefficient of $`a` by $`c` (integer division, so
{forward_lean (ns := Polynomial)}`(a : Polynomial ℤ).coeff n / 0 = 0`).

## Main statements

* {forward}`Polynomial.coeff_sum_monomial_coeff_div`: the $`n`-th coefficient of this sum is
  {forward_lean (ns := Polynomial)}`(a : Polynomial ℤ).coeff n / (c : ℤ)`.
-/

public section

open Finset

namespace Polynomial

/-- The {lean}`n`-th coefficient of the coefficientwise quotient
{lean}`∑ i ∈ a.support, monomial i (a.coeff i / c)` of $`a \in \mathbb{Z}[X]` by {lean}`c` is
{lean}`a.coeff n / c`. -/
theorem coeff_sum_monomial_coeff_div (a : ℤ[X]) (c : ℤ) (n : ℕ) :
    (∑ i ∈ a.support, monomial i (a.coeff i / c)).coeff n = a.coeff n / c := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, mem_support_iff]
  split_ifs with hn
  · rfl
  · rw [not_not.1 hn, Int.zero_ediv]

end Polynomial
