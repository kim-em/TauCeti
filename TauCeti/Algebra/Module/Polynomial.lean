/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.RingTheory.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial modules

Elementary facts about modules over a polynomial ring $`k[X]`.

## Main results

* {forward}`LinearMap.map_smul_eq_sum_support_coeff_smul`: a $`k`-linear map on a $`k[X]`-module
  evaluates on $`a \cdot z` as a coefficient-weighted sum of the values on $`X^n \cdot z`.
* {forward}`LinearMap.map_X_pow_smul_smul_eq`: the values of such a functional on
  $`X^j \cdot a \cdot t`, when it is $`1` on $`X^n \cdot t` and $`0` on the other $`X^l \cdot t`.
-/

public section

open Polynomial

section EvaluateLinearMap

variable {k M N : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M] [Module k[X] M]
  [IsScalarTower k k[X] M]

namespace LinearMap

/-- A {lean}`k`-linear map on a $`k[X]`-module evaluates on $`a \cdot z` as the sum of the values on
$`X^n \cdot z`, weighted by the coefficients of {lean}`a`. -/
theorem map_smul_eq_sum_support_coeff_smul [AddCommMonoid N] [Module k N] (φ : M →ₗ[k] N)
    (a : k[X]) (z : M) :
    φ (a • z) = ∑ n ∈ a.support, a.coeff n • φ ((X ^ n : k[X]) • z) := by
  conv_lhs => rw [a.as_sum_support_C_mul_X_pow, Finset.sum_smul]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_smul, ← algebraMap_eq, algebraMap_smul, map_smul]

/-- If {lean}`φ` is $`1` on $`X^n \cdot t` and $`0` on the other $`X^l \cdot t`, then on
$`X^j \cdot a \cdot t` it reads off the coefficient {lean}`a.coeff (n - j)` when $`j \le n`, and is
$`0` otherwise. -/
theorem map_X_pow_smul_smul_eq (φ : M →ₗ[k] k) {n : ℕ} {t : M}
    (hφt : ∀ l : ℕ, φ ((X ^ l : k[X]) • t) = if l = n then 1 else 0) (a : k[X]) (j : ℕ) :
    φ ((X ^ j : k[X]) • a • t) = if j ≤ n then a.coeff (n - j) else 0 := by
  rw [smul_comm, map_smul_eq_sum_support_coeff_smul]
  simp_rw [← mul_smul, ← pow_add, hφt, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  split_ifs with hj
  · by_cases hc : a.coeff (n - j) = 0
    · refine (Finset.sum_eq_zero fun i hi ↦ ?_).trans hc.symm
      rw [Finset.mem_filter] at hi
      rwa [show i = n - j by omega]
    · rw [Finset.sum_eq_single_of_mem (n - j)
        (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, by omega⟩)]
      intro i hi hne
      rw [Finset.mem_filter] at hi
      omega
  · exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      omega

end LinearMap

end EvaluateLinearMap
