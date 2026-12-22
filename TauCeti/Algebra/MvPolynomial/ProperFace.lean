/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Algebra.BigOperators.ProperFace
public import TauCeti.Data.Finsupp.Multiset
import scripts.DocRoles

set_option doc.verso true

/-!
# Proper-face polynomials

For a finite index type $`\iota` and coefficients $`c : \operatorname{Finset}(\iota) \to R`, the
_proper-face polynomial_ $`\sum_{s \subsetneq \iota} C(c_s) \prod_{i \in s} X_i` is the
{name}`MvPolynomial` whose evaluation is the proper-face sum {name}`TauCeti.properFaceSum` applied
to $`c`. Its monomials are the squarefree monomials $`\prod_{i \in s} X_i` for proper subsets $`s`,
so the top monomial $`\prod_i X_i` is missing.

## Main definitions

* {forward}`TauCeti.properFacePolynomial` applied to $`c`: the proper-face polynomial.

## Main results

* {forward}`TauCeti.eval_properFacePolynomial`: evaluation gives the proper-face sum.
* {forward}`TauCeti.properFacePolynomial_eq_properFaceSum`: the polynomial is the proper-face sum of
  the constants {name}`MvPolynomial.C` applied to $`c(s)` at the variables $`X`; the linearity
  lemmas below follow from this.
* {forward}`TauCeti.properFacePolynomial_add`, {forward}`TauCeti.properFacePolynomial_smul`,
  {forward}`TauCeti.properFacePolynomial_sum`: linearity in the coefficients.
* {forward}`TauCeti.coeff_properFacePolynomial`,
  {forward}`TauCeti.coeff_sum_single_properFacePolynomial`,
  {forward}`TauCeti.coeff_sum_univ_single_properFacePolynomial`: the coefficients; in particular the
  top monomial has coefficient zero.
* {forward}`TauCeti.totalDegree_properFacePolynomial_le`,
  {forward}`TauCeti.degreeOf_properFacePolynomial_le`: total degree at most $`|\iota| - 1` and
  degree at most one in each variable.

## References

* Weibo Fu, _Sharp bounds for multiplicities of Bianchi modular forms_, Ann. of Math. 200
  (2024), 123–152; arXiv:2201.11190, Theorem 1.2, Theorem 1.4 and §§6–7.
-/

public section

namespace TauCeti

open Finset MvPolynomial

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- The {name}`MvPolynomial` $`\sum_{s \subsetneq \iota} C(c_s) \prod_{i \in s} X_i` whose
evaluation is the proper-face sum {lean}`properFaceSum c`. -/
noncomputable def properFacePolynomial (c : Finset ι → R) : MvPolynomial ι R :=
  ∑ s ∈ (univ : Finset ι).ssubsets, C (c s) * ∏ i ∈ s, X i

theorem properFacePolynomial_def (c : Finset ι → R) :
    properFacePolynomial c = ∑ s ∈ (univ : Finset ι).ssubsets, C (c s) * ∏ i ∈ s, X i := by
  rw [properFacePolynomial]

@[simp]
theorem eval_properFacePolynomial (c : Finset ι → R) (x : ι → R) :
    eval x (properFacePolynomial c) = properFaceSum c x := by
  simp [properFacePolynomial, properFaceSum_def]

/-- The proper-face polynomial is the proper-face sum of the constant coefficients
{name}`MvPolynomial.C` applied to $`c(s)` evaluated at the variables {name}`X`. -/
theorem properFacePolynomial_eq_properFaceSum (c : Finset ι → R) :
    properFacePolynomial c = properFaceSum (fun s ↦ C (c s)) X := by
  rw [properFacePolynomial_def, properFaceSum_def]

@[simp]
theorem properFacePolynomial_zero : properFacePolynomial (0 : Finset ι → R) = 0 := by
  simp [properFacePolynomial_eq_properFaceSum, ← Pi.zero_def]

@[simp]
theorem properFacePolynomial_add (c d : Finset ι → R) :
    properFacePolynomial (c + d) = properFacePolynomial c + properFacePolynomial d := by
  simp only [properFacePolynomial_eq_properFaceSum, ← properFaceSum_add]
  congr 1
  ext s : 1
  simp

@[simp]
theorem properFacePolynomial_smul (a : R) (c : Finset ι → R) :
    properFacePolynomial (a • c) = a • properFacePolynomial c := by
  rw [properFacePolynomial_eq_properFaceSum, properFacePolynomial_eq_properFaceSum, smul_eq_C_mul,
    ← properFaceSum_smul]
  congr 1
  ext s : 1
  simp

@[simp]
theorem properFacePolynomial_sum {α : Type*} (t : Finset α) (c : α → Finset ι → R) :
    properFacePolynomial (∑ j ∈ t, c j) = ∑ j ∈ t, properFacePolynomial (c j) := by
  simp only [properFacePolynomial_eq_properFaceSum, ← properFaceSum_sum]
  congr 1
  ext s : 1
  simp

/-- A single coefficient at a proper subset {lean}`s` contributes exactly
$`C(a) \prod_{i \in s} X_i`; at the full subset it contributes nothing. -/
theorem properFacePolynomial_single (s : Finset ι) (a : R) :
    properFacePolynomial (Pi.single s a) = if s = univ then 0 else C a * ∏ i ∈ s, X i := by
  rw [properFacePolynomial_eq_properFaceSum, ← properFaceSum_single]
  congr 1
  ext t : 1
  simp only [Pi.single_apply, apply_ite C, C_0]

/-- The coefficient at the full subset does not affect the proper-face polynomial. -/
@[simp]
theorem properFacePolynomial_update_univ (c : Finset ι → R) (a : R) :
    properFacePolynomial (Function.update c univ a) = properFacePolynomial c := by
  rw [properFacePolynomial_eq_properFaceSum, properFacePolynomial_eq_properFaceSum,
    ← properFaceSum_update_univ (fun s ↦ C (c s)) (C a)]
  congr 1
  ext t : 1
  simp only [Function.update_apply, apply_ite C]

/-- The coefficient of a monomial {lean}`m` in a proper-face polynomial is the sum of the
coefficients $`c_s` over the proper subsets $`s` with $`m = \sum_{i \in s} e_i`. -/
theorem coeff_properFacePolynomial (m : ι →₀ ℕ) (c : Finset ι → R) :
    (properFacePolynomial c).coeff m =
      ∑ s ∈ (univ : Finset ι).ssubsets with ∑ i ∈ s, Finsupp.single i 1 = m, c s := by
  simp only [properFacePolynomial, coeff_sum, X, ← monomial_sum_index, coeff_monomial,
    sum_filter]
  exact sum_congr rfl fun _ _ ↦ if_congr eq_comm rfl rfl

/-- The coefficient of the squarefree monomial $`\prod_{i \in s} X_i` in a proper-face polynomial is
$`c_s` for a proper subset {lean}`s` and zero for {lean}`s = univ`. -/
theorem coeff_sum_single_properFacePolynomial (s : Finset ι) (c : Finset ι → R) :
    (properFacePolynomial c).coeff (∑ i ∈ s, Finsupp.single i 1) =
      if s = univ then 0 else c s := by
  rw [coeff_properFacePolynomial]
  simp only [Finsupp.sum_single_one_injective.eq_iff, filter_eq', mem_ssubsets, ssubset_univ_iff]
  split_ifs <;> simp_all

/-- The top monomial $`\prod_i X_i` does not occur in a proper-face polynomial. -/
@[simp]
theorem coeff_sum_univ_single_properFacePolynomial (c : Finset ι → R) :
    (properFacePolynomial c).coeff (∑ i, Finsupp.single i 1) = 0 := by
  simp [coeff_sum_single_properFacePolynomial]

/-- A proper-face polynomial has total degree at most $`|\iota| - 1`. -/
theorem totalDegree_properFacePolynomial_le (c : Finset ι → R) :
    (properFacePolynomial c).totalDegree ≤ Fintype.card ι - 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (properFacePolynomial c) 0]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hcard : #s < Fintype.card ι := card_univ (α := ι) ▸ card_lt_card (mem_ssubsets.1 hs)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X, sum_const, smul_eq_mul, mul_one]
  omega

/-- A proper-face polynomial has degree at most one in each variable. -/
theorem degreeOf_properFacePolynomial_le (c : Finset ι → R) (i : ι) :
    (properFacePolynomial c).degreeOf i ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (properFacePolynomial c) 0]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  simp only [degreeOf_X]
  rw [sum_ite_eq]
  split_ifs <;> omega

end TauCeti
