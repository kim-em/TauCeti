/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of linear polynomials $`X_i - C(t)`

For a finite set $`s` of variables and finite sets $`T(i)` of constants, the polynomial
$`\prod_{i \in s} \prod_{t \in T(i)} (X_i - C(t))` has total degree at most $`\sum_{i \in s} \#T(i)`
and coefficient $`1` at the monomial $`\prod_{i \in s} X_i^{\#T(i)}`. These are the degree and
leading-coefficient computations behind applications of the Combinatorial Nullstellensatz to grids.

## Main results

* {forward}`MvPolynomial.coeff_prod_prod_X_sub_C`: the coefficient at
  $`\sum_{i \in s} \#T(i) \cdot \operatorname{single}(i, 1)` is $`1`.
* {forward}`MvPolynomial.totalDegree_prod_prod_X_sub_C_le`: the total degree is at most
  $`\sum_{i \in s} \#T(i)`.
-/

public section

open Finset

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- The product of the linear polynomials $`X_i - C(t)`, over $`i \in s` and $`t \in T i`, has
coefficient $`1` at the monomial $`\prod_{i \in s} X_i^{\#T(i)}`. -/
theorem coeff_prod_prod_X_sub_C (s : Finset σ) (T : σ → Finset R) :
    (∏ i ∈ s, ∏ t ∈ T i, (X i - C t : MvPolynomial σ R)).coeff
      (∑ i ∈ s, #(T i) • Finsupp.single i 1) = 1 := by
  nontriviality R
  obtain ⟨_, _⟩ := exists_wellFoundedGT σ
  let m : MonomialOrder σ := MonomialOrder.lex
  -- The single-coordinate calculations `hmonic` and `hdeg` adapt Mathlib's private lemmas
  -- `Alon.monic_P` and `Alon.degree_P` in `Mathlib.Combinatorics.Nullstellensatz`.
  have hmonic (i : σ) : m.Monic (∏ t ∈ T i, (X i - C t : MvPolynomial σ R)) :=
    MonomialOrder.Monic.prod fun t _ ↦ m.monic_X_sub_C i t
  have hdeg (i : σ) :
      m.degree (∏ t ∈ T i, (X i - C t : MvPolynomial σ R)) = #(T i) • Finsupp.single i 1 := by
    rw [m.degree_prod_of_regular fun t _ ↦ by
      rw [(m.monic_X_sub_C i t).leadingCoeff_eq_one]; exact isRegular_one]
    simp [m.degree_X_sub_C]
  simp_rw [← hdeg, m.coeff_prod_sum_degree, fun i ↦ (hmonic i).leadingCoeff_eq_one,
    prod_const_one]

/-- The product of the linear polynomials $`X_i - C(t)`, over $`i \in s` and $`t \in T i`, has total
degree at most {lean}`∑ i ∈ s, #(T i)`. -/
theorem totalDegree_prod_prod_X_sub_C_le (s : Finset σ) (T : σ → Finset R) :
    (∏ i ∈ s, ∏ t ∈ T i, (X i - C t : MvPolynomial σ R)).totalDegree ≤ ∑ i ∈ s, #(T i) := by
  cases subsingleton_or_nontrivial R with
  | inl _ => simp [Subsingleton.elim (∏ i ∈ s, ∏ t ∈ T i, (X i - C t : MvPolynomial σ R)) 0]
  | inr _ =>
    refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ ?_)
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum fun t _ ↦ (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le).trans
      (by simp)

end MvPolynomial
