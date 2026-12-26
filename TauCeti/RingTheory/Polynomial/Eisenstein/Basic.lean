/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Eisenstein binomials and trinomials

For an ideal $`\mathcal{P}` of a commutative ring, $`X^n - C \varpi` is Eisenstein at $`\mathcal{P}`
when $`n` is positive and $`\varpi` lies in $`\mathcal{P}` but not in $`\mathcal{P}^2`. Likewise
$`X^n + C(a) \cdot X + C(\varpi)` is Eisenstein at $`\mathcal{P}` when moreover $`a \in \mathcal{P}`
and $`2 \le n`.

## Main results

* {forward}`TauCeti.isEisensteinAt_X_pow_sub_C` constructs Eisenstein binomials from ideal
  membership.
* {forward}`TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C` constructs Eisenstein trinomials from
  ideal membership.
* {forward}`TauCeti.irreducible_X_pow_sub_C_of_squarefree`: over a unique factorization domain,
  $`X^n - C m` is irreducible for a squarefree non-unit $`m` and positive $`n`, being Eisenstein at
  every prime factor of $`m`.
-/

public section

namespace TauCeti

open Polynomial

/-- {lean}`X ^ n - C ϖ` is Eisenstein at an ideal {lean}`𝓟` when $`\varpi \in \mathcal{P}` but
$`\varpi \notin \mathcal{P}^2`, for positive {lean}`n`. -/
theorem isEisensteinAt_X_pow_sub_C {R : Type*} [CommRing R] {𝓟 : Ideal R}
    {ϖ : R} (hmem : ϖ ∈ 𝓟) (hnotmem : ϖ ∉ 𝓟 ^ 2)
    {n : ℕ} (hn : 0 < n) : (X ^ n - C ϖ).IsEisensteinAt 𝓟 := by
  have : Nontrivial R := nontrivial_of_ne ϖ 0 (by
    rintro rfl
    exact hnotmem (Ideal.zero_mem _))
  have h𝓟 : 𝓟 ≠ ⊤ := by
    rintro rfl
    exact hnotmem (by simp [Ideal.top_pow])
  refine (monic_X_pow_sub_C ϖ hn.ne').isEisensteinAt_of_mem_of_notMem h𝓟 ?_ ?_
  · intro i hi
    rw [natDegree_X_pow_sub_C] at hi
    by_cases hi0 : i = 0
    · subst i
      simpa [Ne.symm hn.ne'] using 𝓟.neg_mem hmem
    · simp [coeff_X_pow, coeff_C, hi.ne, hi0]
  · simpa [coeff_sub, coeff_X_pow, Ne.symm hn.ne', Ideal.neg_mem_iff] using hnotmem

/-- {lean}`X ^ n + C a * X + C ϖ` is Eisenstein at an ideal {lean}`𝓟` when $`a \in \mathcal{P}`,
$`\varpi \in \mathcal{P}` but $`\varpi \notin \mathcal{P}^2`, for $`2 \le n`. -/
theorem isEisensteinAt_X_pow_add_C_mul_X_add_C {R : Type*} [CommSemiring R] {𝓟 : Ideal R}
    {a ϖ : R} (ha : a ∈ 𝓟) (hmem : ϖ ∈ 𝓟) (hnotmem : ϖ ∉ 𝓟 ^ 2) {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n + C a * X + C ϖ).IsEisensteinAt 𝓟 := by
  have : Nontrivial R := nontrivial_of_ne ϖ 0 (by
    rintro rfl
    exact hnotmem (Ideal.zero_mem _))
  have h𝓟 : 𝓟 ≠ ⊤ := by
    rintro rfl
    exact hnotmem (by simp [Ideal.top_pow])
  have hmonic : (X ^ n + C a * X + C ϖ).Monic := by
    rw [add_assoc]
    exact monic_X_pow_add (degree_linear_le.trans_lt (by exact_mod_cast (by omega : 1 < n)))
  refine hmonic.isEisensteinAt_of_mem_of_notMem h𝓟 (fun {i} hi ↦ ?_) ?_ <;>
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  · rw [natDegree_X_pow_add_C_mul_X_add_C a ϖ hn] at hi
    obtain rfl | rfl | hi2 : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
    · simp [hi.ne, hmem]
    · simp [hi.ne, ha]
    · rw [ite_eq_right hi.ne, ite_eq_right (by omega), ite_eq_right (by omega), zero_add,
        zero_add]
      exact 𝓟.zero_mem
  · rw [ite_eq_right (by omega), zero_add]
    simpa using hnotmem

/-- Over a unique factorization domain, {lean}`X ^ n - C m` is irreducible when {lean}`m` is
squarefree and not a unit and {lean}`n` is positive: it is Eisenstein at every prime factor of
{lean}`m`. -/
theorem irreducible_X_pow_sub_C_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {m : R} (hm : Squarefree m) (hu : ¬ IsUnit m) {n : ℕ}
    (hn : n ≠ 0) : Irreducible (X ^ n - C m) := by
  obtain ⟨q, hq, hqm⟩ := WfDvdMonoid.exists_irreducible_factor hu hm.ne_zero
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hnotmem : m ∉ Ideal.span {q} ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]
    exact fun h ↦ hq.not_isUnit (hm q h)
  exact (isEisensteinAt_X_pow_sub_C (Ideal.mem_span_singleton.mpr hqm) hnotmem
    (Nat.pos_of_ne_zero hn)).irreducible ((Ideal.span_singleton_prime hqp.ne_zero).mpr hqp)
    (monic_X_pow_sub_C m hn).isPrimitive (by rw [natDegree_X_pow_sub_C]; omega)

end TauCeti
