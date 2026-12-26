/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.IntegralNewton
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Newton identities for linear forms on geometric powers

For an algebra element satisfying $`y \cdot y = l \cdot y`, integral Newton polynomials evaluated at
$`\tau (y^i)` are falling products in $`\tau y` over any commutative scalar ring $`k`. If
{name}`NoZeroDivisors` $`k`, vanishing in degree $`d + 1` forces $`\tau(y) = j \cdot l` for a
natural number $`j \le d`. Under the same assumption, the cases $`l = 1` and $`l = 0` give bounded
natural values on idempotents and vanishing on square-zero elements, respectively.

## Main results

* {forward}`LinearMap.eval_integralNewtonPolynomial_of_geometric` gives the falling-product formula.
* {forward}`LinearMap.exists_nat_mul_of_integralNewtonPolynomial_eq_zero` extracts a bounded
  multiplicity.

## Provenance

These lemmas adapt the source's lemma evaluating Newton polynomials as a power times a product,
given that a power of the successor equals a scalar multiple and the source's lemma producing a
natural multiple from the vanishing of a Newton polynomial evaluation in
[src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean][Pseudorepresentations] in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). The commutative-ring formulation and quadratic hypothesis are new here.

## References

* R. Rouquier, _Caractérisation des caractères et pseudo-caractères_, J. Algebra 180 (1996),
  571–586. https://www.math.ucla.edu/~rouquier/papers.html

[Pseudorepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MvPolynomial Finset TauCeti

namespace LinearMap

variable {k : Type*} [CommRing k]

/-- Let {lean}`τ` be a linear form on a {lean}`k`-algebra {lean}`A` and $`y : A` with
$`y \cdot y = l \cdot y`. At the values $`\tau (y^i)`, the Newton polynomial
$`\operatorname{integralNewtonPolynomial}(j + 1, m + 1)` takes the value $`l^m` times the product of
$`\tau(y) - i \cdot l` over $`i \le j`. -/
lemma eval_integralNewtonPolynomial_of_geometric
    {A : Type*} [Semiring A] [Algebra k A]
    (τ : A →ₗ[k] k) {l : k} {y : A} (hy : y * y = l • y) (j : ℕ) :
    ∀ m : ℕ, eval (fun i : ℕ ↦ τ (y ^ i)) (integralNewtonPolynomial (j + 1) (m + 1)) =
      l ^ m * ∏ i ∈ Finset.range (j + 1), (τ y - i * l) := by
  have hpow (m : ℕ) : y ^ (m + 1) = l ^ m • y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, smul_mul_assoc, hy, smul_smul, ← pow_succ]
  have htrace (m : ℕ) : τ (y ^ (m + 1)) = l ^ m * τ y := by
    rw [hpow, map_smul, smul_eq_mul]
  induction j with
  | zero => simp [integralNewtonPolynomial_succ, integralNewtonPolynomial_zero, htrace]
  | succ j ih =>
    intro m
    simp only [integralNewtonPolynomial_succ (j + 1), map_sub, map_mul, map_natCast,
      eval_X, ih, htrace, pow_zero, one_mul, nsmul_eq_mul]
    rw [prod_range_succ _ (j + 1)]
    ring

/-- Let {lean}`τ` be a linear form on a {lean}`k`-algebra {lean}`A` and $`y : A` with
$`y \cdot y = l \cdot y`. If {lean}`NoZeroDivisors k` and
$`\operatorname{integralNewtonPolynomial}(d + 1, 1)` vanishes at $`i \mapsto \tau (y^i)`, then
$`\tau(y) = j \cdot l` for some natural number $`j \le d`. -/
lemma exists_nat_mul_of_integralNewtonPolynomial_eq_zero
    [NoZeroDivisors k] {A : Type*} [Semiring A] [Algebra k A]
    (τ : A →ₗ[k] k) {l : k} {y : A} (hy : y * y = l • y) {d : ℕ}
    (h_zero : eval (fun i : ℕ ↦ τ (y ^ i)) (integralNewtonPolynomial (d + 1) 1) = 0) :
    ∃ j : ℕ, j ≤ d ∧ τ y = j * l := by
  rcases subsingleton_or_nontrivial k with h | h
  · exact ⟨0, Nat.zero_le d, Subsingleton.elim _ _⟩
  -- at `m = 0` the Newton polynomial is the product of the `τ y - i * l`, `i ≤ d`, so one vanishes
  have h_prod : ∏ i ∈ Finset.range (d + 1), (τ y - i * l) = 0 := by
    simpa using (τ.eval_integralNewtonPolynomial_of_geometric hy d 0).symm.trans h_zero
  obtain ⟨i, hi_mem, hi⟩ := prod_eq_zero_iff.mp h_prod
  exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi_mem), sub_eq_zero.mp hi⟩

end LinearMap
