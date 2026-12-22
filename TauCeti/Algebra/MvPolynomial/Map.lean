/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing coefficients as a semilinear map

For a ring homomorphism $`f \colon R \to S` of commutative semirings, changing the coefficients of
the polynomials in the variables $`\sigma` along $`f` with {name}`MvPolynomial.map` applied to $`f`
is additive and sends $`r \cdot p` to $`f(r) \cdot \operatorname{map}(f, p)`, so it is an
$`f`-semilinear map ({forward}`MvPolynomial.mapSemilinear`).

The polynomials with coefficients in the image of $`\mathbb{N}` are the finite sums of monomials
with coefficient $`1`, repetitions allowed
({forward}`MvPolynomial.exists_eq_sum_monomial_one_of_mem_range_map`); over $`\mathbb{Z}` they are
the polynomials with nonnegative coefficients ({forward}`MvPolynomial.mem_range_map_natCast_iff`).

Evaluation at coefficient images simplifies to the coefficient image of evaluation, using
Mathlib's {name}`MvPolynomial.eval₂_comp` in reverse.
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Evaluation at coefficient images is the coefficient image of evaluation.

This is Mathlib's {name}`eval₂_comp` in reverse, with a lambda in place of function composition so
that {tactic}`simp` can match the expression produced by {name}`eval_map`. -/
@[simp]
theorem eval₂_hom_apply (q : R →+* S) (g : σ → R) (p : MvPolynomial σ R) :
    eval₂ q (fun i => q (g i)) p = q (eval g p) :=
  (eval₂_comp q g p).symm

variable (σ) in
/-- {lean}`MvPolynomial.map f` on the polynomials in the variables {lean}`σ`, as an
{lean}`f`-semilinear map. -/
noncomputable def mapSemilinear (f : R →+* S) : MvPolynomial σ R →ₛₗ[f] MvPolynomial σ S where
  toFun := map f
  map_add' := map_add _
  map_smul' r p := by simp [smul_eq_C_mul]

/-- The semilinear change of coefficients applies {lean}`MvPolynomial.map f`. -/
@[simp]
theorem mapSemilinear_apply (f : R →+* S) (p : MvPolynomial σ R) :
    mapSemilinear σ f p = map f p :=
  (rfl)

/-- *A polynomial with natural-number coefficients is a sum of monomials with coefficient
$`1`*. -/
theorem exists_eq_sum_monomial_one_of_mem_range_map {p : MvPolynomial σ R}
    (hp : p ∈ Set.range (map (Nat.castRingHom R))) :
    ∃ (k : ℕ) (s : Fin k → σ →₀ ℕ), p = ∑ i, monomial (s i) 1 := by
  obtain ⟨q, rfl⟩ := hp
  induction q using induction_on' with
  | monomial u a => exact ⟨a, fun _ => u, by simp [smul_monomial]⟩
  | add q r hq hr =>
    obtain ⟨k, s, hs⟩ := hq
    obtain ⟨l, t, ht⟩ := hr
    exact ⟨k + l, Fin.append s t, by simp [Fin.sum_univ_add, hs, ht]⟩

/-- *An integer polynomial has natural-number coefficients exactly when all of its coefficients
are nonnegative.* -/
theorem mem_range_map_natCast_iff {p : MvPolynomial σ ℤ} :
    p ∈ Set.range (map (Nat.castRingHom ℤ)) ↔ ∀ m, 0 ≤ p.coeff m := by
  rw [mem_range_map_iff_coeffs_subset]
  refine ⟨fun hp m => ?_, fun hp c hc => ?_⟩
  · by_cases hm : p.coeff m = 0
    · rw [hm]
    · obtain ⟨n, hn⟩ := hp (coeff_mem_coeffs m hm)
      rw [← hn]
      exact Int.natCast_nonneg n
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨(p.coeff m).toNat, Int.toNat_of_nonneg (hp m)⟩

end MvPolynomial
