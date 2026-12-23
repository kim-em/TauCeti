/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Normed.MulAction

import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Norms of monomials

For a point $`x : \sigma \to R` of a normed commutative ring with $`\|1\| = 1` and an exponent $`t`,
a finitely supported function $`\sigma \to \mathbb{N}`, the monomial $`x^t = \prod_i x_i^{t_i}` has
norm at most $`c^t = \prod_i c_i^{t_i}` whenever $`\|x_i\| \le c_i` for every $`i`, that is,
whenever $`x` lies in the closed polydisc of polyradius $`c`.

## Main results

* {forward}`Finsupp.norm_prod_pow_le`: the norm of a monomial on the closed polydisc of polyradius
  $`c` is at most its weight $`c^t`.
* {forward}`Finsupp.norm_mul_prod_pow_le`: the bound $`\|b x^t\| \le \|b\| c^t` for a monomial with
  a coefficient, with no condition on $`\|1\|`.
* {forward}`Finsupp.norm_prod_pow_le_of_ne_zero` and {forward}`Finsupp.norm_prod_pow_smul_le`: the
  same bound with no condition on $`\|1\|`, for a nonconstant monomial, and for the monomial acting
  on a vector of a module with a bounded scalar action, where the constant monomial acts as the
  identity.
* {forward}`TauCeti.exists_forall_norm_prod_pow_le_mul_prod`: in finitely many variables,
  coordinatewise bounds $`\|x_i^j\| \le D_i c_i^j` on the powers give a bound $`\|x^t\| \le D c^t`
  on all monomials, with no condition on $`\|1\|` and no bound on $`\|x_i\|` itself.
-/

public section

namespace Finsupp

/-- On the closed polydisc $`\|x_i\| \le c_i`, the monomial $`x^t = \prod_i x_i^{t_i}` has norm at
most $`c^t = \prod_i c_i^{t_i}`. -/
theorem norm_prod_pow_le {σ R : Type*} [NormedCommRing R] [NormOneClass R] {x : σ → R}
    {c : σ → ℝ} (hx : ∀ i, ‖x i‖ ≤ c i) (t : σ →₀ ℕ) :
    ‖t.prod (x · ^ ·)‖ ≤ t.prod (c · ^ ·) :=
  (Finset.norm_prod_le _ _).trans <| Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hx i) _)

/-- On the closed polydisc $`\|x_i\| \le c_i`, a monomial $`b x^t` with coefficient {lean}`b` has
norm at most $`\|b\| c^t`, with no condition on $`\|1\|`: for $`t = 0` the product is $`1` and
$`\|b \cdot 1\| = \|b\|`. -/
theorem norm_mul_prod_pow_le {σ R : Type*} [SeminormedCommRing R] {x : σ → R} {c : σ → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ c i) (t : σ →₀ ℕ) (b : R) :
    ‖b * t.prod (x · ^ ·)‖ ≤ ‖b‖ * t.prod (c · ^ ·) := by
  simp only [Finsupp.prod]
  exact (Finset.norm_mul_prod_pow_le t.support x t b).trans <| mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hx i) _) (norm_nonneg _)

/-- On the closed polydisc $`\|x_i\| \le c_i`, a nonconstant monomial $`x^t` has norm at most
$`c^t`, with no condition on $`\|1\|`: every factor $`x_i^{t_i}` of the product over the support of
{lean}`t` has a positive exponent. -/
theorem norm_prod_pow_le_of_ne_zero {σ R : Type*} [NormedCommRing R] {x : σ → R}
    {c : σ → ℝ} (hx : ∀ i, ‖x i‖ ≤ c i) {t : σ →₀ ℕ} (ht : t ≠ 0) :
    ‖t.prod (x · ^ ·)‖ ≤ t.prod (c · ^ ·) :=
  (Finset.norm_prod_le' _ (support_nonempty_iff.mpr ht) _).trans <|
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
      (norm_pow_le' _ (Nat.pos_of_ne_zero (mem_support_iff.mp hi))).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hx i) _)

/-- On the closed polydisc $`\|x_i\| \le c_i`, the monomial $`x^t` acting on {lean}`e` through a
bounded scalar action gives a vector of norm at most $`\|e\| c^t`. No condition on $`\|1\|` is
needed, the constant monomial acting as the identity. -/
theorem norm_prod_pow_smul_le {σ R E : Type*} [NormedCommRing R] [SeminormedAddCommGroup E]
    [Module R E] [IsBoundedSMul R E] {x : σ → R} {c : σ → ℝ} (hx : ∀ i, ‖x i‖ ≤ c i)
    (t : σ →₀ ℕ) (e : E) : ‖t.prod (x · ^ ·) • e‖ ≤ ‖e‖ * t.prod (c · ^ ·) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [mul_comm]
  exact (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_prod_pow_le_of_ne_zero hx ht) (norm_nonneg _))

end Finsupp

namespace TauCeti

/-- Coordinatewise bounds $`\|x(i)^j\| \le D_i \cdot c(i)^j` on the powers of finitely many elements
give a bound $`\|\prod_i x(i)^{t(i)}\| \le D \cdot \prod_i c(i)^{t(i)}` on their monomials. Such
elements may have norm larger than $`c(i)`, as a nilpotent element may. -/
theorem exists_forall_norm_prod_pow_le_mul_prod {σ R : Type*} [Fintype σ] [NormedCommRing R]
    {x : σ → R} {c : σ → ℝ} (hc : ∀ i, 0 ≤ c i) (h : ∀ i, ∃ Dᵢ, ∀ j, ‖x i ^ j‖ ≤ Dᵢ * c i ^ j) :
    ∃ D, ∀ t : σ →₀ ℕ, ‖∏ i, x i ^ t i‖ ≤ D * t.prod (c · ^ ·) := by
  choose Dᵢ hDᵢ using h
  refine ⟨max ‖(1 : R)‖ (∏ i, Dᵢ i), fun t ↦ ?_⟩
  rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp [Finset.univ_eq_empty]
  calc ‖∏ i, x i ^ t i‖ ≤ ∏ i, ‖x i ^ t i‖ := Finset.norm_prod_le' _ Finset.univ_nonempty _
    _ ≤ ∏ i, (Dᵢ i * c i ^ t i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hDᵢ i _
    _ = (∏ i, Dᵢ i) * ∏ i, c i ^ t i := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i) _)

end TauCeti

end
