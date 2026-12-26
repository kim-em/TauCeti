/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ContentIdeal
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.RingTheory.Polynomial.ContentIdeal
import TauCeti.RingTheory.Valuation.ValuationRing.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The content ideal over a valuation ring

Let $`A` be a commutative ring in which any two elements are comparable for divisibility
({name}`PreValuationRing` $`A`), for example a valuation ring. Then the content ideal is
multiplicative: $`c(f \cdot g) = c(f) \cdot c(g)` for all $`f, g \in A[X]`. This is the local case
of the content formula for Prufer domains: there the formula holds after localization at each
maximal ideal, where the ring becomes a valuation ring.

Write $`f = C(a) \cdot f_1` and $`g = C(b) \cdot g_1`, where $`f_1` and $`g_1` have a coefficient
equal to $`1` ({name}`ValuationRing.exists_coeff_eq_one_and_eq_C_mul`). Then $`c(f_1) = c(g_1) = A`,
so $`c(f_1 \cdot g_1) = A` by Gauss's lemma
{name}`Polynomial.contentIdeal_mul_eq_top_of_contentIdeal_eq_top`, and both sides are
$`(a \cdot b)`.

## Main statements

* {forward}`Polynomial.contentIdeal_mul_of_preValuationRing`: over such a ring, the content ideal of
  a product is the product of the content ideals.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, [arXiv:1605.04832v4](https://arxiv.org/abs/1605.04832v4): Exercises VIII-9 and
  VIII-12 (p. 475) with their solutions (pp. 481-483).
-/

public section

open Ideal

namespace Polynomial

variable {A : Type*} [CommRing A] [PreValuationRing A]

/-- If any two elements of {lean}`A` are comparable for divisibility, for example if {lean}`A` is a
valuation ring, then the content ideal of $`f \cdot g` is the product of the content ideals of
{lean}`f` and {lean}`g`. -/
@[simp]
theorem contentIdeal_mul_of_preValuationRing (f g : A[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  -- A coefficient equal to `1` makes the content ideal the whole ring.
  have htop {q : A[X]} : (∃ i, q.coeff i = 1) → q.contentIdeal = ⊤ := fun ⟨i, hi⟩ =>
    eq_top_of_isUnit_mem _ (coeff_mem_contentIdeal q i) (hi ▸ isUnit_one)
  obtain ⟨a, -, f₁, hf₁, rfl⟩ := ValuationRing.exists_coeff_eq_one_and_eq_C_mul hf
  obtain ⟨b, -, g₁, hg₁, rfl⟩ := ValuationRing.exists_coeff_eq_one_and_eq_C_mul hg
  have hfg₁ : (f₁ * g₁).contentIdeal = ⊤ :=
    contentIdeal_mul_eq_top_of_contentIdeal_eq_top (htop hf₁) (htop hg₁)
  rw [mul_mul_mul_comm, ← C_mul, contentIdeal_C_mul, hfg₁]
  simp [htop hf₁, htop hg₁, span_singleton_mul_span_singleton]

end Polynomial
