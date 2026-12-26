/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.Algebra.Polynomial.Div
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral values of $`p(t) / t` for a monic polynomial

Let $`A` be an integrally closed domain with fraction field $`K`, and let $`p \in A[X]` be monic of
degree at least two. For a nonzero $`t \in K`, the quotient $`p(t) / t` lies in $`A` exactly when
$`t` lies in $`A` and divides the constant coefficient $`p(0)`.

If $`p(t) / t = n \in A`, then $`t` is a root of the monic polynomial $`p - n X`, whose constant
coefficient is still $`p(0)`. So $`t` is integral over $`A`, hence lies in $`A`, and as a root it
divides $`p(0)` ({name}`Polynomial.IsRoot.dvd_coeff_zero`). Conversely, an element $`t \in A`
dividing $`p(0)` divides $`p(t)` ({name}`Polynomial.dvd_eval_self_iff`).

The degree hypothesis is necessary: for $`p = X + 1` over $`\mathbb{Z}` and $`t = 1 / 2`, the
quotient $`p(t) / t = 3` is an integer, but $`t` is not.

This is the step that makes the integral values of a rational function $`p(t) / t` on a genus-zero
modular curve finite and explicit (Lemos, §2).

## Main results

* {forward}`Polynomial.Monic.isInteger_aeval_div_iff`: for $`p` monic of degree at least two and
  $`t \ne 0`, $`p(t) / t \in A` if and only if $`t \in A` and $`t \mid p(0)`.

## References

* P. Lemos, _Serre's uniformity conjecture for elliptic curves with rational cyclic isogenies_,
  Trans. Amer. Math. Soc. 371 (2019), 137–146; arXiv:1702.01985v2, §2, pp. 6–7.
-/

public section

open IsLocalization

namespace Polynomial

/-- *The exact quotient $`p(a) / a`.* If {lean}`p.eval a = a * n` for an element {lean}`a` of
{lean}`A` with nonzero image in {lean}`K`, then $`p(a) / a = n` in {lean}`K`. -/
theorem aeval_algebraMap_div_of_eval_eq_mul {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    {p : A[X]} {a n : A} (hn : p.eval a = a * n) (ha : algebraMap A K a ≠ 0) :
    aeval (algebraMap A K a) p / algebraMap A K a = algebraMap A K n := by
  simp [aeval_algebraMap_apply_eq_algebraMap_eval, hn, ha]

variable {A K : Type*} [CommRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- *Integral values of $`p(t) / t`.* For a monic polynomial {lean}`p` of degree at least two over
an integrally closed domain {lean}`A` and a nonzero {lean}`t` in its fraction field, $`p(t) / t`
lies in {lean}`A` if and only if {lean}`t` is an element of {lean}`A` dividing the constant
coefficient of {lean}`p`. -/
theorem Monic.isInteger_aeval_div_iff {p : A[X]} (hp : p.Monic) (hdeg : 2 ≤ p.natDegree)
    {t : K} (ht : t ≠ 0) :
    IsInteger A (aeval t p / t) ↔ ∃ a : A, t = algebraMap A K a ∧ a ∣ p.coeff 0 := by
  constructor
  · rintro ⟨n, hn⟩
    -- `t` is a root of the monic polynomial `p - n X`, which has the same constant coefficient.
    have hq : (p - C n * X).Monic := hp.sub_of_left <| (degree_C_mul_X_le n).trans_lt <| by
      rw [degree_eq_natDegree (by rintro rfl; simp at hdeg)]
      exact_mod_cast hdeg
    have hroot : aeval t (p - C n * X) = 0 := by
      simp [hn, div_mul_cancel₀ _ ht]
    obtain ⟨a, rfl⟩ := (isIntegrallyClosed_iff K).1 ‹_› ⟨_, hq, hroot⟩
    have ha : (p - C n * X).IsRoot a := IsFractionRing.injective A K <| by
      rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval, hroot]
    exact ⟨a, rfl, by simpa [coeff_C_mul_X] using ha.dvd_coeff_zero⟩
  · rintro ⟨a, rfl, ha⟩
    obtain ⟨n, hn⟩ := dvd_eval_self_iff.2 ha
    exact ⟨n, (aeval_algebraMap_div_of_eval_eq_mul hn ht).symm⟩

end Polynomial
