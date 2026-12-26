/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import scripts.DocRoles

set_option doc.verso true

/-!
# Addition and divisibility for the rescaled Chebyshev polynomials of the second kind

Mathlib's rescaled Chebyshev polynomial of the second kind {name}`Polynomial.Chebyshev.S` applied to
$`R` and $`n` satisfies $`(u - u^{-1}) S_n(u + u^{-1}) = u^{n+1} - u^{-n-1}`, so $`S_{n-1}` is the
symmetric quantum integer $`[n]` as a polynomial in $`u + u^{-1}`. This file proves, over an
arbitrary commutative ring and for all integer indices, the polynomial identities behind the
arithmetic of quantum integers:

* the addition formula $`S_{m+n} = S_m S_n - S_{m-1} S_{n-1}`, which is
  $`[m + n + 1] = [m + 1] [n + 1] - [m] [n]`;
* the product with the rescaled Chebyshev polynomial of the first kind,
  $`C_m S_n = S_{n+m} + S_{n-m}`, the analogue of Mathlib's {name}`Polynomial.Chebyshev.C_mul_C`;
* the multiplication formula $`S_{mn-1} = S_{m-1} \cdot (S_{n-1} \circ C_m)`, which is
  $`[mn]_u = [m]_u [n]_{u^m}`, since $`C_m(u + u^{-1}) = u^m + u^{-m}`;
* hence the divisibility $`S_{m-1} \mid S_{n-1}` whenever $`m \mid n`, that is $`[m] \mid [n]`.

Being identities of polynomials, they specialize to every evaluation, in particular to quantum
integers at an arbitrary loop parameter $`\delta = u + u^{-1}`.

## Main results

* {forward}`Polynomial.Chebyshev.S_add`: $`S_{m+n} = S_m S_n - S_{m-1} S_{n-1}`.
* {forward}`Polynomial.Chebyshev.C_mul_S`: $`C_m S_n = S_{n+m} + S_{n-m}`.
* {forward}`Polynomial.Chebyshev.S_mul_sub_one`: $`S_{mn-1} = S_{m-1} \cdot (S_{n-1} \circ C_m)`.
* {forward}`Polynomial.Chebyshev.S_sub_one_dvd_S_sub_one`: $`m \mid n \to S_{m-1} \mid S_{n-1}`.

## References

* J. C. Mason and D. C. Handscomb, _Chebyshev Polynomials_, Chapman & Hall/CRC, 2003, for the
  product and composition identities of the Chebyshev polynomials.
-/

public section

namespace Polynomial.Chebyshev

variable (R : Type*) [CommRing R]

/-- *Addition formula* for the rescaled Chebyshev polynomials of the second kind:
$`S_{m+n} = S_m S_n - S_{m-1} S_{n-1}`. In quantum-integer form this is
$`[m + n + 1] = [m + 1] [n + 1] - [m] [n]`. -/
theorem S_add (m n : ℤ) : S R (m + n) = S R m * S R n - S R (m - 1) * S R (n - 1) := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp [S_add_one, mul_comm]
  | add_two n ih1 ih2 =>
    have h₁ := S_add_two R (m + n)
    have h₂ := S_add_two R n
    have h₃ := S_add_two R (n - 1)
    linear_combination (norm := ring_nf)
      h₁ - S R m * h₂ + S R (m - 1) * h₃ + (X : R[X]) * ih1 - ih2
  | neg_add_one n ih1 ih2 =>
    have h₁ := S_add_two R (m - n - 1)
    have h₂ := S_add_two R (-n - 1)
    have h₃ := S_add_two R (-n - 2)
    linear_combination (norm := ring_nf)
      h₁ - S R m * h₂ + S R (m - 1) * h₃ + (X : R[X]) * ih1 - ih2

/-- The product of a rescaled Chebyshev polynomial of the first kind with one of the second kind:
$`C_m S_n = S_{n+m} + S_{n-m}`. -/
theorem C_mul_S (m n : ℤ) : C R m * S R n = S R (n + m) + S R (n - m) := by
  induction m using Polynomial.Chebyshev.induct with
  | zero => simp [two_mul]
  | one => rw [C_one, S_add_one]; ring
  | add_two m ih1 ih2 =>
    have h₁ := C_add_two R m
    have h₂ := S_add_two R (n + m)
    have h₃ := S_sub_two R (n - m)
    linear_combination (norm := ring_nf) S R n * h₁ - h₂ - h₃ + (X : R[X]) * ih1 - ih2
  | neg_add_one m ih1 ih2 =>
    have h₁ := C_add_two R (-m - 1)
    have h₂ := S_add_two R (n - m - 1)
    have h₃ := S_sub_two R (n + m + 1)
    linear_combination (norm := ring_nf) S R n * h₁ - h₂ - h₃ + (X : R[X]) * ih1 - ih2

/-- *Multiplication formula* for the rescaled Chebyshev polynomials of the second kind:
$`S_{mn-1} = S_{m-1} \cdot (S_{n-1} \circ C_m)`. In quantum-integer form, since
$`C_m(u + u^{-1}) = u^m + u^{-m}`, this is $`[mn]_u = [m]_u [n]_{u^m}`. -/
theorem S_mul_sub_one (m n : ℤ) : S R (m * n - 1) = S R (m - 1) * (S R (n - 1)).comp (C R m) := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    have h₁ := congr(comp $(S_add_two R (n - 1)) (C R m))
    simp only [sub_comp, mul_comp, X_comp] at h₁
    have h₂ := C_mul_S R m (m * (n + 1) - 1)
    linear_combination (norm := ring_nf) -S R (m - 1) * h₁ - h₂ + C R m * ih1 - ih2
  | neg_add_one n ih1 ih2 =>
    have h₁ := congr(comp $(S_add_two R (-n - 2)) (C R m))
    simp only [sub_comp, mul_comp, X_comp] at h₁
    have h₂ := C_mul_S R m (-(m * n) - 1)
    linear_combination (norm := ring_nf) -S R (m - 1) * h₁ - h₂ + C R m * ih1 - ih2

/-- *Divisibility* of the rescaled Chebyshev polynomials of the second kind: if $`m \mid n` then
$`S_{m-1} \mid S_{n-1}`. In quantum-integer form, $`[m] \mid [n]` whenever $`m \mid n`. -/
theorem S_sub_one_dvd_S_sub_one {m n : ℤ} (h : m ∣ n) : S R (m - 1) ∣ S R (n - 1) := by
  obtain ⟨k, rfl⟩ := h
  exact Dvd.intro _ (S_mul_sub_one R m k).symm

end Polynomial.Chebyshev
