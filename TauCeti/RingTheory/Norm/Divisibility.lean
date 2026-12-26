/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar divisibility and the algebra norm

For a free algebra $`S` of rank $`n` over $`R`, the norm of $`\operatorname{algebraMap}(R, S, r)` is
$`r^n` (Mathlib's {name}`Algebra.norm_algebraMap`) and the norm is multiplicative, so divisibility
of $`a` by $`\operatorname{algebraMap}(R, S, r)^e` gives $`r^{n e} \mid \operatorname{norm}(R, a)`.

## Main results

* {forward}`Algebra.pow_finrank_dvd_norm_of_algebraMap_dvd`:
  {forward_lean}`r ^ Module.finrank R S ∣ Algebra.norm R a` whenever
  $`\operatorname{algebraMap}(R, S, r) \mid a`.
* {forward}`Algebra.pow_finrank_mul_dvd_norm_of_algebraMap_pow_dvd`:
  $`r^{\operatorname{finrank}(R, S) \cdot e} \mid \operatorname{norm}(R, a)` whenever
  $`\operatorname{algebraMap}(R, S, r)^e \mid a`.

## References

* J. S. Milne, _Algebraic Number Theory_, Chapter 2, p. 31.
-/

public section

open Module

namespace Algebra

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [Free R S]

/-- If {lean}`algebraMap R S r` divides {lean}`a` in a free {lean}`R`-algebra {lean}`S`, then
{lean}`r ^ finrank R S` divides the norm of {lean}`a`. -/
theorem pow_finrank_dvd_norm_of_algebraMap_dvd {r : R} {a : S} (h : algebraMap R S r ∣ a) :
    r ^ finrank R S ∣ norm R a := by
  simpa using map_dvd (norm R) h

/-- If {lean}`algebraMap R S r ^ e` divides {lean}`a` in a free {lean}`R`-algebra {lean}`S`, then
{lean}`r ^ (finrank R S * e)` divides the norm of {lean}`a`. -/
theorem pow_finrank_mul_dvd_norm_of_algebraMap_pow_dvd {r : R} {e : ℕ} {a : S}
    (h : algebraMap R S r ^ e ∣ a) : r ^ (finrank R S * e) ∣ norm R a := by
  rw [mul_comm, pow_mul]
  exact pow_finrank_dvd_norm_of_algebraMap_dvd (by simpa using h)

end Algebra
