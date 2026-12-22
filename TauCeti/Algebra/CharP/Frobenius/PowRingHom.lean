/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-th power map of a ring in which a prime $`p` vanishes

If $`p` is a prime and $`p = 0` in a commutative semiring $`R`, then $`x \mapsto x^p` is a ring
endomorphism of $`R`. Mathlib's $`\operatorname{frobenius}(R, p)` packages this under the hypothesis
{name}`ExpChar` $`R` $`p`, which the zero ring does not satisfy for a prime $`p`. The sections of
the structure sheaf of a scheme over $`\mathbb{F}_p` include the zero ring (the sections over the
empty open), so the absolute Frobenius of such a scheme is built from {forward}`TauCeti.powRingHom`,
which only asks that $`p` vanish in $`R`.

## Main definitions

* {forward}`TauCeti.powRingHom` $`R` $`p` $`h`: the ring endomorphism $`x \mapsto x^p` of $`R`, for
  $`h : (p : R) = 0`.

## Main results

* {forward}`TauCeti.iterate_powRingHom`: its $`n`-th iterate is $`x \mapsto x^{p^n}`.
* {forward}`TauCeti.powRingHom_eq_frobenius`: when $`R` has exponential characteristic $`p`, it is
  $`\operatorname{frobenius}(R, p)`.
-/

public section

namespace TauCeti

variable (R : Type*) [CommSemiring R] (p : ℕ) [hp : Fact p.Prime]

/-- The {lean}`p`-th power map $`x \mapsto x^p` on a commutative semiring in which the prime
{lean}`p` vanishes, as a ring endomorphism. Unlike $`\operatorname{frobenius}(R, p)`, it is defined
for the zero ring. -/
def powRingHom (h : (p : R) = 0) : R →+* R where
  __ := powMonoidHom p
  map_zero' := zero_pow hp.out.ne_zero
  map_add' x y := by simp [add_pow_prime_eq hp.out, h]

variable {R p}

@[simp]
theorem powRingHom_apply (h : (p : R) = 0) (x : R) : powRingHom R p h x = x ^ p := (rfl)

/-- The {lean}`n`-th iterate of the {lean}`p`-th power map is the $`p^n`-th power map. -/
theorem iterate_powRingHom (h : (p : R) = 0) (n : ℕ) (x : R) :
    (powRingHom R p h)^[n] x = x ^ p ^ n :=
  congrFun (pow_iterate p n) x

/-- When {lean}`R` has exponential characteristic {lean}`p`, the {lean}`p`-th power map is the
Frobenius. -/
theorem powRingHom_eq_frobenius [ExpChar R p] (h : (p : R) = 0) :
    powRingHom R p h = frobenius R p :=
  RingHom.ext fun x ↦ by rw [powRingHom_apply, frobenius_def]

end TauCeti
