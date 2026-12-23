/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# The minimal polynomial of $`i`

For an integrally closed domain $`R` embedded in $`\mathbb{C}`, the minimal polynomial of
{name}`Complex.I` over $`R` is $`X^2 + 1` whenever that polynomial is irreducible over $`R`. This
covers $`\mathbb{Z}` and every field in which $`-1` is not a square, in particular every ordered
field, such as $`\mathbb{Q}` or $`\mathbb{R}`, where $`X^2 + 1` has no root
({name (scope := "TauCeti.Algebra.Polynomial.XPow.SubC")}`Polynomial.irreducible_X_sq_add_one`).
Mathlib records only that {name}`Complex.I` is integral ({name}`Complex.isIntegral_I`).

## Main results

* {forward}`Complex.minpoly_I`: the minimal polynomial of $`i` over $`R` is $`X^2 + 1` when the
  latter is irreducible.
-/

public section

open Polynomial

/-- *The minimal polynomial of $`i` is $`X^2 + 1`* over any integrally closed domain {lean}`R`
embedded in $`\mathbb{C}` over which $`X^2 + 1` is irreducible; for instance over $`\mathbb{Z}`, or
over an ordered field, by
{name (scope := "TauCeti.Algebra.Polynomial.XPow.SubC")}`Polynomial.irreducible_X_sq_add_one`. -/
theorem Complex.minpoly_I {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra R ℂ] [Module.IsTorsionFree R ℂ] (h : Irreducible (X ^ 2 + 1 : R[X])) :
    minpoly R Complex.I = X ^ 2 + 1 :=
  have hI := Complex.isIntegral_I R
  eq_of_monic_of_associated (minpoly.monic hI) (monic_X_pow_add_C 1 two_ne_zero) <|
    (minpoly.prime_of_isIntegrallyClosed hI).irreducible.associated_of_dvd h <|
      minpoly.isIntegrallyClosed_dvd hI (by simp)
