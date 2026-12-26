/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
import TauCeti.Algebra.FreeAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial identities

A noncommutative polynomial with coefficients in a commutative ring $`R` in the letters $`X` is an
element $`f` of the free algebra {name}`FreeAlgebra` on the letters $`X` over $`R`, and its
evaluation at $`x : X \to A` in an $`R`-algebra $`A` is {name}`FreeAlgebra.lift` applied to $`R`,
$`x` and $`f`. The polynomial $`f` is a _polynomial identity_ of $`A`
({forward}`FreeAlgebra.IsPolynomialIdentity`) when all of its evaluations in $`A` vanish. For
instance a commutative algebra satisfies $`x_0 x_1 - x_1 x_0`.

The coefficients of an identity lie in the base ring $`R` of $`A`: over a ring of characteristic
$`p` the polynomial $`p \cdot x_0` is the zero polynomial, not a nonzero identity.

The identities of $`A` form an $`R`-submodule of the free algebra, and they are stable under
substitution: if $`f` is an identity of $`A`, so is the image of $`f` under any $`R`-algebra map
from the free algebra {name}`FreeAlgebra` on $`X` over $`R` to the free algebra on $`Y` over $`R`,
that is, the polynomial obtained by replacing each letter by a polynomial in the letters $`Y`
({forward}`FreeAlgebra.IsPolynomialIdentity.map`).
-/

public section

namespace FreeAlgebra

variable {R X Y : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- A noncommutative polynomial {lean}`f` with coefficients in {lean}`R` is a _polynomial identity_
of the {lean}`R`-algebra {lean}`A` when every evaluation {name}`FreeAlgebra.lift` applied to $`R`,
$`x` and $`f` of {lean}`f` in {lean}`A` vanishes. -/
def IsPolynomialIdentity (f : FreeAlgebra R X) (A : Type*) [Ring A] [Algebra R A] : Prop :=
  ∀ x : X → A, lift R x f = 0

/-- Unfolding {name}`FreeAlgebra.IsPolynomialIdentity`. -/
theorem isPolynomialIdentity_iff {f : FreeAlgebra R X} :
    f.IsPolynomialIdentity A ↔ ∀ x : X → A, lift R x f = 0 :=
  Iff.rfl

namespace IsPolynomialIdentity

variable {f g : FreeAlgebra R X}

/-- Every evaluation of a polynomial identity vanishes. -/
theorem lift_eq_zero (h : f.IsPolynomialIdentity A) (x : X → A) : lift R x f = 0 :=
  h x

/-- The zero polynomial is a polynomial identity of every algebra. -/
@[simp]
theorem zero : (0 : FreeAlgebra R X).IsPolynomialIdentity A :=
  fun x => map_zero (lift R x)

theorem add (hf : f.IsPolynomialIdentity A) (hg : g.IsPolynomialIdentity A) :
    (f + g).IsPolynomialIdentity A :=
  fun x => by rw [map_add, hf x, hg x, add_zero]

theorem neg (hf : f.IsPolynomialIdentity A) : (-f).IsPolynomialIdentity A :=
  fun x => by rw [map_neg, hf x, neg_zero]

theorem sub (hf : f.IsPolynomialIdentity A) (hg : g.IsPolynomialIdentity A) :
    (f - g).IsPolynomialIdentity A :=
  fun x => by rw [map_sub, hf x, hg x, sub_zero]

theorem smul (hf : f.IsPolynomialIdentity A) (r : R) : (r • f).IsPolynomialIdentity A :=
  fun x => by rw [map_smul, hf x, smul_zero]

/-- *Substitution.* The image of a polynomial identity under an {lean}`R`-algebra map between free
algebras, that is, the result of substituting a polynomial for each letter, is again a polynomial
identity. -/
theorem map (hf : f.IsPolynomialIdentity A) (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) :
    (φ f).IsPolynomialIdentity A := fun y => by
  rw [← lift_comp_ι φ, hom_map_lift, hf]

end IsPolynomialIdentity

end FreeAlgebra
