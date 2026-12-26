/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating the first isomorphism theorem for algebras on a class

Mathlib's first isomorphism theorem for an $`R`-algebra homomorphism $`f \colon A \to B`,
{name}`Ideal.quotientKerEquivRange` $`f \colon A / \ker f \cong_R \operatorname{range} f`, is a
change of ideal followed
by {name}`Ideal.quotientKerAlgEquivOfSurjective`, and Mathlib states no evaluation rule for it. This
file records that it sends the class of $`a` to $`f(a)`, so that users need not unfold the
definition. It is the ring-theoretic counterpart of
{name (scope := "TauCeti.GroupTheory.QuotientGroup.KerEquiv")}`TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk`,
and belongs beside the definition in Mathlib.

## Main statements

* {forward}`TauCeti.Ideal.quotientKerEquivRange_apply_mk`: the isomorphism sends the class of $`a`
  to $`f(a)`.
-/

public section

namespace TauCeti.Ideal

variable {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Semiring B] [Algebra R B]
  (f : A →ₐ[R] B)

/-- The first isomorphism theorem for algebras onto the range sends the class of {lean}`a` to
{lean}`f a`. -/
@[simp]
theorem quotientKerEquivRange_apply_mk (a : A) :
    _root_.Ideal.quotientKerEquivRange f (_root_.Ideal.Quotient.mk (RingHom.ker (f : A →+* B)) a) =
      ⟨f a, a, rfl⟩ :=
  (rfl)

end TauCeti.Ideal
