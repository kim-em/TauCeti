/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation on the group algebra of a normal subgroup

Let $`N` be a normal subgroup of a group $`G`. Conjugating by $`g : G` is an automorphism of $`N`
({name}`MulAut.conjNormal`), so it permutes the basis of the group algebra $`A[N]` and therefore
induces an $`R`-algebra automorphism of $`A[N]`, for any $`R`-algebra $`A`. This file packages that
automorphism as a monoid homomorphism {forward}`MonoidAlgebra.conjNormalAlgAut` from $`G` to the
group of $`R`-algebra automorphisms $`A[N] \simeq_{R} A[N]`, obtained by composing Mathlib's
{name}`MonoidAlgebra.domCongrAut` with {name}`MulAut.conjNormal`.

## Main definitions

* {forward}`MonoidAlgebra.conjNormalAlgAut`: conjugation by $`g : G` as an algebra automorphism of
  $`A[N]`.

## Main statements

* {forward}`MonoidAlgebra.conjNormalAlgAut_apply`: conjugation by $`g` is
  {name}`MonoidAlgebra.domCongr` along {name}`MulAut.conjNormal` applied to $`g`, which gives access
  to the {name}`MonoidAlgebra.domCongr` API.
* {forward}`MonoidAlgebra.conjNormalAlgAut_single`: conjugation acts on the group-algebra basis by
  conjugating the group element.

Conjugating by $`g` and then by $`g^{-1}` is the identity; that cancellation is left to
{tactic}`simp`, which proves it from {name}`map_inv` and {name}`AlgEquiv.symm_apply_apply`.
-/

public section

open scoped MonoidAlgebra

namespace MonoidAlgebra

variable (R A : Type*) {G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Group G]
  (N : Subgroup G) [N.Normal]

/-- *Conjugation, read on the group algebra of a normal subgroup.* Conjugating by $`g : G` permutes
{lean}`N`, hence permutes the basis of $`A[N]`; this is the resulting {lean}`R`-algebra
automorphism. Translation by a representation of {lean}`G` is semilinear over it. -/
noncomputable def conjNormalAlgAut : G →* (A[N] ≃ₐ[R] A[N]) :=
  (domCongrAut (R := R) (A := A) (M := N)).comp MulAut.conjNormal

variable {R A N}

/-- Conjugation by {lean}`g` is {name}`MonoidAlgebra.domCongr` along the automorphism
{name}`MulAut.conjNormal` applied to $`g` of {lean}`N`. -/
theorem conjNormalAlgAut_apply (g : G) :
    conjNormalAlgAut R A N g = domCongr R A (MulAut.conjNormal g) :=
  (rfl)

/-- Conjugation acts on the group-algebra basis by conjugating the group element. -/
@[simp]
theorem conjNormalAlgAut_single (g : G) (n : N) (a : A) :
    conjNormalAlgAut R A N g (single n a) = single (MulAut.conjNormal g n) a :=
  domCongr_single _ _ _

end MonoidAlgebra
