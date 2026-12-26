/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Data.Finsupp.SMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The permutation module of a $`G`-set is the permutation representation

A monoid $`G` acting on a type $`X` acts on the finitely supported functions $`X \to_0 R` by pushing
the support forward ({name}`Finsupp.comapDistribMulAction`), and that action is $`R`-linear
({forward}`TauCeti.comapSMulCommClass`), so $`X \to_0 R` is a representation of $`G` over $`R`. It
is the permutation representation {name}`Representation.ofMulAction` applied to $`R`, $`G` and $`X`
on $`R[X]`, read through the coefficient identification {name}`MonoidAlgebra.coeffLinearEquiv`
({forward}`TauCeti.ofDistribMulActionComapEquiv`).

This is the bridge between the two forms a permutation module comes in. The unbundled form — an
additive monoid carrying a {name}`DistribMulAction` — is the form a $`G`-module convention asks for,
and the form in which a permutation lattice $`\mathbb{Z}[X] = X \to_0 \mathbb{Z}` is tensored with a
ring along its canonical $`\mathbb{Z}`-module structure; the bundled
{name}`Representation.ofMulAction` is the form the representation-theory API is stated in.

Neither {name}`Finsupp.comapDistribMulAction` nor {forward}`TauCeti.comapSMulCommClass` is a global
instance: the first would conflict with the coefficientwise action, and the second is stated for it.
A consumer installs both with {lit}`attribute [local instance]`, the way
{module}`Mathlib.Data.Finsupp.SMul` states its own lemmas about the action.

## Main declarations

* {forward}`TauCeti.comapSMulCommClass`: pushing the support forward commutes with the
  coefficientwise scalars.
* {forward}`TauCeti.ofDistribMulActionComapEquiv`: the permutation module $`X \to_0 R` is the
  permutation representation $`R[X]`.
-/

public section

namespace TauCeti

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable {R : Type*} {G : Type*} [Monoid G] {X : Type*} [MulAction G X]

/-- *Pushing the support forward commutes with the coefficientwise scalars*, for any distributive
scalar action on the coefficients. For $`X \to_0 R` over a commutative semiring $`R`, this is what
makes the permutation module, with the action of {name}`Finsupp.comapDistribMulAction`, a
representation of {lean}`G` over $`R`. Like that action it is not a global instance; a consumer who
wants {name}`Representation.ofDistribMulAction` installs both with
{lit}`attribute [local instance]`. -/
theorem comapSMulCommClass {S M : Type*} [AddCommMonoid M] [DistribSMul S M] :
    SMulCommClass G S (X →₀ M) where
  smul_comm g s f := by simp only [Finsupp.comapSMul_def, Finsupp.mapDomain_smul]

attribute [local instance] comapSMulCommClass

variable (R G X) [CommSemiring R]

/-- *The permutation module on a {lean}`G`-set is the permutation representation.* The
{lean}`G`-module {lean}`X →₀ R`, whose action pushes the support forward
({name}`Finsupp.comapDistribMulAction`), is {lean}`Representation.ofMulAction R G X` read through
the coefficients: this is the bridge between the unbundled {name}`DistribMulAction` form of a
permutation module and the bundled representation. -/
noncomputable def ofDistribMulActionComapEquiv :
    (_root_.Representation.ofDistribMulAction R G (X →₀ R)).Equiv
      (_root_.Representation.ofMulAction R G X) :=
  _root_.Representation.Equiv.mk (MonoidAlgebra.coeffLinearEquiv R).symm fun g => by
    ext x r
    simp

variable {R X}

/-- {name}`TauCeti.ofDistribMulActionComapEquiv` is the identification of coefficients. -/
@[simp]
theorem ofDistribMulActionComapEquiv_apply (f : X →₀ R) :
    ofDistribMulActionComapEquiv R G X f = MonoidAlgebra.ofCoeff f := (rfl)

/-- {name}`TauCeti.ofDistribMulActionComapEquiv` reads the coefficients back off $`R[X]`. -/
@[simp]
theorem ofDistribMulActionComapEquiv_symm_apply (x : MonoidAlgebra R X) :
    (ofDistribMulActionComapEquiv R G X).symm x = x.coeff := (rfl)

end TauCeti

end
