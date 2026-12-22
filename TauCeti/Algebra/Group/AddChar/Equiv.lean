/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Equiv.TypeTags
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting additive characters along equivalences

Precomposing an additive character of $`B` with an additive equivalence $`e : A \simeq_{+} B` yields
an additive character of $`A`. Since $`\operatorname{AddChar}(\_, M)` carries the pointwise
multiplicative monoid structure, this defines a multiplicative isomorphism
{forward}`AddChar.congrLeft` of $`e`, a multiplicative equivalence from {lean}`AddChar` $`(B, M)` to
$`\operatorname{AddChar}(A, M)`, built from Mathlib's {name}`AddChar.toMonoidHomMulEquiv`,
{name}`MulEquiv.monoidHomCongrLeft`, and {name}`AddEquiv.toMultiplicative`.

## Main definitions

* {forward}`AddChar.congrLeft`: precomposition with $`e : A \simeq_{+} B` as a multiplicative
  equivalence $`\operatorname{AddChar}(B, M) \simeq_{*} \operatorname{AddChar}(A, M)`.
-/

public section

namespace AddChar

variable {A B M : Type*} [AddMonoid A] [AddMonoid B] [CommMonoid M]

/-- Precomposition with an additive equivalence {lean}`e : A ≃+ B` induces a multiplicative
isomorphism {lean}`AddChar B M ≃* AddChar A M`. -/
def congrLeft (e : A ≃+ B) : AddChar B M ≃* AddChar A M :=
  toMonoidHomMulEquiv.trans
    ((MulEquiv.monoidHomCongrLeft (AddEquiv.toMultiplicative e.symm)).trans
      toMonoidHomMulEquiv.symm)

/-- Precomposing a character {lean}`ψ` along {lean}`e : A ≃+ B` evaluates at $`a : A` as
{lean}`ψ (e a)`. -/
@[simp]
theorem congrLeft_apply (e : A ≃+ B) (ψ : AddChar B M) (a : A) :
    congrLeft e ψ a = ψ (e a) := by
  simp [congrLeft, toMonoidHomMulEquiv]

/-- The inverse of {lean}`(congrLeft e : AddChar B M ≃* AddChar A M)` is
{lean}`(congrLeft e.symm : AddChar A M ≃* AddChar B M)`. -/
@[simp]
theorem congrLeft_symm (e : A ≃+ B) :
    (congrLeft e : AddChar B M ≃* AddChar A M).symm = congrLeft e.symm := by
  ext ψ b
  simp [congrLeft, toMonoidHomMulEquiv]

end AddChar
