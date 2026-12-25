/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.FieldTheory.Finite.NormOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary group of a signed hermitian line

Let $`K` be a field with an involution $`\sigma`. The *norm-one units*
$`\{c \in K^\times \mid \sigma(c) \cdot c = 1\}` ({name}`TauCeti.normOneSubgroup`) act on every
$`\sigma`-sesquilinear form by scalar multiplication, through isometries. On a line, a space of
dimension one, these are all the isometries of a left-separating form
({name}`LinearMap.normOneSubgroupEquivIsometryGroup`); in particular the unitary group of a signed
hermitian line, of either sign, is the group of norm-one units.

For a quadratic extension of finite fields $`E/F` with its nontrivial automorphism $`\sigma`, there
are $`q + 1` norm-one units, where $`|F| = q` ({name}`TauCeti.FiniteField.card_normOneSubgroup`). So
every left-separating $`\sigma`-sesquilinear form on an $`E`-line has $`q + 1` isometries
({forward}`LinearMap.card_isometryGroup_of_finrank_eq_one`). This gives
$`|U_1(\mathbb{F}_q)| = q + 1`
({forward}`TauCeti.SignedHermitianSpace.card_isometryGroup_of_finrank_eq_one`), against
$`|\operatorname{GL}_1(\mathbb{F}_q)| = q - 1`.
-/

public section

open Module

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {σ : E ≃ₐ[F] E}

/-- For a quadratic extension $`E/F` of finite fields, with $`|F| = q` and its nontrivial
automorphism {lean}`σ`, a left-separating {lean}`σ`-sesquilinear form on a line over {lean}`E` has
$`q + 1` isometries. -/
theorem LinearMap.card_isometryGroup_of_finrank_eq_one [Finite E] (hσ : σ ≠ 1) {V : Type*}
    [AddCommGroup V] [Module E V] {B : V →ₛₗ[(σ : E →+* E)] V →ₗ[E] E} (hB : B.SeparatingLeft)
    (hV : finrank E V = 1) : Nat.card B.isometryGroup = Nat.card F + 1 := by
  rw [← Nat.card_congr (B.normOneSubgroupEquivIsometryGroup hB hV).toEquiv,
    TauCeti.FiniteField.card_normOneSubgroup hσ]

namespace TauCeti.SignedHermitianSpace

/-- *$`|U_1(\mathbb{F}_q)| = q + 1`.* For a quadratic extension $`E/F` of finite fields, with
$`|F| = q` and its nontrivial automorphism {lean}`σ`, the unitary group of a signed hermitian line
over {lean}`E` has $`q + 1` elements. -/
theorem card_isometryGroup_of_finrank_eq_one [Finite E]
    (hσ : σ ≠ 1) {ε : ℤˣ} {V : Type*} [AddCommGroup V] [Module E V]
    (H : SignedHermitianSpace E V (σ : E →+* E) ε) (hV : finrank E V = 1) :
    Nat.card H.form.isometryGroup = Nat.card F + 1 :=
  LinearMap.card_isometryGroup_of_finrank_eq_one hσ H.separatingLeft hV

end TauCeti.SignedHermitianSpace
