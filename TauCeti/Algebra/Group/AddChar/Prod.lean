/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import TauCeti.Algebra.Group.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive characters of a product

An additive character of $`A \times B` is the same as a pair of additive characters of $`A` and
$`B`: a character $`\psi` gives its restrictions $`a \mapsto \psi (a, 0)` and
$`b \mapsto \psi (0, b)`, and a pair $`(\psi_1, \psi_2)` gives
$`(a, b) \mapsto \psi_1(a) \cdot \psi_2(b)`. Since Mathlib's {name}`AddChar` $`A` $`M` is a
commutative monoid, written multiplicatively, this is a multiplicative equivalence. It is Tau Ceti's
{name}`MonoidHom.coprodEquiv` transported along Mathlib's {name}`AddChar.toMonoidHomMulEquiv`, with
Mathlib's {name}`MulEquiv.prodMultiplicative` for the identification of
{forward_lean}`Multiplicative (A × B)` with {forward_lean}`Multiplicative A × Multiplicative B`.

## Main definitions

* {forward}`AddChar.coprodEquiv`: the multiplicative equivalence
  $`\operatorname{AddChar}(A, M) \times \operatorname{AddChar}(B, M) \simeq_{*} \operatorname{AddChar}(A \times B, M)`.
-/

public section

namespace AddChar

variable {A B M : Type*} [AddMonoid A] [AddMonoid B] [CommMonoid M]

/-- Additive characters of $`A \times B` are pairs of additive characters of {lean}`A` and
{lean}`B`: the pair $`(\psi_1, \psi_2)` gives the character
$`(a, b) \mapsto \psi_1(a) \cdot \psi_2(b)`. -/
noncomputable def coprodEquiv : AddChar A M × AddChar B M ≃* AddChar (A × B) M :=
  ((toMonoidHomMulEquiv.prodCongr toMonoidHomMulEquiv).trans MonoidHom.coprodEquiv).trans
    ((MulEquiv.monoidHomCongrLeft (MulEquiv.prodMultiplicative (G := A) (H := B)).symm).trans
      toMonoidHomMulEquiv.symm)

/-- The character attached to a pair $`(\psi_1, \psi_2)` sends $`(a, b)` to
$`\psi_1(a) \cdot \psi_2(b)`. -/
@[simp]
theorem coprodEquiv_apply (ψ : AddChar A M × AddChar B M) (x : A × B) :
    coprodEquiv ψ x = ψ.1 x.1 * ψ.2 x.2 := by
  simp [coprodEquiv, toMonoidHomMulEquiv]

/-- The first character attached to {lean}`ψ` is its restriction $`a \mapsto \psi (a, 0)`. -/
@[simp]
theorem coprodEquiv_symm_apply_fst (ψ : AddChar (A × B) M) (a : A) :
    (coprodEquiv.symm ψ).1 a = ψ (a, 0) := by
  simp [coprodEquiv, toMonoidHomMulEquiv]

/-- The second character attached to {lean}`ψ` is its restriction $`b \mapsto \psi (0, b)`. -/
@[simp]
theorem coprodEquiv_symm_apply_snd (ψ : AddChar (A × B) M) (b : B) :
    (coprodEquiv.symm ψ).2 b = ψ (0, b) := by
  simp [coprodEquiv, toMonoidHomMulEquiv]

end AddChar
