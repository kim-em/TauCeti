/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
import TauCeti.FieldTheory.Finite.InvolutionNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Hermitian spaces over finite fields

Let $`\sigma` be an involution of a finite field $`E` that is not the identity. Every element fixed
by $`\sigma` is a norm $`\sigma(z) \cdot z` ({name}`TauCeti.FiniteField.exists_apply_mul_self_eq`),
so every finite-dimensional hermitian space has an orthonormal basis
({name}`TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite`) and is isometric to the standard one
$`\sum_i \sigma(x_i) y_i`. For a quadratic extension of finite fields
$`\mathbb{F}_{q^2}/\mathbb{F}_q`, the nontrivial automorphism is such an involution: the instance
{name (scope := "TauCeti.FieldTheory.Galois.Basic")}`Algebra.IsQuadraticExtension.ringHomInvPair`
supplies {lean}`∀ {E : Type} [Field E] (σ : E →+* E) [RingHomInvPair σ σ], RingHomInvPair σ σ`.

## Main statements

* {forward}`TauCeti.SignedHermitianSpace.exists_basis_form_eq_ite_of_finite`: over a finite field
  with a nontrivial involution, every finite-dimensional hermitian space has an orthonormal basis.
* {forward}`TauCeti.SignedHermitianSpace.equivalent_standard_of_finite`: over a finite field with a
  nontrivial involution, every finite-dimensional hermitian space is isometric to the standard one.
-/

public section

open Module

namespace TauCeti.SignedHermitianSpace

variable {E V : Type*} [Field E] [Finite E] {σ : E →+* E} [RingHomInvPair σ σ] [AddCommGroup V]
  [Module E V] [FiniteDimensional E V] (H : SignedHermitianSpace E V σ 1)

/-- *Hermitian spaces over finite fields have orthonormal bases.* For an involution {lean}`σ` of a
finite field {lean}`E` that is not the identity, every finite-dimensional hermitian space has an
orthonormal basis. -/
theorem exists_basis_form_eq_ite_of_finite (hσ : ∃ z, σ z ≠ z) :
    ∃ b : Basis (Fin (finrank E V)) E V,
      ∀ i j, H.form (b i) (b j) = if i = j then 1 else 0 :=
  have ⟨_, hz⟩ := hσ
  H.exists_basis_form_eq_ite hσ fun _ ha ↦
    FiniteField.exists_apply_mul_self_eq (fun _ ↦ RingHomInvPair.comp_apply_eq₂) hz ha

/-- *Classification of hermitian spaces over finite fields.* For an involution {lean}`σ` of a finite
field {lean}`E` that is not the identity, every finite-dimensional hermitian space is isometric to
the standard space $`\sum_i \sigma(x_i) y_i` of the same dimension. -/
theorem equivalent_standard_of_finite (hσ : ∃ z, σ z ≠ z) :
    Equivalent H (standard σ (Fin (finrank E V))) := by
  obtain ⟨b, hb⟩ := H.exists_basis_form_eq_ite_of_finite hσ
  exact (H.isometryEquivStandard b hb).equivalent

end TauCeti.SignedHermitianSpace
