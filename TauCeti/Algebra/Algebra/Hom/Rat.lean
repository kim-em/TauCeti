/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Algebra.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Ring homomorphisms out of $`\mathbb{Q}`-algebras

A ring homomorphism between $`\mathbb{Q}`-algebras is automatically $`\mathbb{Q}`-linear
({name}`RingHom.equivRatAlgHom`), so a finite-dimensional $`\mathbb{Q}`-algebra has only finitely
many ring homomorphisms into an integral domain that is a $`\mathbb{Q}`-algebra. For instance a
finite product of number fields has finitely many complex embeddings.

## Main declarations

* {forward}`Finite.ringHom_of_rat`: a ring homomorphism $`R \to K` is finite for a
  finite-dimensional $`\mathbb{Q}`-algebra $`R` and an integral domain $`K`.
* {forward}`RingEquiv.orderOf_toRatAlgEquiv`: the multiplicative order of a ring automorphism of a
  $`\mathbb{Q}`-algebra equals the order of its induced $`\mathbb{Q}`-algebra automorphism.
* {forward}`TauCeti.ratTensorProductAlgHomEquiv`: extend ring homomorphisms out of a rational
  algebra to algebra homomorphisms on its base change, using {name}`RingHom.equivRatAlgHom` and
  {name}`AlgHom.liftEquiv`.
-/

public section

/-- A finite-dimensional $`\mathbb{Q}`-algebra has finitely many ring homomorphisms into an integral
domain: they are its $`\mathbb{Q}`-algebra homomorphisms, which are linearly independent. -/
instance Finite.ringHom_of_rat {R K : Type*} [Ring R] [Algebra ℚ R] [Module.Finite ℚ R]
    [CommRing K] [IsDomain K] [Algebra ℚ K] : Finite (R →+* K) :=
  .of_equiv _ (RingHom.equivRatAlgHom R K).symm

/-- The multiplicative order of a ring automorphism of a $`\mathbb{Q}`-algebra equals the order of
the induced $`\mathbb{Q}`-algebra automorphism. -/
@[simp]
theorem RingEquiv.orderOf_toRatAlgEquiv {R : Type*} [Ring R] [Algebra ℚ R] (σ : R ≃+* R) :
    orderOf σ.toRatAlgEquiv = orderOf σ := by
  rw [← AlgEquiv.orderOf_toRingEquiv, RingEquiv.toRingEquiv_toRatAlgEquiv]

open scoped TensorProduct

namespace TauCeti

variable (A E B : Type*) [CommSemiring A] [Ring E] [Ring B]
  [Algebra ℚ A] [Algebra ℚ E] [Algebra A B]

/-- For rational algebras {lean}`A` and {lean}`E` and an {lean}`A`-algebra {lean}`B`, ring
homomorphisms {lean}`E →+* B` extend uniquely to {lean}`A`-algebra homomorphisms on
$`A \otimes_{\mathbb{Q}} E`. -/
def ratTensorProductAlgHomEquiv : (E →+* B) ≃ (A ⊗[ℚ] E →ₐ[A] B) :=
  letI : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ A)
  haveI : IsScalarTower ℚ A B := IsScalarTower.of_algebraMap_eq' rfl
  (RingHom.equivRatAlgHom E B).trans (AlgHom.liftEquiv ℚ A E B)

variable {A E B}

/-- On pure tensors, the extended homomorphism multiplies the images of the two factors. -/
@[simp]
theorem ratTensorProductAlgHomEquiv_tmul (f : E →+* B) (a : A) (e : E) :
    ratTensorProductAlgHomEquiv A E B f (a ⊗ₜ e) = algebraMap A B a * f e := by
  simp only [ratTensorProductAlgHomEquiv, Equiv.trans_apply, AlgHom.liftEquiv_tmul,
    RingHom.equivRatAlgHom_apply, RingHom.toRatAlgHom_apply, Algebra.smul_def]

/-- The inverse homomorphism evaluates {lean}`f` on tensors of the form {lean}`(1 ⊗ₜ e : A ⊗[ℚ] E)`.
-/
@[simp]
theorem ratTensorProductAlgHomEquiv_symm_apply (f : A ⊗[ℚ] E →ₐ[A] B) (e : E) :
    (ratTensorProductAlgHomEquiv A E B).symm f e = f (1 ⊗ₜ e) := by
  simpa only [ratTensorProductAlgHomEquiv_tmul, map_one, one_mul] using
    AlgHom.congr_fun ((ratTensorProductAlgHomEquiv A E B).apply_symm_apply f) (1 ⊗ₜ e)

end TauCeti
