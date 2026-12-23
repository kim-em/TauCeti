/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Product
public import TauCeti.Analysis.CStarAlgebra.TensorProduct.Unital

set_option doc.verso true

/-!
# The maximal tensor product of unital C⋆-algebras

Let $`A` and $`B` be unital C⋆-algebras. Like every C⋆-tensor product of unital C⋆-algebras, the
maximal tensor product $`A \otimes_{\max} B` ({forward_lean}`TauCeti.MaxTensorProduct A B`) is a
unital C⋆-algebra with unit $`1 \otimes 1` ({name}`TauCeti.CStarTensorProduct.instCStarAlgebra`),
with the unital star homomorphisms $`a \mapsto a \otimes 1` and $`b \mapsto 1 \otimes b`
({name}`TauCeti.CStarTensorProduct.includeLeft`, {name}`TauCeti.CStarTensorProduct.includeRight`).
For unital commuting star homomorphisms $`\varphi : A \to C` and $`\psi : B \to C` into a unital
C⋆-algebra, the extension {forward_lean}`TauCeti.MaxTensorProduct.lift φ ψ` of the universal
property is unital ({forward}`TauCeti.MaxTensorProduct.liftStarAlgHom`), and it restricts to
$`\varphi` and $`\psi` along the two inclusions.

## Main declarations

* {forward}`TauCeti.MaxTensorProduct.liftStarAlgHom`: the unital form of the universal property.

## References

* B. Blackadar, _Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras_,
  II.9.2.1–II.9.2.3 (the maximal tensor product and its universal property).
-/

public section

noncomputable section

open UniformSpace TensorProduct

universe u v

namespace TauCeti

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]

namespace MaxTensorProduct

open CStarTensorProduct

variable {C : Type (max u v)} [CStarAlgebra C] (φ : A →⋆ₐ[ℂ] C) (ψ : B →⋆ₐ[ℂ] C)
  (h : ∀ a b, Commute (φ a) (ψ b))

/-- *The universal property for unital algebras.* Commuting unital star homomorphisms
{lean}`φ : A → C` and {lean}`ψ : B → C` into a unital C⋆-algebra {lean}`C` in the universe
$`\max(u, v)` extend to the unital star homomorphism {lean}`MaxTensorProduct A B → C` sending
$`a \otimes b` to $`\varphi(a) \psi(b)`. -/
def liftStarAlgHom : MaxTensorProduct A B →⋆ₐ[ℂ] C where
  __ := lift φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom h
  map_one' := by simpa using lift_of_tmul φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom h 1 1
  commutes' r := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      congrArg (r • ·) (lift_of_tmul φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom h 1 1)

/-- On $`A \otimes_{\mathbb{C}} B`, the unital extension is the integrated form
$`a \otimes b \mapsto \varphi(a) \psi(b)`, Mathlib's {name}`Algebra.TensorProduct.lift`. -/
@[simp]
theorem liftStarAlgHom_of (x : A ⊗[ℂ] B) :
    liftStarAlgHom φ ψ h (of (maxCStarTensorNorm A B) x) =
      Algebra.TensorProduct.lift φ.toAlgHom ψ.toAlgHom h x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact lift_of_tmul φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom h a b
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The unital extension sends $`a \otimes b` to {lean}`φ a * ψ b`. -/
theorem liftStarAlgHom_of_tmul (a : A) (b : B) :
    liftStarAlgHom φ ψ h (of (maxCStarTensorNorm A B) (a ⊗ₜ b)) = φ a * ψ b :=
  lift_of_tmul φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom h a b

/-- The unital extension restricts to {lean}`φ` along $`a \mapsto a \otimes 1`. -/
@[simp]
theorem liftStarAlgHom_comp_includeLeft :
    (liftStarAlgHom φ ψ h).comp (includeLeft (maxCStarTensorNorm A B)) = φ :=
  StarAlgHom.ext fun a ↦ by simp

/-- The unital extension restricts to {lean}`ψ` along $`b \mapsto 1 \otimes b`. -/
@[simp]
theorem liftStarAlgHom_comp_includeRight :
    (liftStarAlgHom φ ψ h).comp (includeRight (maxCStarTensorNorm A B)) = ψ :=
  StarAlgHom.ext fun b ↦ by simp

end MaxTensorProduct

end TauCeti
