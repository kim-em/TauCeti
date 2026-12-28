/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.CStarAlgebra.Hom

set_option doc.verso true

/-!
# The C\*-tensor product of unital C\*-algebras

Let $`A` and $`B` be unital C\*-algebras and $`N` a C\*-norm on $`A \otimes_{\mathbb{C}} B`. The
C\*-tensor product {name}`TauCeti.CStarTensorProduct` of $`N` is then a unital C\*-algebra with
unit $`1 \otimes 1` ({forward}`TauCeti.CStarTensorProduct.one_def`): the algebraic tensor
product with the norm $`N`, {name}`TauCeti.CStarTensorAlgebra` of $`N`, is a unital normed
algebra, and its completion carries Mathlib's unital ring, algebra and normed structures, which
extend the ones of the nonunital C\*-algebra {name}`TauCeti.CStarTensorProduct` of $`N`. The
canonical map {name}`TauCeti.CStarTensorProduct.of` for $`N` is unital
({forward}`TauCeti.CStarTensorProduct.ofStarAlgHom`).

The unital star homomorphisms $`a \mapsto a \otimes 1` and $`b \mapsto 1 \otimes b`
({forward}`TauCeti.CStarTensorProduct.includeLeft`,
{forward}`TauCeti.CStarTensorProduct.includeRight`) are injective, hence isometric, when the
other factor is nonzero. They have commuting ranges, and their products
$`(a \otimes 1)(1 \otimes b) = a \otimes b` span a dense subalgebra, so unital star
homomorphisms out of {name}`TauCeti.CStarTensorProduct` of $`N` are determined by their
composites with {forward}`TauCeti.CStarTensorProduct.includeLeft` and
{forward}`TauCeti.CStarTensorProduct.includeRight`
({forward}`TauCeti.CStarTensorProduct.starAlgHom_ext'`).

The maximal and minimal tensor products of $`A` and $`B`
(TauCeti.MaxTensorProduct in {module -checked}`TauCeti.Analysis.CStarAlgebra.MaxTensor.Product`
and TauCeti.MinTensorProduct in {module -checked}`TauCeti.Analysis.CStarAlgebra.MinTensor.Product`)
inherit all of this as the cases of the maximal and minimal norms.

## Main declarations

* {forward}`TauCeti.CStarTensorProduct.instCStarAlgebra`: {name}`TauCeti.CStarTensorProduct` of
  $`N` is a unital C\*-algebra, nonzero when $`A` and $`B` are
  ({forward}`TauCeti.CStarTensorProduct.instNontrivial`).
* {forward}`TauCeti.CStarTensorProduct.ofStarAlgHom`: the unital star homomorphism from
  $`A \otimes_{\mathbb{C}} B` to {name}`TauCeti.CStarTensorProduct` of $`N`.
* {forward}`TauCeti.CStarTensorProduct.includeLeft`,
  {forward}`TauCeti.CStarTensorProduct.includeRight`: the unital star homomorphisms
  $`a \mapsto a \otimes 1` and $`b \mapsto 1 \otimes b`, isometric for nonzero factors
  ({forward}`TauCeti.CStarTensorProduct.norm_includeLeft`,
  {forward}`TauCeti.CStarTensorProduct.norm_includeRight`; in simp normal form
  {forward}`TauCeti.CStarTensorNorm.map_tmul_one`,
  {forward}`TauCeti.CStarTensorNorm.map_one_tmul`).

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.1–II.9.2.
-/

public section

noncomputable section

open UniformSpace TensorProduct

universe u v

namespace TauCeti

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]

namespace CStarTensorAlgebra

variable (N : CStarTensorNorm A B)

/-- For unital {lean}`A` and {lean}`B`, {lean}`A ⊗[ℂ] B` with a C\*-norm is the unital ring
{lean}`A ⊗[ℂ] B`. -/
instance : Ring (CStarTensorAlgebra N) :=
  inferInstanceAs (Ring (A ⊗[ℂ] B))

/-- For unital {lean}`A` and {lean}`B`, {lean}`A ⊗[ℂ] B` with a C\*-norm is the complex algebra
{lean}`A ⊗[ℂ] B`. -/
instance : Algebra ℂ (CStarTensorAlgebra N) :=
  inferInstanceAs (Algebra ℂ (A ⊗[ℂ] B))

/-- For unital {lean}`A` and {lean}`B`, {lean}`A ⊗[ℂ] B` with a C\*-norm is a unital normed
ring. -/
instance : NormedRing (CStarTensorAlgebra N) where
  __ : NonUnitalNormedRing (CStarTensorAlgebra N) := inferInstance
  __ : Ring (CStarTensorAlgebra N) := inferInstance

/-- For unital {lean}`A` and {lean}`B`, {lean}`A ⊗[ℂ] B` with a C\*-norm is a normed
algebra. -/
instance : NormedAlgebra ℂ (CStarTensorAlgebra N) where
  __ : Algebra ℂ (CStarTensorAlgebra N) := inferInstance
  norm_smul_le := norm_smul_le

end CStarTensorAlgebra

namespace CStarTensorProduct

variable {N : CStarTensorNorm A B}

/-- *Units.* The C\*-tensor product of unital C\*-algebras is a unital C\*-algebra, the completion
of the unital normed algebra {lean}`A ⊗[ℂ] B` with the norm {lean}`N`, with unit $`1 \otimes 1`. -/
instance instCStarAlgebra : CStarAlgebra (CStarTensorProduct N) :=
  letI : CStarAlgebra (Completion (CStarTensorAlgebra N)) :=
    { toCStarRing := Completion.cstarRing fun x ↦ (CStarRing.norm_star_mul_self (x := x)).ge
      norm_smul_le := norm_smul_le }
  inferInstanceAs (CStarAlgebra (Completion (CStarTensorAlgebra N)))

/-- The canonical map {lean}`A ⊗[ℂ] B → CStarTensorProduct N` is unital. -/
@[simp]
theorem of_one : of N 1 = 1 := by
  rw [← coe_equiv_eq_of, map_one]
  -- the unit of `CStarTensorProduct N` is the unit of the completion, reached through the
  -- `CStarAlgebra` instance rather than syntactically as `Completion`'s `One`
  exact Completion.coe_one (CStarTensorAlgebra N)

/-- The unit of {lean}`CStarTensorProduct N` is $`1 \otimes 1`. -/
@[simp]
theorem of_one_tmul_one : of N ((1 : A) ⊗ₜ (1 : B)) = 1 := by
  rw [← Algebra.TensorProduct.one_def, of_one]

/-- The unit of {lean}`CStarTensorProduct N` is $`1 \otimes 1`. -/
theorem one_def : (1 : CStarTensorProduct N) = of N ((1 : A) ⊗ₜ (1 : B)) :=
  of_one_tmul_one.symm

/-- For nonzero unital {lean}`A` and {lean}`B`, the C\*-tensor product is nonzero, since
{lean}`A ⊗[ℂ] B` is nonzero and embeds in it. -/
instance instNontrivial [Nontrivial A] [Nontrivial B] : Nontrivial (CStarTensorProduct N) :=
  haveI := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left ℂ A B
    (algebraMap ℂ B).injective
  (of_injective (N := N)).nontrivial

variable (N)

/-- The canonical map {lean}`A ⊗[ℂ] B → CStarTensorProduct N` as a unital star homomorphism. -/
def ofStarAlgHom : A ⊗[ℂ] B →⋆ₐ[ℂ] CStarTensorProduct N where
  __ := of N
  map_one' := of_one
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

variable {N} in
@[simp]
theorem ofStarAlgHom_apply (x : A ⊗[ℂ] B) : ofStarAlgHom N x = of N x :=
  (rfl)

/-- The unital star homomorphism {lean}`A → CStarTensorProduct N`, $`a \mapsto a \otimes 1`. -/
def includeLeft : A →⋆ₐ[ℂ] CStarTensorProduct N where
  __ := (ofStarAlgHom N).toAlgHom.comp Algebra.TensorProduct.includeLeft
  map_star' a := by
    simpa [TensorProduct.star_tmul] using map_star (of N) (a ⊗ₜ (1 : B))

/-- The unital star homomorphism {lean}`B → CStarTensorProduct N`, $`b \mapsto 1 \otimes b`. -/
def includeRight : B →⋆ₐ[ℂ] CStarTensorProduct N where
  __ := (ofStarAlgHom N).toAlgHom.comp Algebra.TensorProduct.includeRight
  map_star' b := by
    simpa [TensorProduct.star_tmul] using map_star (of N) ((1 : A) ⊗ₜ b)

variable {N}

@[simp]
theorem includeLeft_apply (a : A) : includeLeft N a = of N (a ⊗ₜ 1) :=
  (rfl)

@[simp]
theorem includeRight_apply (b : B) : includeRight N b = of N (1 ⊗ₜ b) :=
  (rfl)

/-- For nonzero {lean}`B`, $`a \mapsto a \otimes 1` is injective. -/
theorem includeLeft_injective [Nontrivial B] : Function.Injective (includeLeft N) :=
  of_injective.comp (Algebra.TensorProduct.includeLeft_injective (S := ℂ)
    (algebraMap ℂ B).injective)

/-- For nonzero {lean}`A`, $`b \mapsto 1 \otimes b` is injective. -/
theorem includeRight_injective [Nontrivial A] : Function.Injective (includeRight N) :=
  of_injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap ℂ A).injective)

/-- For nonzero {lean}`B`, $`a \mapsto a \otimes 1` is isometric: $`\|a \otimes 1\| = \|a\|`. -/
theorem norm_includeLeft [Nontrivial B] (a : A) : ‖includeLeft N a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ includeLeft_injective a

/-- For nonzero {lean}`A`, $`b \mapsto 1 \otimes b` is isometric: $`\|1 \otimes b\| = \|b\|`. -/
theorem norm_includeRight [Nontrivial A] (b : B) : ‖includeRight N b‖ = ‖b‖ :=
  NonUnitalStarAlgHom.norm_map _ includeRight_injective b

variable (N) in
/-- For nonzero {lean}`B`, every C\*-norm satisfies $`N(a \otimes 1) = \|a\|`. This is the simp
normal form of {name}`TauCeti.CStarTensorProduct.norm_includeLeft`, as {tactic}`simp` rewrites
{lean}`‖includeLeft N a‖` to {lean}`N (a ⊗ₜ (1 : B))`. -/
@[simp]
theorem _root_.TauCeti.CStarTensorNorm.map_tmul_one [Nontrivial B] (a : A) :
    N (a ⊗ₜ (1 : B)) = ‖a‖ := by
  rw [← norm_of, ← includeLeft_apply, norm_includeLeft]

variable (N) in
/-- For nonzero {lean}`A`, every C\*-norm satisfies $`N(1 \otimes b) = \|b\|`. This is the simp
normal form of {name}`TauCeti.CStarTensorProduct.norm_includeRight`, as {tactic}`simp` rewrites
{lean}`‖includeRight N b‖` to {lean}`N ((1 : A) ⊗ₜ b)`. -/
@[simp]
theorem _root_.TauCeti.CStarTensorNorm.map_one_tmul [Nontrivial A] (b : B) :
    N ((1 : A) ⊗ₜ b) = ‖b‖ := by
  rw [← norm_of, ← includeRight_apply, norm_includeRight]

/-- $`(a \otimes 1)(1 \otimes b) = a \otimes b`. -/
theorem includeLeft_mul_includeRight (a : A) (b : B) :
    includeLeft N a * includeRight N b = of N (a ⊗ₜ b) := by
  rw [includeLeft_apply, includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

/-- $`(1 \otimes b)(a \otimes 1) = a \otimes b`. -/
theorem includeRight_mul_includeLeft (a : A) (b : B) :
    includeRight N b * includeLeft N a = of N (a ⊗ₜ b) := by
  rw [includeLeft_apply, includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

/-- The ranges of $`a \mapsto a \otimes 1` and $`b \mapsto 1 \otimes b` commute. -/
theorem commute_includeLeft_includeRight (a : A) (b : B) :
    Commute (includeLeft N a) (includeRight N b) := by
  rw [Commute, SemiconjBy, includeLeft_mul_includeRight, includeRight_mul_includeLeft]

/-- *Uniqueness for unital star homomorphisms.* Two unital star homomorphisms out of
{lean}`CStarTensorProduct N` into a C\*-algebra agree if they agree on $`a \otimes 1` and on
$`1 \otimes b`. -/
@[ext high]
theorem starAlgHom_ext' {C : Type*} [CStarAlgebra C] {φ ψ : CStarTensorProduct N →⋆ₐ[ℂ] C}
    (hA : φ.comp (includeLeft N) = ψ.comp (includeLeft N))
    (hB : φ.comp (includeRight N) = ψ.comp (includeRight N)) : φ = ψ := by
  have h := starAlgHom_ext (φ := φ.toNonUnitalStarAlgHom) (ψ := ψ.toNonUnitalStarAlgHom)
    fun a b ↦ by
      rw [← includeLeft_mul_includeRight]
      simpa using congr($hA a * $hB b)
  exact StarAlgHom.ext fun x ↦ congrArg (· x) h

end CStarTensorProduct

end TauCeti
