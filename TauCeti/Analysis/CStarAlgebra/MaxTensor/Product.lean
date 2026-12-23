/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Norm
public import TauCeti.Analysis.CStarAlgebra.TensorProduct

set_option doc.verso true

/-!
# The maximal C\*-tensor product

Let $`A` and $`B` be (possibly non-unital) C\*-algebras. The maximal C\*-norm
{name}`TauCeti.maxTensorNorm` is a C\*-norm on $`A \otimes_{\mathbb{C}} B`
({forward}`TauCeti.maxCStarTensorNorm`). The completion of $`A \otimes_{\mathbb{C}} B` in it is the
*maximal tensor product* {forward}`TauCeti.MaxTensorProduct` (written A ⊗max B in the
literature; this file declares no notation for it), the C\*-tensor product
{name}`TauCeti.CStarTensorProduct` of the maximal norm, with the star homomorphism
{name}`TauCeti.CStarTensorProduct.of` (applied to {forward}`TauCeti.maxCStarTensorNorm`) from
$`A \otimes_{\mathbb{C}} B`, which is injective, isometric for the maximal norm and has dense range.

*Universal property.* Commuting star homomorphisms $`\varphi : A \to C` and $`\psi : B \to C`
into a C\*-algebra $`C` in the universe $`\max(u, v)` integrate to a star homomorphism
$`a \otimes b \mapsto \varphi(a) * \psi(b)` on $`A \otimes_{\mathbb{C}} B` bounded by the maximal
norm ({name}`TauCeti.norm_liftNonUnitalStarAlgHom_le_maxTensorNorm`), which extends uniquely to
{forward}`TauCeti.MaxTensorProduct` ({forward}`TauCeti.MaxTensorProduct.lift`, with
{forward}`TauCeti.MaxTensorProduct.lift_of_tmul` and the uniqueness
{name}`TauCeti.CStarTensorProduct.starAlgHom_ext`).
In particular every commuting pair of representations of $`A` and $`B` integrates to a
representation of {forward}`TauCeti.MaxTensorProduct`
({forward}`TauCeti.CommutingRepresentationPair.maxTensorHom`).

## Main declarations

* {forward}`TauCeti.maxCStarTensorNorm`: the maximal norm as a C\*-norm.
* {forward}`TauCeti.MaxTensorProduct`: the completion of $`A \otimes_{\mathbb{C}} B` in it, a
  C\*-algebra.
* {forward}`TauCeti.MaxTensorProduct.lift`: the universal property.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.2.1–II.9.2.3.
-/

public section

noncomputable section

open TensorProduct

universe u v

namespace TauCeti

variable (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The maximal norm {name}`TauCeti.maxTensorNorm` as a C\*-norm on {lean}`A ⊗[ℂ] B`. -/
def maxCStarTensorNorm : CStarTensorNorm A B where
  toFun := maxTensorNorm A B
  map_zero' := maxTensorNorm_zero
  add_le' := maxTensorNorm_add_le
  neg' := maxTensorNorm_neg
  eq_zero_of_map_eq_zero' _ := maxTensorNorm_eq_zero_iff.1
  smul' := maxTensorNorm_smul
  mul_le' := maxTensorNorm_mul_le
  star_mul_self_le' x := (maxTensorNorm_star_mul_self x).ge

@[simp]
theorem maxCStarTensorNorm_apply (x : A ⊗[ℂ] B) : maxCStarTensorNorm A B x = maxTensorNorm A B x :=
  (rfl)

/-- The *maximal tensor product* of C\*-algebras {lean}`A` and {lean}`B`: the completion of the
algebraic tensor product {lean}`A ⊗[ℂ] B` in the maximal C\*-norm. It is a C\*-algebra, and the
canonical map {lean}`TauCeti.CStarTensorProduct.of (TauCeti.maxCStarTensorNorm A B)` from
{lean}`A ⊗[ℂ] B` is injective and isometric with dense range. -/
abbrev MaxTensorProduct : Type (max u v) :=
  CStarTensorProduct (maxCStarTensorNorm A B)

namespace MaxTensorProduct

open CStarTensorProduct

variable {A B}

/-- $`\|a \otimes b\| = \|a\| \|b\|` in {lean}`MaxTensorProduct A B`. -/
theorem norm_of_tmul (a : A) (b : B) :
    ‖of (maxCStarTensorNorm A B) (a ⊗ₜ b)‖ = ‖a‖ * ‖b‖ := by
  rw [norm_of, maxCStarTensorNorm_apply, maxTensorNorm_tmul]

variable {C : Type (max u v)} [NonUnitalCStarAlgebra C] (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C)
  (h : ∀ a b, Commute (φ a) (ψ b))

/-- *The universal property of {lean}`MaxTensorProduct A B`.* Commuting star homomorphisms
{lean}`φ : A → C` and {lean}`ψ : B → C` into a C\*-algebra {lean}`C` in the universe
$`\max(u, v)` extend to the star homomorphism {lean}`MaxTensorProduct A B → C` sending
$`a \otimes b` to $`\varphi(a) * \psi(b)` ({forward}`TauCeti.MaxTensorProduct.lift_of_tmul`); it
is unique by {name}`TauCeti.CStarTensorProduct.starAlgHom_ext`. -/
def lift : MaxTensorProduct A B →⋆ₙₐ[ℂ] C :=
  extend (Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h)
    (norm_liftNonUnitalStarAlgHom_le_maxTensorNorm φ ψ h)

/-- On $`A \otimes_{\mathbb{C}} B`, the extension is the integrated form
$`a \otimes b \mapsto \varphi(a) * \psi(b)`. -/
@[simp]
theorem lift_of (x : A ⊗[ℂ] B) :
    lift φ ψ h (of (maxCStarTensorNorm A B) x) =
      Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h x :=
  extend_of _ _ x

/-- The extension sends $`a \otimes b` to {lean}`φ a * ψ b`. -/
theorem lift_of_tmul (a : A) (b : B) :
    lift φ ψ h (of (maxCStarTensorNorm A B) (a ⊗ₜ b)) = φ a * ψ b := by
  rw [lift_of, Algebra.TensorProduct.liftNonUnitalStarAlgHom_tmul]

/-- Composing the extension with the canonical map recovers the integrated form. -/
@[simp]
theorem lift_comp_of :
    (lift φ ψ h).comp (of (maxCStarTensorNorm A B)) =
      Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h :=
  NonUnitalStarAlgHom.ext (lift_of φ ψ h)

end MaxTensorProduct

namespace CommutingRepresentationPair

open MaxTensorProduct

variable {A B}

/-- The representation of {lean}`MaxTensorProduct A B` integrating a commuting pair of
representations of {lean}`A` and {lean}`B`, $`a \otimes b \mapsto \pi(a) * \rho(b)`. -/
def maxTensorHom (p : CommutingRepresentationPair A B) :
    MaxTensorProduct A B →⋆ₙₐ[ℂ] (p.H →L[ℂ] p.H) :=
  lift p.left p.right p.commute

/-- On $`A \otimes_{\mathbb{C}} B`, the representation of {lean}`MaxTensorProduct A B` is the
integrated form of the pair. -/
@[simp]
theorem maxTensorHom_of (p : CommutingRepresentationPair A B) (x : A ⊗[ℂ] B) :
    p.maxTensorHom (CStarTensorProduct.of (maxCStarTensorNorm A B) x) = p.tensorHom x := by
  rw [maxTensorHom, lift_of, tensorHom_def]

end CommutingRepresentationPair

end TauCeti
