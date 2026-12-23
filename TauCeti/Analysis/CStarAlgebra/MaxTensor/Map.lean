/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Norm

set_option doc.verso true

/-!
# Functoriality and flip invariance of the maximal C\*-norm

Let $`A`, $`A'` and $`B`, $`B'` be C\*-algebras. A commuting pair of representations
$`(\pi, \rho)` of $`A'` and $`B'` pulls back along star homomorphisms $`\varphi : A \to A'` and
$`\psi : B \to B'` to the commuting pair $`(\pi \circ \varphi, \rho \circ \psi)` of $`A` and $`B`
({forward}`TauCeti.CommutingRepresentationPair.comp`), whose integrated form is that of
$`(\pi, \rho)` composed with
$`\varphi \otimes \psi : A \otimes_{\mathbb{C}} B \to A' \otimes_{\mathbb{C}} B'`
({forward}`TauCeti.CommutingRepresentationPair.tensorHom_comp`). Taking suprema,
$`\varphi \otimes \psi` is *contractive for the maximal norms*,
$`\|(\varphi \otimes \psi)(x)\|_{\max} \le \|x\|_{\max}`
({forward}`TauCeti.maxTensorNorm_mapNonUnitalStarAlgHom_le`).

Swapping the two representations of a commuting pair of $`A` and $`B` gives a commuting pair of
$`B` and $`A` ({forward}`TauCeti.CommutingRepresentationPair.swap`), whose integrated form agrees
with the original one along the flip $`A \otimes_{\mathbb{C}} B \simeq B \otimes_{\mathbb{C}} A`
because the two ranges commute. So the maximal norm is *invariant under the flip*
({forward}`TauCeti.maxTensorNorm_comm`).

The Hilbert spaces of commuting pairs range over the universe $`\max(u, v)` for
$`A : \mathrm{Type}\ u` and $`B : \mathrm{Type}\ v`, so the functoriality is stated for
$`A, A' : \mathrm{Type}\ u` and $`B, B' : \mathrm{Type}\ v`.

## Main declarations

* {forward}`TauCeti.CommutingRepresentationPair.comp`: the pullback of a commuting pair.
* {forward}`TauCeti.CommutingRepresentationPair.swap`: the swapped commuting pair.
* {forward}`TauCeti.maxTensorNorm_mapNonUnitalStarAlgHom_le`:
  $`\|(\varphi \otimes \psi)(x)\|_{\max} \le \|x\|_{\max}`.
* {forward}`TauCeti.maxTensorNorm_comm`: $`\|\tau(x)\|_{\max} = \|x\|_{\max}` for the flip
  $`\tau`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.2.5–II.9.2.6 (functoriality of C\*-tensor products).
-/

public section

noncomputable section

open TensorProduct

universe u v

namespace TauCeti

namespace CommutingRepresentationPair

variable {A A' : Type u} {B B' : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B']

/-- The *pullback* of a commuting pair $`(\pi, \rho)` of {lean}`A'` and {lean}`B'` along star
homomorphisms $`\varphi : A \to A'` and $`\psi : B \to B'`: the commuting pair
$`(\pi \circ \varphi, \rho \circ \psi)` of {lean}`A` and {lean}`B` on the same Hilbert space. -/
abbrev comp (p : CommutingRepresentationPair A' B') (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') :
    CommutingRepresentationPair A B where
  H := p.H
  left := p.left.comp φ
  right := p.right.comp ψ
  commute a b := p.commute (φ a) (ψ b)

/-- The left representation of the pullback is $`\pi \circ \varphi`. -/
@[simp]
theorem comp_left_apply (p : CommutingRepresentationPair A' B') (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : B →⋆ₙₐ[ℂ] B') (a : A) : (p.comp φ ψ).left a = p.left (φ a) :=
  (rfl)

/-- The right representation of the pullback is $`\rho \circ \psi`. -/
@[simp]
theorem comp_right_apply (p : CommutingRepresentationPair A' B') (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : B →⋆ₙₐ[ℂ] B') (b : B) : (p.comp φ ψ).right b = p.right (ψ b) :=
  (rfl)

/-- The integrated form of the pullback is the integrated form of $`(\pi, \rho)` composed with
$`\varphi \otimes \psi`. -/
theorem tensorHom_comp (p : CommutingRepresentationPair A' B') (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : B →⋆ₙₐ[ℂ] B') (x : A ⊗[ℂ] B) :
    (p.comp φ ψ).tensorHom x =
      p.tensorHom (Algebra.TensorProduct.mapNonUnitalStarAlgHom φ ψ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add (p.comp φ ψ).tensorHom, hx, hy,
      map_add (Algebra.TensorProduct.mapNonUnitalStarAlgHom φ ψ), map_add p.tensorHom]
  | tmul a b => simp

end CommutingRepresentationPair

namespace CommutingRepresentationPair

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The *swap* of a commuting pair $`(\pi, \rho)` of {lean}`A` and {lean}`B`: the commuting pair
$`(\rho, \pi)` of {lean}`B` and {lean}`A` on the same Hilbert space. -/
abbrev swap (p : CommutingRepresentationPair A B) : CommutingRepresentationPair B A where
  H := p.H
  left := p.right
  right := p.left
  commute b a := (p.commute a b).symm

/-- The left representation of the swapped pair is $`\rho`. -/
@[simp]
theorem swap_left_apply (p : CommutingRepresentationPair A B) (b : B) :
    p.swap.left b = p.right b :=
  (rfl)

/-- The right representation of the swapped pair is $`\pi`. -/
@[simp]
theorem swap_right_apply (p : CommutingRepresentationPair A B) (a : A) :
    p.swap.right a = p.left a :=
  (rfl)

/-- Swapping twice gives back the original commuting pair. -/
@[simp]
theorem swap_swap (p : CommutingRepresentationPair A B) : p.swap.swap = p :=
  (rfl)

/-- The integrated form of the swapped pair, composed with the flip, is the integrated form of
the original pair: $`\rho(b) \cdot \pi(a) = \pi(a) \cdot \rho(b)` because the two ranges commute. -/
theorem tensorHom_swap_comm (p : CommutingRepresentationPair A B) (x : A ⊗[ℂ] B) :
    p.swap.tensorHom (TensorProduct.comm ℂ A B x) = p.tensorHom x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add (TensorProduct.comm ℂ A B), map_add p.swap.tensorHom, hx, hy,
      map_add p.tensorHom]
  | tmul a b => simpa using (p.commute a b).symm.eq

end CommutingRepresentationPair

open CommutingRepresentationPair

/-- *Functoriality of the maximal norm*: star homomorphisms $`\varphi : A \to A'` and
$`\psi : B \to B'` give $`\|(\varphi \otimes \psi)(x)\|_{\max} \le \|x\|_{\max}`. -/
theorem maxTensorNorm_mapNonUnitalStarAlgHom_le {A A' : Type u} {B B' : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (x : A ⊗[ℂ] B) :
    maxTensorNorm A' B' (Algebra.TensorProduct.mapNonUnitalStarAlgHom φ ψ x) ≤
      maxTensorNorm A B x :=
  maxTensorNorm_le_of_forall fun p ↦ by
    rw [← tensorHom_comp]
    exact norm_tensorHom_le_maxTensorNorm _ x

/-- *Flip invariance of the maximal norm*: $`\|\tau(x)\|_{\max} = \|x\|_{\max}` for the flip
$`\tau : A \otimes_{\mathbb{C}} B \simeq B \otimes_{\mathbb{C}} A`. -/
@[simp]
theorem maxTensorNorm_comm {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (x : A ⊗[ℂ] B) :
    maxTensorNorm B A (TensorProduct.comm ℂ A B x) = maxTensorNorm A B x := by
  refine le_antisymm (maxTensorNorm_le_of_forall fun p ↦ ?_)
    (maxTensorNorm_le_of_forall fun p ↦ ?_)
  · rw [← p.swap_swap, tensorHom_swap_comm]
    exact norm_tensorHom_le_maxTensorNorm _ x
  · rw [← tensorHom_swap_comm]
    exact norm_tensorHom_le_maxTensorNorm _ _

end TauCeti
