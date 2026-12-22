/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of a free commutative monoid

The free commutative monoid on an index type $`\sigma` is modelled as
{forward_lean}`Multiplicative (σ →₀ ℕ)`: its underlying additive monoid {forward_lean}`σ →₀ ℕ` is
the free $`\mathbb{N}`-module on $`\sigma`. This file records its universal property in the form
most useful for the functor of points of an affine semigroup: a homomorphism
{forward_lean}`Multiplicative (σ →₀ ℕ) →* M` to a commutative monoid $`M` is the same data as a
family $`\sigma \to M`.

The equivalence sends a homomorphism $`\chi` to its values
$`i \mapsto \chi(\operatorname{ofAdd}(\operatorname{single}(i, 1)))` on the standard generators, and
a family $`c : \sigma \to M` to the unique homomorphism extending it. This is the many-generator
version of Mathlib's {name}`powersHom`, of type
{lean}`∀ (M : Type) [Monoid M], M ≃ (Multiplicative ℕ →* M)` (the case of one generator), and the
monoid counterpart of
{name (scope := "TauCeti.Algebra.Group.FreeAbelianCharacter")}`TauCeti.freeAbelianCharEquiv` in
{module -checked}`TauCeti.Algebra.Group.FreeAbelianCharacter`: no invertibility is imposed on the
values. The two appear together whenever a semigroup splits as a product of a free commutative
monoid and a free abelian group, as the dual semigroup of a smooth cone does; the values of a
character on the free monoid factor may vanish, while those on the free abelian factor are units.

## Main definitions

* {forward}`TauCeti.freeCommMonoidCharEquiv`: the multiplicative equivalence
  {lean}`∀ (σ M : Type) [CommMonoid M], (Multiplicative (σ →₀ ℕ) →* M) ≃* (σ → M)`.

## References

The construction reuses Mathlib's group-algebra-free toolkit: the {name}`Finsupp.liftAddHom`
universal property of {forward_lean}`σ →₀ ℕ`, the $`\mathbb{N}`-power homomorphism
{name}`multiplesHom`, and the type-tag adjunction {name}`AddMonoidHom.toMultiplicativeLeft` from
{module}`Mathlib.Algebra.Group.TypeTags.Hom`.
-/

public section

namespace TauCeti

variable {σ : Type*} {M : Type*} [CommMonoid M]

/-- The universal property of the free commutative monoid {lean}`Multiplicative (σ →₀ ℕ)`: a
homomorphism to a commutative monoid {lean}`M` is the same data as a family $`\sigma \to M`. The
forward map reads off the values on the standard generators
{lean}`fun i : σ => Multiplicative.ofAdd (Finsupp.single i 1 : σ →₀ ℕ)`; the inverse extends a
family to the unique homomorphism through {name}`Finsupp.liftAddHom` and the $`\mathbb{N}`-power
homomorphism. -/
noncomputable def freeCommMonoidCharEquiv :
    (Multiplicative (σ →₀ ℕ) →* M) ≃* (σ → M) where
  toFun χ i := χ (Multiplicative.ofAdd (Finsupp.single i 1))
  invFun c := AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun i => (multiplesHom (Additive M)) (Additive.ofMul (c i)))
  map_mul' _ _ := rfl
  right_inv c := by ext; simp
  left_inv χ := by ext; simp

/-- The forward direction of {name}`freeCommMonoidCharEquiv` evaluates a character on the standard
generator indexed by {lean}`i`. -/
@[simp]
theorem freeCommMonoidCharEquiv_apply (χ : Multiplicative (σ →₀ ℕ) →* M) (i : σ) :
    freeCommMonoidCharEquiv χ i = χ (Multiplicative.ofAdd (Finsupp.single i 1)) :=
  (rfl)

/-- The inverse of {name}`freeCommMonoidCharEquiv` evaluates a finitely supported family of natural
exponents as the corresponding product of powers of the chosen coordinates. -/
@[simp]
theorem freeCommMonoidCharEquiv_symm_apply_ofAdd (c : σ → M) (m : σ →₀ ℕ) :
    (freeCommMonoidCharEquiv (M := M)).symm c (Multiplicative.ofAdd m) =
      m.prod fun i n => c i ^ n := by
  simp [freeCommMonoidCharEquiv, Finsupp.prod, Finsupp.sum]

/-- Reading off generator values is natural in the target monoid: post-composing with a
homomorphism {lean}`ψ : M →* N` commutes with {name}`freeCommMonoidCharEquiv`. -/
theorem freeCommMonoidCharEquiv_comp {N : Type*} [CommMonoid N] (ψ : M →* N)
    (χ : Multiplicative (σ →₀ ℕ) →* M) (i : σ) :
    freeCommMonoidCharEquiv (ψ.comp χ) i = ψ (freeCommMonoidCharEquiv χ i) :=
  (rfl)

end TauCeti
