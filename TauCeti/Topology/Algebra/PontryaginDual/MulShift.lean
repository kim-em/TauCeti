/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual.Pairing
import scripts.DocRoles

set_option doc.verso true

/-!
# Pontryagin self-duality of a topological ring through a character

Let $`A` be a commutative topological ring and $`\psi` a continuous additive character of $`A` with
values in the unit circle. Every $`y : A` gives the continuous character $`x \mapsto \psi(x y)` of
$`A`, and {forward}`AddChar.mulShiftDual` of $`\psi`, a monoid homomorphism from
{name}`Multiplicative` $`A` to {name}`PontryaginDual` of {name}`Multiplicative` $`A`, is the
resulting homomorphism: {name}`AddChar.addPairingDual` for the multiplication pairing
{name}`AddMonoidHom.mul`. This file shows that it is injective when $`\psi` is primitive
({forward}`AddChar.mulShiftDual_injective`) and surjective when every continuous character is
$`\psi (a \cdot)` for some $`a` ({forward}`AddChar.mulShiftDual_surjective`); for $`A` locally
compact and σ-compact it is then an isomorphism of topological groups
({forward}`AddChar.mulShiftContinuousMulEquiv`).

## Main definitions

* {forward}`AddChar.mulShiftDual`: $`y \mapsto (x \mapsto \psi(x y))`.
* {forward}`AddChar.mulShiftContinuousMulEquiv`: the topological isomorphism of $`A` onto its
  Pontryagin dual.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §§2.2, 4.1.
-/

public section

noncomputable section

open Function

namespace AddChar

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (ψ : AddChar A Circle)

/-- *The multiplication pairing into the Pontryagin dual*: $`y \mapsto (x \mapsto \psi(x y))`, as a
homomorphism from {lean}`A` to its Pontryagin dual. -/
abbrev mulShiftDual (hψ : Continuous ψ) : Multiplicative A →* PontryaginDual (Multiplicative A) :=
  addPairingDual ψ (AddMonoidHom.mul (R := A)) (hψ.comp continuous_mul)

/-- {name}`mulShiftDual` sends {lean}`y` to the character $`x \mapsto \psi(x y)`. -/
theorem mulShiftDual_apply_apply (hψ : Continuous ψ) (y x : A) :
    mulShiftDual ψ hψ (.ofAdd y) (.ofAdd x) = ψ (x * y) :=
  addPairingDual_apply_apply ..

variable {ψ}

/-- *Injectivity of the multiplication pairing* for a primitive character {lean}`ψ`. -/
theorem mulShiftDual_injective (hψ : Continuous ψ) (hprim : ψ.IsPrimitive) :
    Injective (mulShiftDual ψ hψ) := by
  intro y y' h
  refine Multiplicative.toAdd.injective
    (to_mulShift_inj_of_isPrimitive hprim (DFunLike.ext _ _ fun x ↦ ?_))
  have := DFunLike.congr_fun h (.ofAdd x)
  rw [← ofAdd_toAdd y, ← ofAdd_toAdd y', mulShiftDual_apply_apply, mulShiftDual_apply_apply]
    at this
  rw [mulShift_apply, mulShift_apply, mul_comm, this, mul_comm]

/-- *Surjectivity of the multiplication pairing* when every continuous character of {lean}`A` is
$`\psi (a \cdot)` for some $`a`. -/
theorem mulShiftDual_surjective (hψ : Continuous ψ)
    (hsurj : ∀ χ : AddChar A Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) :
    Surjective (mulShiftDual ψ hψ) := by
  intro χ
  obtain ⟨a, ha⟩ := hsurj χ.toAddChar χ.continuous_toAddChar
  refine ⟨.ofAdd a, PontryaginDual.ext fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [mulShiftDual_apply_apply, mul_comm, ← mulShift_apply, ← ha, PontryaginDual.toAddChar_apply]

section OpenMapping

variable [LocallyCompactSpace A] [SigmaCompactSpace A]

variable (ψ) in
/-- *Pontryagin self-duality of a ring through a character.* For a locally compact, σ-compact
commutative topological ring {lean}`A` and a continuous primitive character {lean}`ψ` of {lean}`A`
such that every continuous character is $`\psi (a \cdot)` for some $`a`,
$`y \mapsto (x \mapsto \psi(x y))` is an isomorphism of topological groups from {lean}`A` onto its
Pontryagin dual. -/
def mulShiftContinuousMulEquiv (hψ : Continuous ψ) (hprim : ψ.IsPrimitive)
    (hsurj : ∀ χ : AddChar A Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) :
    Multiplicative A ≃ₜ* PontryaginDual (Multiplicative A) :=
  addPairingContinuousMulEquiv ψ _ (hψ.comp continuous_mul)
    ⟨mulShiftDual_injective hψ hprim, mulShiftDual_surjective hψ hsurj⟩

/-- {name}`mulShiftContinuousMulEquiv` sends {lean}`y` to the character $`x \mapsto \psi(x y)`. -/
@[simp]
theorem mulShiftContinuousMulEquiv_apply_apply (hψ : Continuous ψ) (hprim : ψ.IsPrimitive)
    (hsurj : ∀ χ : AddChar A Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) (y x : A) :
    mulShiftContinuousMulEquiv ψ hψ hprim hsurj (.ofAdd y) (.ofAdd x) = ψ (x * y) :=
  addPairingContinuousMulEquiv_apply_apply ..

end OpenMapping

end AddChar
