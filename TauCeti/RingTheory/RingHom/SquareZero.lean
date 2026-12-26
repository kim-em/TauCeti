/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by kernel elements on square-zero surjections

For a surjective ring homomorphism $`\pi \colon B \to T` whose kernel has square zero
($`(\ker \pi)^2 = \bot`) and an element $`\mu \in \ker \pi`, multiplication by $`\mu` in $`B`
descends along $`\pi` to a well-defined additive homomorphism {forward}`RingHom.squareZeroMul` from
$`T` to $`B` sending $`\pi(x) \mapsto \mu \cdot x`.

## Main declarations

* {forward}`RingHom.squareZeroMul`: the additive map from $`T` to $`B` sending
  $`\pi(x) \mapsto \mu \cdot x`.
* {forward}`RingHom.squareZeroMul_apply`, {forward}`RingHom.map_squareZeroMul`,
  {forward}`RingHom.mul_squareZeroMul`: evaluation on $`\pi x`, kernel membership, and compatibility
  with multiplication in $`B`.
* {forward}`RingHom.squareZeroMul_eq_of_eq_mul`: if $`\mu_1 = c \cdot \mu_2` in $`B`, then
  {forward (full := RingHom.squareZeroMul)}`squareZeroMul` for $`\mu_1` at $`t` equals
  {forward (full := RingHom.squareZeroMul)}`squareZeroMul` for $`\mu_2` at $`\pi(c) \cdot t`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe][grhlean-647eeed], Apache 2.0, Copyright 2026
Anthropic, PBC), [src/Lib/PadicComparison/HodgeTate/GenericFibre.lean][GenericFibre]
(the source's multiplication map mulMu,
[New.Variety.thickeningOver.mulMu\_proj\_mul][GenericFibre-397],
[New.Variety.thickeningOver.exact\_mulMu\_proj][GenericFibre-444]) and commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1],
[src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean][GaloisWeight] (the source's twist lemma
for mulMu).

[GenericFibre]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/GenericFibre.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[grhlean-647eeed]: https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe
[GenericFibre-397]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/GenericFibre.lean#L397
[GenericFibre-444]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/GenericFibre.lean#L444
[GaloisWeight]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean
-/

public section

namespace RingHom

section SquareZeroMul

variable {B T : Type*} [CommRing B] [CommRing T]

section Mul

variable (π : B →+* T) (hπ : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥)
  (μ : B) (hμ : π μ = 0)

/-- For a surjective ring homomorphism {lean}`π : B →+* T` with $`(\ker \pi)^2 = \bot` and
{lean}`μ ∈ ker π`, the additive map {lean}`T →+ B` sending $`\pi(x) \mapsto \mu \cdot x`. -/
noncomputable def squareZeroMul : T →+ B :=
  π.toAddMonoidHom.liftOfSurjective hπ
    ⟨AddMonoidHom.mulLeft μ, fun x hx ↦ by
      rw [AddMonoidHom.mem_ker] at hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft]
      have h := Ideal.mul_mem_mul (RingHom.mem_ker.mpr hμ) ((RingHom.mem_ker (f := π)).mpr hx)
      rwa [← pow_two, hsq, Ideal.mem_bot] at h⟩

@[simp]
theorem squareZeroMul_apply (x : B) :
    π.squareZeroMul hπ hsq μ hμ (π x) = μ * x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- The image of {name}`squareZeroMul` lies in the kernel of {lean}`π`. -/
@[simp]
theorem map_squareZeroMul (t : T) :
    π (π.squareZeroMul hπ hsq μ hμ t) = 0 := by
  obtain ⟨x, rfl⟩ := hπ t
  rw [squareZeroMul_apply, map_mul, hμ, zero_mul]

/-- Multiplication in {lean}`B` acts on {name}`squareZeroMul` through {lean}`π`. -/
@[simp]
theorem mul_squareZeroMul (b : B) (t : T) :
    b * π.squareZeroMul hπ hsq μ hμ t = π.squareZeroMul hπ hsq μ hμ (π b * t) := by
  obtain ⟨y, rfl⟩ := hπ t
  rw [← map_mul, squareZeroMul_apply, squareZeroMul_apply, mul_left_comm]

end Mul

/-- If $`\mu_1 = c \cdot \mu_2` in {lean}`B`, then {name}`squareZeroMul` for {lean}`μ₁` at {lean}`t`
equals {name}`squareZeroMul` for {lean}`μ₂` at {lean}`π c * t`. -/
theorem squareZeroMul_eq_of_eq_mul (π : B →+* T) (hπ : Function.Surjective π)
    (hsq : RingHom.ker π ^ 2 = ⊥) {μ₁ μ₂ c : B} (hμ₁ : π μ₁ = 0) (hμ₂ : π μ₂ = 0)
    (h : μ₁ = c * μ₂) (t : T) :
    π.squareZeroMul hπ hsq μ₁ hμ₁ t = π.squareZeroMul hπ hsq μ₂ hμ₂ (π c * t) := by
  obtain ⟨y, rfl⟩ := hπ t
  rw [← mul_squareZeroMul, squareZeroMul_apply, squareZeroMul_apply, h, mul_assoc]

end SquareZeroMul

end RingHom
