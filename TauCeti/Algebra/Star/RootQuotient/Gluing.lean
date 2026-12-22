/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.RootQuotient
import TauCeti.Algebra.Polynomial.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing root quotients from local self-adjointness

Let $`A` be a star algebra over a commutative semiring $`R` and $`\gamma : A`. This file provides a
gluing principle for transferring {name}`Polynomial.IsRootQuotient` relations at $`\gamma` from a
family of local algebra homomorphisms $`\theta(i)`, an $`R`-algebra homomorphism from $`R[X]` to
$`B(i)`, into star $`R`-algebras, together with its specialization when the adjoint on polynomials
is represented via a polynomial inverse of $`\gamma`.

## Main results

* {forward}`TauCeti.isUnit_and_isRootQuotient_of_isSelfAdjoint`: if a family of $`R`-algebra
  homomorphisms $`\theta(i)`, an $`R`-algebra homomorphism from $`R[X]` to $`B(i)`, into star
  $`R`-algebras detects equality at $`\gamma`, $`\beta x` and $`\beta c` represent the adjoints of
  $`x` and $`c` both at $`\gamma` and under every $`\theta i`, $`x` has a right inverse $`x'` under
  every $`\theta i`, and $`\operatorname{star}(\theta(i, c)) \cdot \theta(i, x)` is self-adjoint for
  every $`i`, then $`\operatorname{aeval}(\gamma, x)` is a unit and every root quotient of $`x` at
  $`\gamma` is a root quotient of $`c` at $`\gamma`.
* {forward}`TauCeti.isUnit_and_isRootQuotient_of_isSelfAdjoint_comp`: specialization of the
  preceding theorem to the polynomial adjoint
  $`f \mapsto \operatorname{comp}(\operatorname{map}(\operatorname{starRingEnd}(R), f), v)`.

## Provenance

Adapted from the source's corresponding gluing theorem in
[src/Lib/GaloisRep/BaseChange/GlobalRoot.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/BaseChange/GlobalRoot.lean)
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
({url}`https://github.com/lsernau/grh-lean`, commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe),
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from unitary matrices over a commutative
star ring to arbitrary star algebras.
-/

public section

open Polynomial

namespace TauCeti

/-- Let $`\theta(i)`, an $`R`-algebra homomorphism from $`R[X]` to $`B(i)`, detect equality of
polynomial values at {lean}`γ`, and let {lean}`βx`, {lean}`βc` represent the adjoints of {lean}`x`,
{lean}`c` both at {lean}`γ` and under every $`\theta i`. If $`\theta(i, x) \cdot \theta(i, x') = 1`
and $`\operatorname{star}(\theta(i, c)) \cdot \theta(i, x)` is self-adjoint for every $`i`, then
{lean}`aeval γ x` is a unit and every root quotient of {lean}`x` at {lean}`γ` is a root quotient of
{lean}`c` at {lean}`γ`. -/
theorem isUnit_and_isRootQuotient_of_isSelfAdjoint {R A ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [StarRing A] {B : ι → Type*} [∀ i, Semiring (B i)] [∀ i, StarRing (B i)]
    [∀ i, Algebra R (B i)] {γ : A} (θ : ∀ i, R[X] →ₐ[R] B i)
    (h_glue : ∀ {f f' : R[X]}, (∀ i, θ i f = θ i f') → aeval γ f = aeval γ f')
    {x x' c βx βc : R[X]}
    (hβx_γ : star (aeval γ x) = aeval γ βx) (hβc_γ : star (aeval γ c) = aeval γ βc)
    (hβx : ∀ i, θ i βx = star (θ i x)) (hβc : ∀ i, θ i βc = star (θ i c))
    (h_inv : ∀ i, θ i x * θ i x' = 1) (h_adj : ∀ i, IsSelfAdjoint (star (θ i c) * θ i x)) :
    IsUnit (aeval γ x) ∧ ∀ a : A, IsRootQuotient x γ a → IsRootQuotient c γ a := by
  have h_inv_γ : aeval γ x * aeval γ x' = 1 := by
    simpa only [map_mul, map_one] using
      h_glue (f := x * x') (f' := 1) fun i ↦ by rw [map_mul, h_inv, map_one]
  have h_inv_γ' : aeval γ x' * aeval γ x = 1 := by
    rw [← map_mul, mul_comm, map_mul, h_inv_γ]
  refine ⟨⟨⟨aeval γ x, aeval γ x', h_inv_γ, h_inv_γ'⟩, rfl⟩, fun a ha ↦ ?_⟩
  have hβ_eq : aeval γ βc = aeval γ (βx * (c * x')) := by
    refine h_glue fun i ↦ ?_
    have h_swap : star (θ i x) * θ i c = star (θ i c) * θ i x := by
      rw [← (h_adj i).star_eq, star_mul, star_star]
    rw [map_mul, map_mul, hβx, hβc, ← mul_assoc, h_swap, mul_assoc, h_inv, mul_one]
  rw [isRootQuotient_iff] at ha ⊢
  calc a * star (aeval γ c) = a * star (aeval γ x) * aeval γ (c * x') := by
        rw [hβc_γ, hβx_γ, hβ_eq, map_mul, mul_assoc]
    _ = aeval γ (c * (x * x')) := by rw [ha, ← map_mul, mul_left_comm]
    _ = aeval γ c := by rw [map_mul, map_mul, h_inv_γ, mul_one]

/-- Specialization of {name}`TauCeti.isUnit_and_isRootQuotient_of_isSelfAdjoint` when the adjoint
on polynomials is given by coefficient conjugation composed with a polynomial inverse {lean}`v` of
{lean}`γ`. -/
theorem isUnit_and_isRootQuotient_of_isSelfAdjoint_comp {R A ι : Type*} [CommSemiring R]
    [StarRing R] [Semiring A] [Algebra R A] [StarRing A] [StarModule R A] {B : ι → Type*}
    [∀ i, Semiring (B i)] [∀ i, StarRing (B i)] [∀ i, Algebra R (B i)] {γ : A} {v : R[X]}
    (hγ : γ * star γ = 1) (hv : aeval γ v * γ = 1) (θ : ∀ i, R[X] →ₐ[R] B i)
    (h_glue : ∀ {f f' : R[X]}, (∀ i, θ i f = θ i f') → aeval γ f = aeval γ f')
    {x x' c : R[X]}
    (hβx : ∀ i, θ i ((x.map (starRingEnd R)).comp v) = star (θ i x))
    (hβc : ∀ i, θ i ((c.map (starRingEnd R)).comp v) = star (θ i c))
    (h_inv : ∀ i, θ i x * θ i x' = 1) (h_adj : ∀ i, IsSelfAdjoint (star (θ i c) * θ i x)) :
    IsUnit (aeval γ x) ∧ ∀ a : A, IsRootQuotient x γ a → IsRootQuotient c γ a :=
  isUnit_and_isRootQuotient_of_isSelfAdjoint θ h_glue (star_aeval_eq_aeval_comp hγ hv x)
    (star_aeval_eq_aeval_comp hγ hv c) hβx hβc h_inv h_adj

end TauCeti
