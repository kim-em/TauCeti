/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import scripts.DocRoles

set_option doc.verso true

/-!
# Differencing the phase of a hermitian form

Let $`\psi`, an {name}`AddChar` from $`A` to {name}`Circle`, be a character of a commutative star
ring with $`\psi(z + \operatorname{star}(z)) = 1`, let $`J` be a hermitian matrix with hermitian
form $`Q(x) = x^* J x`, and let {forward_lean}`τ + star τ = 1` and {forward_lean}`star b = -b`. Then
the phase $`x \mapsto \psi(\tau b (Q(x) - \alpha))` has a quadratic-plus-linear difference: its
quotient between $`x + d` and $`x` is the constant $`\psi(\tau b Q(d))` times the linear character
$`x \mapsto \psi(b (d^* J) \cdot x)`. Writing $`u = d^* J x`, hermitian symmetry makes the two cross
terms of $`\tau b (Q(x + d) - Q(x))` equal to $`\tau b u` and $`\tau(b, \operatorname{star}(u))`;
after removing the linear part $`b u`, they combine into a trace $`z + \operatorname{star}(z)` with
$`z = \tau(b, \operatorname{star}(u))`, which $`\psi` kills.

This is the phase identity behind Weyl differencing of quadratic Gauss integrals of hermitian
forms.

## Main results

* {forward}`AddChar.conj_mul_quadratic_add`: the difference of the hermitian phase at $`x + d` and
  at $`x`.

## References

This is a step of the Weyl differencing bound for class Gauss sums, whose plan follows
the source's bound on the squared norm of class Gauss sums in
[grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean][ClassGaussSums] of
[grh-lean](https://github.com/lsernau/grh-lean), commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic
PBC).

[ClassGaussSums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix
open scoped ComplexConjugate

namespace AddChar

variable {A ι : Type*} [CommRing A] [StarRing A] [Fintype ι]
  (ψ : AddChar A Circle) (τ : A) (J : Matrix ι ι A) (α b : A)

/-- *Weyl differencing for a hermitian phase.* Let {lean}`ψ` be trivial on every
$`z + \operatorname{star}(z)`, let {lean}`τ + star τ = 1`, let {lean}`J` be hermitian and {lean}`b`
skew. Then the quotient $`\psi(\tau b (Q(x + d) - \alpha)) / \psi(\tau b (Q(x) - \alpha))`, with
$`Q(x) = x^* J x`, is $`\psi(\tau b Q(d))` times the linear character
$`x \mapsto \psi(b (d^* J) \cdot x)`. -/
theorem conj_mul_quadratic_add (hψ : ∀ z, ψ (z + star z) = 1) (hτ : τ + star τ = 1)
    (hb : star b = -b) (hJ : J.IsHermitian) (x d : ι → A) :
    conj (ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ) *
        ψ (τ * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α)) =
      ψ (τ * b * (star d ⬝ᵥ J *ᵥ d)) * ψ ((b • (star d ᵥ* J)) ⬝ᵥ x) := by
  have hp : star x ⬝ᵥ J *ᵥ d = star (star d ⬝ᵥ J *ᵥ x) :=
    (hJ.star_dotProduct_mulVec_comm d x).symm
  have hexp : star (x + d) ⬝ᵥ J *ᵥ (x + d) = star x ⬝ᵥ J *ᵥ x +
      star (star d ⬝ᵥ J *ᵥ x) + star d ⬝ᵥ J *ᵥ x + star d ⬝ᵥ J *ᵥ d := by
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, hp]
    ring
  have hlin : (b • (star d ᵥ* J)) ⬝ᵥ x = b * (star d ⬝ᵥ J *ᵥ x) := by
    rw [smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]
  -- the phase difference is the constant and linear terms plus a trace, which `ψ` kills
  have harg : -(τ * b * (star x ⬝ᵥ J *ᵥ x - α)) +
      τ * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α) =
      (τ * b * (star d ⬝ᵥ J *ᵥ d) + (b • (star d ᵥ* J)) ⬝ᵥ x) +
        (τ * b * star (star d ⬝ᵥ J *ᵥ x) + star (τ * b * star (star d ⬝ᵥ J *ᵥ x))) := by
    simp only [hexp, hlin, star_mul', star_star, hb]
    linear_combination (b * (star d ⬝ᵥ J *ᵥ x)) * hτ
  calc conj (ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ) *
        ψ (τ * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α))
      = ψ (-(τ * b * (star x ⬝ᵥ J *ᵥ x - α)) +
          τ * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α)) := by
        rw [map_add_eq_mul, map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
    _ = ψ ((τ * b * (star d ⬝ᵥ J *ᵥ d) + (b • (star d ᵥ* J)) ⬝ᵥ x) +
          (τ * b * star (star d ⬝ᵥ J *ᵥ x) + star (τ * b * star (star d ⬝ᵥ J *ᵥ x)))) := by
        rw [harg]
    _ = _ := by
        rw [map_add_eq_mul, hψ, mul_one]
        simp [map_add_eq_mul]

end AddChar
