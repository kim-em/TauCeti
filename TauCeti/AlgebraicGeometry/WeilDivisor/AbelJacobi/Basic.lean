/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The abstract Abel-Jacobi divisor class map

This file adds the point-level divisor-class shadow of the Abel-Jacobi map to the formal divisor
API. For a smooth projective geometrically connected curve $`X` over an algebraically closed field,
the Abel-Jacobi morphism to the Jacobian $`\operatorname{Pic}^0(X)` attached to a base point $`x_0`
sends a point $`x` to the degree-zero line bundle $`\mathcal{O}_X(x - x_0)`. For closed points over
a non-algebraically closed field, the weighted-degree-corrected divisor is $`x - w(x) x_0`, when
$`x_0` has residue degree $`1`.

Here the geometry is abstracted to an
{forward_lean (ns := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem)}`OrderSystem` and an
integer-valued weight $`w : X \to \mathbb{Z}`. We define the formal divisor $`[x] - w(x)[x_0]`,
prove it has weighted degree zero when $`w x_0 = 1`, and take its divisor class as an element of the
abstract $`\operatorname{Pic}^0` subgroup of
{module}`TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic`. The unweighted specialization
recovers $`x \mapsto [x] - [x_0]`.

This stays at the level of formal divisor classes, without line bundles, the Picard scheme or the
Jacobian variety. No external mathematics is vendored; this reuses Tau Ceti's
{forward_lean (ns := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem)}`WeilDivisor`,
{name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass)}`OrderSystem.divisorClass`,
and {name (full := TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.picZero)}`OrderSystem.picZero`
API.
-/

@[expose] public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X G : Type*} [AddCommGroup G]

/-! ## Abel-Jacobi classes in the abstract Picard group -/

namespace OrderSystem

variable (S : OrderSystem X G)

/-- The weighted abstract Abel-Jacobi class of a point.

For a geometric weight $`w x = [\kappa(x) : k]` and a rational base point {lean}`x₀`
({lean}`w x₀ = 1`), this is the class of $`[x] - w(x)[x_0]` in the abstract weighted-degree-zero
Picard group. -/
noncomputable def weightedAbelJacobiClass (w : X → ℤ) (hdeg : S.IsWeightedDegreeZero w)
    {x₀ : X} (hx₀ : w x₀ = 1) (x : X) : picZero w hdeg :=
  ⟨S.divisorClass (weightedPointBaseDifference w x₀ x), by
    rw [divisorClass_mem_picZero]
    exact weightedPointBaseDifference_mem_weightedDegreeZeroSubgroup hx₀ x⟩

/-- Coercing the weighted Abel-Jacobi class to the class group gives the divisor class of the
degree-corrected point divisor. This is the canonical simp form for the subtype coercion. -/
@[simp]
lemma coe_weightedAbelJacobiClass (w : X → ℤ) (hdeg : S.IsWeightedDegreeZero w)
    {x₀ : X} (hx₀ : w x₀ = 1) (x : X) : (S.weightedAbelJacobiClass w hdeg hx₀ x : S.ClassGroup) =
      S.divisorClass (weightedPointBaseDifference w x₀ x) :=
  rfl

/-- The weighted abstract Abel-Jacobi class of the base point is zero. -/
@[simp]
lemma weightedAbelJacobiClass_base (w : X → ℤ) (hdeg : S.IsWeightedDegreeZero w)
    {x₀ : X} (hx₀ : w x₀ = 1) :
    S.weightedAbelJacobiClass w hdeg hx₀ x₀ = 0 := by
  apply Subtype.ext
  simp [weightedAbelJacobiClass, hx₀]

/-- Equality of weighted Abel-Jacobi classes is equality of the corresponding divisor classes. -/
lemma weightedAbelJacobiClass_eq_iff_divisorClass (w : X → ℤ)
    (hdeg : S.IsWeightedDegreeZero w) {x₀ : X} (hx₀ : w x₀ = 1) {x y : X} :
    S.weightedAbelJacobiClass w hdeg hx₀ x = S.weightedAbelJacobiClass w hdeg hx₀ y ↔
      S.divisorClass (weightedPointBaseDifference w x₀ x) =
        S.divisorClass (weightedPointBaseDifference w x₀ y) := by
  constructor
  · intro h
    simpa using congr_arg Subtype.val h
  · intro h
    apply Subtype.ext
    simpa using h

/-- Equality of weighted Abel-Jacobi classes is linear equivalence of the corresponding
degree-corrected point divisors. -/
lemma weightedAbelJacobiClass_eq_iff_linearlyEquivalent (w : X → ℤ)
    (hdeg : S.IsWeightedDegreeZero w) {x₀ : X} (hx₀ : w x₀ = 1) {x y : X} :
    S.weightedAbelJacobiClass w hdeg hx₀ x = S.weightedAbelJacobiClass w hdeg hx₀ y ↔
      S.LinearlyEquivalent (weightedPointBaseDifference w x₀ x)
        (weightedPointBaseDifference w x₀ y) := by
  rw [S.weightedAbelJacobiClass_eq_iff_divisorClass w hdeg hx₀, S.divisorClass_eq_iff]

end OrderSystem

end WeilDivisor

end AlgebraicGeometry

end TauCeti
