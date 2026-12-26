/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Coalgebra.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations of convolution products

Let $`C` be a coalgebra over $`R` and $`A` a commutative $`R`-algebra. Linear maps $`C \to A` form a
ring under convolution, $`(f \star g)(c) = \sum f(c_1) \cdot g(c_2)`. A derivation $`D` of the
coefficient algebra $`A` acts on them by postcomposition, and it differentiates convolution products
by the Leibniz rule. This is the rule used to differentiate points of an affine group scheme, which
are convolution-invertible algebra maps out of its coordinate Hopf algebra.

Dually, the derivative $`D \circ g` of an algebra map $`g` into $`A` is a derivation at $`g`:
composed with multiplication it is $`g \boxtimes (D \circ g) + (D \circ g) \boxtimes g`, in the
exterior convolution product {name}`WithConv.mulTensor`. This is the Leibniz counterpart of
{name}`AlgHom.toConv_toLinearMap_comp_mul'`.

## Main results

* {forward}`Derivation.toConv_comp_convMul`: the Leibniz rule for convolution products.
* {forward}`Derivation.toConv_comp_toLinearMap_comp_mul'`: the derivative of an algebra map is a
  derivation at that map.
-/

public section

open WithConv

namespace Derivation

variable {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [CommSemiring A] [Algebra R A]

/-- *The Leibniz rule for convolution*: a derivation {lean}`D` of the coefficient algebra
differentiates a convolution product factor by factor,
$`D \circ (f \star g) = (D \circ f) \star g + f \star (D \circ g)`. -/
theorem toConv_comp_convMul (D : Derivation R A A) (f g : WithConv (C →ₗ[R] A)) :
    toConv ((D : A →ₗ[R] A) ∘ₗ (f * g).ofConv) =
      toConv ((D : A →ₗ[R] A) ∘ₗ f.ofConv) * g + f * toConv ((D : A →ₗ[R] A) ∘ₗ g.ofConv) := by
  refine ofConv_injective (LinearMap.ext fun c => ?_)
  simp [(Coalgebra.Repr.arbitrary R c).convMul_apply, Finset.sum_add_distrib, D.leibniz,
    mul_comm, add_comm]

/-- The derivative $`D \circ g` of an algebra map $`g : S \to A` is a derivation at {lean}`g`:
composed with the multiplication of {lean}`S` it is
$`g \boxtimes (D \circ g) + (D \circ g) \boxtimes g`. This is the Leibniz counterpart of
{name}`AlgHom.toConv_toLinearMap_comp_mul'`. -/
theorem toConv_comp_toLinearMap_comp_mul' {S : Type*} [Semiring S] [Algebra R S]
    (D : Derivation R A A) (g : S →ₐ[R] A) :
    toConv ((D : A →ₗ[R] A) ∘ₗ g.toLinearMap ∘ₗ LinearMap.mul' R S) =
      mulTensor (toConv g.toLinearMap) (toConv ((D : A →ₗ[R] A) ∘ₗ g.toLinearMap)) +
        mulTensor (toConv ((D : A →ₗ[R] A) ∘ₗ g.toLinearMap)) (toConv g.toLinearMap) := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [D.leibniz, mul_comm]

end Derivation
