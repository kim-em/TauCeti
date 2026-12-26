/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Convolution
public import TauCeti.Topology.Algebra.InfiniteSum.ConvolutionRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The ring of two-sided restricted series $`A\langle X, X^{-1}\rangle`

{name}`TauCeti.Huber.twoSidedRestrictedSubmodule` applied to $`A` and $`A` is the $`A`-module of
coefficient families underlying Wedhorn's $`A\langle X, X^{-1}\rangle` (Example 6.39). Over a
complete nonarchimedean ring it satisfies {name}`TauCeti.IsConvolutionRing`, which equips it with
the convolution product $`(fg)_n = \sum_{i + j = n} a_i b_j`: when $`A` is moreover $`T_0` it is a
ring ({name}`TauCeti.IsConvolutionRing.instRing`), and a commutative $`A`-algebra when $`A` is
commutative ({name}`TauCeti.IsConvolutionRing.instCommRing`,
{name}`TauCeti.IsConvolutionRing.instAlgebra`), in which the Laurent variable $`X`, given by
{name}`TauCeti.IsConvolutionRing.monomial` applied to $`1` and $`1`, is a unit
({name}`TauCeti.IsConvolutionRing.isUnit_monomial`).

## Main definitions

* {forward}`TauCeti.Huber.twoSidedRestrictedSubmodule.instIsConvolutionRing`:
  $`A\langle X, X^{-1}\rangle` is a convolution ring.

## Main results

* {forward}`TauCeti.Huber.twoSidedRestrictedMul_apply`: the bilinear map
  {name}`TauCeti.Huber.twoSidedRestrictedMul` is the ring multiplication.

## Implementation notes

The product is not the pointwise product of $`\mathbb{Z} \to A`, so $`A\langle X, X^{-1}\rangle` is
not a subring of $`\mathbb{Z} \to A`; the multiplication is installed directly on the submodule's
coercion to a type. Each coefficient of a product is a {name}`tsum`, so the ring structure assumes
$`A` complete, and $`T_0` for the ring axioms, so that these sums converge to unique limits; this is
Wedhorn's convention, his "complete" including Hausdorff (Definition 5.31).

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Example 6.39.
-/

public section

open scoped DiscreteConvolution

namespace TauCeti.Huber

section IsConvolutionRing

variable {A : Type*} [Ring A] [UniformSpace A] [IsUniformAddGroup A] [NonarchimedeanRing A]
  [CompleteSpace A]

/-- *$`A\langle X, X^{-1}\rangle` is a convolution ring* (Wedhorn, Example 6.39): over a complete
nonarchimedean ring the two-sided restricted families contain the monomials, are closed under
convolution, and their convolution sums and triple products converge. -/
instance twoSidedRestrictedSubmodule.instIsConvolutionRing :
    IsConvolutionRing (twoSidedRestrictedSubmodule A A) where
  single_mem := single_mem_twoSidedRestrictedSubmodule
  addRingConvolution_mem := addRingConvolution_mem_twoSidedRestrictedSubmodule
  addConvolutionExists := addConvolutionExists_of_mem_twoSidedRestrictedSubmodule
  summable_sigma_addFiber_mul_mul hf hg hh :=
    (mem_twoSidedRestrictedSubmodule.mp hf).summable_sigma_addFiber_mul_mul
      (mem_twoSidedRestrictedSubmodule.mp hg) (mem_twoSidedRestrictedSubmodule.mp hh)

end IsConvolutionRing

section CommRing

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [NonarchimedeanRing A]
  [CompleteSpace A] [T0Space A]

/-- The bilinear convolution {name}`twoSidedRestrictedMul` is the multiplication of
$`A\langle X, X^{-1}\rangle`. -/
-- Not `@[simp]`: it would rewrite the left-hand side of `coe_twoSidedRestrictedMul`.
theorem twoSidedRestrictedMul_apply (f g : twoSidedRestrictedSubmodule A A) :
    twoSidedRestrictedMul f g = f * g := Subtype.ext <| coe_twoSidedRestrictedMul f g

end CommRing

end TauCeti.Huber
