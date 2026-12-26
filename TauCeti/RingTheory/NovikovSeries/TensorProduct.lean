/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Convolution
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy product of vector-valued Novikov series

Let $`H` be an additive monoid with a period homomorphism $`N \colon H \to \mathbb{R}`, and let
$`V` and $`W` be modules over a commutative semiring $`R`. Novikov series with coefficients in $`V`
and in $`W` multiply to a Novikov series with coefficients in $`V \otimes_{R} W`, by the Cauchy
product

$`(v \star w)_h = \sum_{u + u' = h} v_u \otimes w_{u'}`.

Each coefficient is a finite sum, because only finitely many pairs of support exponents add up to a
given exponent ({name}`TauCeti.NovikovSeries.finite_setOf_add_eq`). For $`V = H^*(X; \mathbb{Q})`
this is the product underlying the quantum product on the completed state module
$`V \mathbin{\hat{\otimes}} \Lambda_\omega` of Gromov–Witten theory. Like the product of scalar
Novikov series, it is a convolution: the bilinear convolution
{name}`TauCeti.NovikovSeries.convolutionₗ` along the tensor product map {name}`TensorProduct.mk`
applied to $`R`, $`V` and $`W` ({forward}`TauCeti.NovikovSeries.cauchyProduct_eq_convolutionₗ`).

## Main definitions

* {forward}`TauCeti.NovikovSeries.cauchyProduct`: the $`R`-bilinear Cauchy product taking Novikov
  series with coefficients in $`V` and in $`W` (over $`H`, with period $`N`) to a
  {name}`TauCeti.NovikovSeries` with coefficients in $`V \otimes_{R} W`.

## Main statements

* {forward}`TauCeti.NovikovSeries.coeff_cauchyProduct_eq_sum`: a coefficient of the Cauchy product
  at $`h` is a sum over any finite set of pairs adding up to $`h` that contains every such pair of
  support exponents; {forward}`TauCeti.NovikovSeries.coeff_cauchyProduct_eq_sum_of_injOn` reindexes
  such a sum along an injective map.
* {forward}`TauCeti.NovikovSeries.cauchyProduct_single_single`: the Cauchy product of two monomials.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 11.1 (the Novikov ring and quantum cohomology
  with Novikov coefficients).
-/

public section

noncomputable section

open Function Set

open scoped TensorProduct

namespace TauCeti

namespace NovikovSeries

variable {R V W H : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] [AddZeroClass H] {N : H →+ ℝ}

variable (R) in
/-- *The Cauchy product* of Novikov series with coefficients in {lean}`V` and {lean}`W`: the series
with coefficients in $`V \otimes_{R} W` whose coefficient at $`h` is the finite sum
$`\sum_{u + u' = h} v_u \otimes w_{u'}`, the bilinear convolution
{name}`TauCeti.NovikovSeries.convolutionₗ` along $`\otimes`. -/
def cauchyProduct :
    NovikovSeries V H N →ₗ[R] NovikovSeries W H N →ₗ[R] NovikovSeries (V ⊗[R] W) H N :=
  convolutionₗ (TensorProduct.mk R V W)

/-- The Cauchy product is the bilinear convolution along the tensor product map. -/
theorem cauchyProduct_eq_convolutionₗ :
    cauchyProduct R = convolutionₗ (TensorProduct.mk R V W) (H := H) (N := N) :=
  (rfl)

/-- The coefficient of the Cauchy product at {lean}`h`, as a sum over the finite set of pairs of
support exponents adding up to {lean}`h`. -/
theorem coeff_cauchyProduct (v : NovikovSeries V H N) (w : NovikovSeries W H N) (h : H) :
    (cauchyProduct R v w).coeff h =
      ∑ p ∈ (finite_setOf_add_eq v w h).toFinset, v.coeff p.1 ⊗ₜ[R] w.coeff p.2 :=
  coeff_convolutionₗ _ v w h

/-- A coefficient of the Cauchy product is the sum of $`v_u \otimes w_{u'}` over any finite set of
pairs $`(u, u')` with $`u + u' = h` containing every such pair of support exponents. -/
theorem coeff_cauchyProduct_eq_sum {v : NovikovSeries V H N} {w : NovikovSeries W H N} {h : H}
    {s : Finset (H × H)} (hs : ∀ p ∈ s, p.1 + p.2 = h)
    (hvw : ∀ u u', u + u' = h → v.coeff u ≠ 0 → w.coeff u' ≠ 0 → (u, u') ∈ s) :
    (cauchyProduct R v w).coeff h = ∑ p ∈ s, v.coeff p.1 ⊗ₜ[R] w.coeff p.2 :=
  coeff_convolutionₗ_eq_sum _ hs hvw

/-- A coefficient of the Cauchy product as a sum over a finite set {lean}`F`, mapped injectively by
{lean}`f` to pairs adding up to {lean}`h`, whose image contains every such pair of support
exponents. -/
theorem coeff_cauchyProduct_eq_sum_of_injOn {ι : Type*} {v : NovikovSeries V H N}
    {w : NovikovSeries W H N} {h : H} {F : Finset ι} {f : ι → H × H}
    (hf : ∀ t ∈ F, (f t).1 + (f t).2 = h)
    (hvw : ∀ u u', u + u' = h → v.coeff u ≠ 0 → w.coeff u' ≠ 0 → ∃ t ∈ F, f t = (u, u'))
    (hinj : Set.InjOn f F) :
    (cauchyProduct R v w).coeff h = ∑ t ∈ F, v.coeff (f t).1 ⊗ₜ[R] w.coeff (f t).2 :=
  coeff_convolutionₗ_eq_sum_of_injOn _ hf hvw hinj

/-- The Cauchy product of two monomials is the monomial of the sum of their exponents. -/
@[simp]
theorem cauchyProduct_single_single (A A' : H) (x : V) (y : W) :
    cauchyProduct R (single (N := N) A x) (single A' y) =
      (single (A + A') (x ⊗ₜ[R] y) : NovikovSeries (V ⊗[R] W) H N) :=
  convolutionₗ_single_single _ A A' x y

end NovikovSeries

end TauCeti
