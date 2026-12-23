/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite families in Hilbert C⋆-modules

For a family $`E(i)` of Hilbert C⋆-modules over $`A`, a finite set $`s` of indices and two families
of vectors $`x(i), y(i) : E(i)`, the finite sums of inner products satisfy the Cauchy–Schwarz
inequality
$`\left\| \sum_{i \in s} \langle x(i), y(i) \rangle_A \right\| \le \sqrt{\left\| \sum_{i \in s} \langle x(i), x(i) \rangle_A \right\|} \cdot \sqrt{\left\| \sum_{i \in s} \langle y(i), y(i) \rangle_A \right\|}`
and the triangle inequality
$`\sqrt{\left\| \sum_{i \in s} \langle x(i) + y(i), x(i) + y(i) \rangle_A \right\|} \le \sqrt{\left\| \sum_{i \in s} \langle x(i), x(i) \rangle_A \right\|} + \sqrt{\left\| \sum_{i \in s} \langle y(i), y(i) \rangle_A \right\|}`.
These are the Cauchy–Schwarz and triangle inequalities of Mathlib's finite orthogonal sum
$`\mathrm{C}^\star_{\mathrm{mod}}\left(A, \prod_{i : s} E(i)\right)`, read off for families indexed
by an arbitrary type and restricted to a finite set. They are the estimates behind infinite
orthogonal sums of Hilbert C⋆-modules, whose elements are controlled through their finite partial
sums.

## Main declarations

* {forward}`CStarModule.norm_sum_inner_le`: the Cauchy–Schwarz inequality for finite families.
* {forward}`CStarModule.sqrt_norm_sum_inner_add_self_le`: the triangle inequality for finite
  families.
* {forward}`CStarModule.hasSum_inner_single`: a family supported at one index pairs with any family
  to the inner product of the two values there.

## References

* E. Christopher Lance, _Hilbert C⋆-Modules: A Toolkit for Operator Algebraists_, Chapter 1.
-/

public section

open scoped InnerProductSpace WithCStarModule

namespace CStarModule

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, Norm (E i)] [∀ i, CStarModule A (E i)]

/-- The Cauchy–Schwarz inequality for finite families in Hilbert C⋆-modules:
{lean}`‖∑ i ∈ s, ⟪x i, y i⟫_A‖ ≤ √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ * √‖∑ i ∈ s, ⟪y i, y i⟫_A‖`. -/
theorem norm_sum_inner_le (s : Finset ι) (x y : ∀ i, E i) :
    ‖∑ i ∈ s, ⟪x i, y i⟫_A‖ ≤
      √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ * √‖∑ i ∈ s, ⟪y i, y i⟫_A‖ := by
  let _ (i : ι) : NormedAddCommGroup (E i) := normedAddCommGroup A
  have h := norm_inner_le (A := A) C⋆ᵐᵒᵈ(A, Π i : s, E i)
    (x := (WithCStarModule.equiv A _).symm fun i ↦ x i)
    (y := (WithCStarModule.equiv A _).symm fun i ↦ y i)
  simpa only [WithCStarModule.pi_inner, WithCStarModule.pi_norm,
    WithCStarModule.equiv_symm_pi_apply, Finset.sum_coe_sort s fun i ↦ ⟪x i, y i⟫_A,
    Finset.sum_coe_sort s fun i ↦ ⟪x i, x i⟫_A, Finset.sum_coe_sort s fun i ↦ ⟪y i, y i⟫_A]
    using h

/-- The triangle inequality for finite families in Hilbert C⋆-modules:
{lean}`√‖∑ i ∈ s, ⟪x i + y i, x i + y i⟫_A‖ ≤ √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ + √‖∑ i ∈ s, ⟪y i, y i⟫_A‖`.
-/
theorem sqrt_norm_sum_inner_add_self_le (s : Finset ι) (x y : ∀ i, E i) :
    √‖∑ i ∈ s, ⟪x i + y i, x i + y i⟫_A‖ ≤
      √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ + √‖∑ i ∈ s, ⟪y i, y i⟫_A‖ := by
  let _ (i : ι) : NormedAddCommGroup (E i) := normedAddCommGroup A
  have h := norm_add_le ((WithCStarModule.equiv A (Π i : s, E i)).symm fun i ↦ x i)
    ((WithCStarModule.equiv A (Π i : s, E i)).symm fun i ↦ y i)
  simpa only [WithCStarModule.pi_norm, WithCStarModule.add_apply,
    WithCStarModule.equiv_symm_pi_apply, Finset.sum_coe_sort s fun i ↦ ⟪x i, x i⟫_A,
    Finset.sum_coe_sort s fun i ↦ ⟪y i, y i⟫_A,
    Finset.sum_coe_sort s fun i ↦ ⟪x i + y i, x i + y i⟫_A] using h

variable [DecidableEq ι] in
omit [StarOrderedRing A] in
/-- A family supported at the index {lean}`i`, with value {lean}`v` there, pairs with any family
{lean}`x` to {lean}`⟪v, x i⟫_A`. -/
theorem hasSum_inner_single (i : ι) (v : E i) (x : ∀ j, E j) :
    HasSum (fun j ↦ ⟪Pi.single i v j, x j⟫_A) ⟪v, x i⟫_A := by
  convert hasSum_single (f := fun j ↦ ⟪Pi.single i v j, x j⟫_A) i fun j hj ↦ ?_ using 1
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, CStarModule.inner_zero_left]

end CStarModule
