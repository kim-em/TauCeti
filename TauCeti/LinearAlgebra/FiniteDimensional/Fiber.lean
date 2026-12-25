/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.GroupTheory.Coset.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel and the fibres of a linear map between finite vector spaces

Let $`f : V \to U` be a linear map of finite-dimensional vector spaces over a division ring $`K`. By
rank-nullity its kernel has dimension
$`\operatorname{finrank}_K(V) - \operatorname{finrank}_K(\operatorname{range}(f))`, so it has
$`\#K^{\operatorname{finrank}_K(V) - \operatorname{finrank}_K(\operatorname{range}(f))}` elements
({forward}`LinearMap.natCard_ker`), and so does each of its translates $`v_0 + \ker f`
({forward}`LinearMap.ncard_vadd_ker`). When $`f` is surjective, every fibre of $`f` is such a
translate, so every fibre has $`\#K^{\operatorname{finrank}_K(V) - \operatorname{finrank}_K(U)}`
elements ({forward}`LinearMap.natCard_fiber_of_surjective`). No finiteness of $`K` is assumed: for
infinite $`K` both sides use the convention {forward_lean}`Nat.card K = 0`.

This is the counting step for solution sets of affine linear conditions over a finite field: $`d`
independent conditions on a vector of an $`n`-dimensional space over $`\mathbb{F}_q` have
$`q^{n - d}` common solutions, and a consistent system of conditions of rank $`r` has $`q^{n - r}`.
-/

public section

open Module
open scoped Pointwise

namespace LinearMap

variable {K V U : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup U]
  [Module K U] [Module.Finite K V]

/-- *The kernel of a linear map* $`f : V \to U` over a division ring {lean}`K` has
{lean}`Nat.card K ^ (finrank K V - finrank K (range f))` elements. -/
theorem natCard_ker (f : V →ₗ[K] U) :
    Nat.card (ker f) = Nat.card K ^ (finrank K V - finrank K (range f)) := by
  have hker := f.finrank_range_add_finrank_ker
  rw [Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  omega

/-- *A translate of the kernel* of a linear map $`f : V \to U` over a division ring {lean}`K` has
{lean}`Nat.card K ^ (finrank K V - finrank K (range f))` elements. -/
theorem ncard_vadd_ker (f : V →ₗ[K] U) (v₀ : V) :
    (v₀ +ᵥ (ker f : Set V)).ncard = Nat.card K ^ (finrank K V - finrank K (range f)) := by
  rw [Set.ncard_vadd_set, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, natCard_ker]

/-- *The fibres of a surjective linear map* $`f : V \to U` over a division ring {lean}`K` all have
{lean}`Nat.card K ^ (finrank K V - finrank K U)` elements: each is a translate of the kernel. -/
theorem natCard_fiber_of_surjective (f : V →ₗ[K] U) (hf : Function.Surjective f) (u : U) :
    Nat.card {x // f x = u} = Nat.card K ^ (finrank K V - finrank K U) := by
  obtain ⟨x₀, rfl⟩ := hf u
  rw [show Nat.card {x // f x = f x₀} = Nat.card (LinearMap.ker f) from
    f.toAddMonoidHom.card_fiber_eq_card_ker rfl, natCard_ker, LinearMap.range_eq_top.mpr hf,
    finrank_top]

end LinearMap
