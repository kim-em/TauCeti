/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel and range of a product of linear maps

Mathlib identifies the kernel of $`\operatorname{prod}(f, g) : M \to M_2 \times M_3` with
$`\ker f \sqcap \ker g` ({name}`LinearMap.ker_prod`). This file records the membership criterion
that this gives and the two inclusions of $`\ker(\operatorname{prod}(f, g))` into the kernels of the
components.

It also computes the range of $`\operatorname{prod}(P, d_1)` when $`d_1` is the second map of a
complex $`G --d_0-\to B --d_1-\to C` (so $`d_1 \circ d_0 = 0`) and $`P \circ d_0` is onto: then
$`\ker P \sqcup \ker d_1 = \top`, and Mathlib's {name}`LinearMap.range_prod_eq` gives the range
$`\top \times \operatorname{range} d_1`.

## Main results

* {forward}`LinearMap.mem_ker_prod`: $`x \in \ker(\operatorname{prod}(f, g))` exactly when
  $`f(x) = 0` and $`g(x) = 0`.
* {forward}`LinearMap.ker_prod_le_ker_left`, {forward}`LinearMap.ker_prod_le_ker_right`: the kernel
  of $`\operatorname{prod}(f, g)` lies in the kernels of $`f` and of $`g`.
* {forward}`LinearMap.ker_sup_ker_eq_top_of_surjective_comp`: if $`d_1 \circ d_0 = 0` and
  $`P \circ d_0` is onto, then $`\ker P \sqcup \ker d_1 = \top`.
* {forward}`LinearMap.range_prod_eq_prod_top_range`: under the same hypotheses, the range of
  $`\operatorname{prod}(P, d_1)` is $`\top \times \operatorname{range} d_1`.
-/

public section

namespace LinearMap

variable {R M M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂]
  [Module R M₂] [AddCommMonoid M₃] [Module R M₃]

/-- A vector lies in the kernel of {lean}`f.prod g` exactly when both {lean}`f` and {lean}`g` vanish
on it. -/
theorem mem_ker_prod {f : M →ₗ[R] M₂} {g : M →ₗ[R] M₃} {x : M} :
    x ∈ ker (f.prod g) ↔ f x = 0 ∧ g x = 0 := by
  rw [ker_prod, Submodule.mem_inf, mem_ker, mem_ker]

/-- The kernel of {lean}`f.prod g` lies in the kernel of {lean}`f`. -/
theorem ker_prod_le_ker_left (f : M →ₗ[R] M₂) (g : M →ₗ[R] M₃) : ker (f.prod g) ≤ ker f :=
  (ker_prod f g).trans_le inf_le_left

/-- The kernel of {lean}`f.prod g` lies in the kernel of {lean}`g`. -/
theorem ker_prod_le_ker_right (f : M →ₗ[R] M₂) (g : M →ₗ[R] M₃) : ker (f.prod g) ≤ ker g :=
  (ker_prod f g).trans_le inf_le_right

section Ring

variable {R : Type*} [Ring R] {G B A C : Type*} [AddCommGroup G] [Module R G] [AddCommGroup B]
  [Module R B] [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] {d₀ : G →ₗ[R] B}
  {d₁ : B →ₗ[R] C} {P : B →ₗ[R] A}

/-- If $`d_1 \circ d_0 = 0` and $`P \circ d_0` is onto, every vector is a sum of an element of
{lean}`ker P` and an element of {lean}`ker d₁`; indeed $`b = (b - d_0 g) + d_0 g` for any $`g` with
$`P(d_0(g)) = P(b)`. -/
theorem ker_sup_ker_eq_top_of_surjective_comp (h : d₁ ∘ₗ d₀ = 0)
    (hP : Function.Surjective (P ∘ₗ d₀)) : ker P ⊔ ker d₁ = ⊤ := by
  refine eq_top_iff.2 fun b _ ↦ ?_
  obtain ⟨g, hg⟩ := hP (P b)
  rw [← sub_add_cancel b (d₀ g)]
  refine Submodule.add_mem_sup (mem_ker.2 ?_) (mem_ker.2 (LinearMap.congr_fun h g))
  rw [map_sub, ← comp_apply, hg, sub_self]

/-- If $`d_1 \circ d_0 = 0` and $`P \circ d_0` is onto, the range of {lean}`P.prod d₁` is
$`\top \times \operatorname{range} d_1`. -/
theorem range_prod_eq_prod_top_range (h : d₁ ∘ₗ d₀ = 0) (hP : Function.Surjective (P ∘ₗ d₀)) :
    range (P.prod d₁) = (⊤ : Submodule R A).prod (range d₁) := by
  rw [range_prod_eq (ker_sup_ker_eq_top_of_surjective_comp h hP),
    range_eq_top.2 (Function.Surjective.of_comp (f := P) hP)]

end Ring

end LinearMap
