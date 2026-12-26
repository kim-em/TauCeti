/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints of the $`U_t` operators for an invariant sesquilinear form

Let $`\rho` be a smooth representation of a topological group $`G` (with separately continuous
multiplication) on a module $`V` over a commutative $`\star`-ring $`A`, let $`C` be a compact
subgroup of $`G` of invertible pro-order, and let $`B`, a map sending each element of $`V` to an
$`A`-linear map $`V \to A` and semilinear for $`\star`, be a $`\rho`-invariant sesquilinear form
($`B(\rho(g)(x), \rho(g)(y)) = B(x, y)`).

Since the averaging projector $`e_C` is self-adjoint for $`B`
({name}`Representation.isSelfAdjoint_smoothAverage`) and $`\rho t` has adjoint $`\rho t^{-1}`, the
operator $`U_t = e_C \circ \rho(t)` satisfies:

* {forward}`Representation.isAdjointPair_uOperator`: $`(\rho(t^{-1}) \circ e_C, U_t)` is a
  {name}`LinearMap.flip` of $`B`-adjoint pair, i.e. $`B(U_t(x), y) = B(x, \rho(t^{-1})(e_C(y)))` for
  all $`x, y \in V`.
* {forward}`Representation.apply_uOperator_apply_eq_apply_uOperator_inv_of_mem_invariants`:
  $`B(U_t(x), y) = B(x, U_{t^{-1}}(y))` for all $`x, y \in V^C`.
* {forward}`Representation.dualMap_invariantsUOperator_comp_sesquilinear`:
  $`(U_t)^*(B(w)|_{V^C}) = B(U_{t^{-1}}(w))|_{V^C}` for $`w \in V^C`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from
  [src/Lib/LocalGL/SphericalChainLemma.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/SphericalChainLemma.lean)
  and
  [src/Lib/Adelic/Hecke/ClassSums.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/Hecke/ClassSums.lean)
  in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace Representation

variable {A G V : Type*} [CommRing A] [StarRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V]
  (ρ : Representation A G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)

/-- For a {lean}`ρ`-invariant sesquilinear form {lean}`B : V →ₗ⋆[A] V →ₗ[A] A`,
$`\rho(t^{-1}) \circ e_C` and $`U_t` form an adjoint pair with respect to {lean}`B.flip`:
$`B(x, \rho(t^{-1})(e_C(y))) = B(U_t(x), y)` for all $`t \in G` and $`x, y \in V`. -/
theorem isAdjointPair_uOperator (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (t : G) :
    LinearMap.IsAdjointPair B.flip B.flip
      (ρ t⁻¹ ∘ₗ smoothAverage (ρ.comp C.subtype) hC) (ρ.uOperator C hC t) := by
  intro y x
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, uOperator_apply]
  have hsa := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB c.val) y (ρ t x)
  simp only [LinearMap.flip_apply] at hsa
  rw [← hsa, ← hB t⁻¹ (ρ t x), inv_self_apply]

/-- On {lean}`C`-invariants $`V^C`, the adjoint of $`U_t` with respect to a {lean}`ρ`-invariant
sesquilinear form {lean}`B` is $`U_{t^{-1}}`: $`B(U_t(x), y) = B(x, U_{t^{-1}}(y))`. -/
theorem apply_uOperator_apply_eq_apply_uOperator_inv_of_mem_invariants (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (t : G) {x y : V}
    (hx : x ∈ invariants (ρ.comp C.subtype)) (hy : y ∈ invariants (ρ.comp C.subtype)) :
    B (ρ.uOperator C hC t x) y = B x (ρ.uOperator C hC t⁻¹ y) := by
  have h1 := (isAdjointPair_uOperator ρ C hC B hB t y x).symm
  have hsa := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB c.val) (ρ t⁻¹ y) x
  simp only [LinearMap.flip_apply, LinearMap.comp_apply] at h1 hsa
  rw [h1, smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC hy, uOperator_apply,
    hsa, smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC hx]

/-- The dual of $`U_t` on $`V^C` sends the restricted form $`B w |_{V^C}` to
$`B (U_{t^{-1}} w) |_{V^C}` for any {lean}`ρ`-invariant sesquilinear form {lean}`B` and
$`w \in V^C`. -/
theorem dualMap_invariantsUOperator_comp_sesquilinear (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (t : G) (w : invariants (ρ.comp C.subtype)) :
    (ρ.invariantsUOperator C hC t).dualMap ((B w).comp (invariants (ρ.comp C.subtype)).subtype) =
      (B (ρ.invariantsUOperator C hC t⁻¹ w)).comp (invariants (ρ.comp C.subtype)).subtype := by
  ext z
  simpa [LinearMap.dualMap_apply, coe_invariantsUOperator_apply] using
    (apply_uOperator_apply_eq_apply_uOperator_inv_of_mem_invariants ρ C hC B hB t⁻¹
      w.property z.property).symm

end Representation
