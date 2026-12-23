/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.CStarAlgebra.State.Spectrum
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Separation of points by states

Using spectral and norm attainment from {module}`TauCeti.Analysis.CStarAlgebra.State.Spectrum`,
states of a possibly nonunital C⋆-algebra $`A` separate points without assuming
{forward_lean}`[Nontrivial A]`:

* {forward}`TauCeti.eq_zero_of_forall_mem_stateSpace_apply_eq_zero`,
  {forward}`TauCeti.eq_zero_of_forall_mem_stateSpace_apply_star_mul_self_eq_zero`,
  {forward}`TauCeti.forall_mem_stateSpace_apply_eq_zero_iff`,
  {forward}`TauCeti.eq_of_forall_mem_stateSpace_apply_eq`, and
  {forward}`TauCeti.forall_mem_stateSpace_apply_eq_iff`: states separate all elements of $`A`.

## References

* J. Peterson, _Notes on von Neumann algebras_ (2013), Proposition 4.1.5, p. 56.
* G. J. Murphy, _C⋆-Algebras and Operator Theory_, Academic Press, 1990, Theorem 3.3.6.
-/

public section

open WeakDual
open scoped CStarAlgebra ComplexOrder

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- *State separation of zero.* If $`\varphi a = 0` for every state $`\varphi` of {lean}`A`, then
$`a = 0`. -/
theorem eq_zero_of_forall_mem_stateSpace_apply_eq_zero {a : A}
    (h : ∀ φ ∈ stateSpace A, φ a = 0) : a = 0 := by
  have hsa (x : selfAdjoint A) (hx : ∀ φ : stateSpace A, φ.val x = 0) : (x : A) = 0 := by
    have : IsStarNormal (x : A) := x.property.isStarNormal
    exact norm_eq_zero.1 <| by
      simp [norm_eq_iSup_norm_apply_stateSpace_of_isStarNormal (x : A), hx, Real.iSup_const_zero]
  have hre : (realPart a : A) = 0 := hsa (realPart a) fun φ => by
    simpa [h φ.val φ.property] using map_realPart (StateSpace.toPositiveLinearMap φ) a
  have him : (imaginaryPart a : A) = 0 := hsa (imaginaryPart a) fun φ => by
    simpa [h φ.val φ.property] using map_imaginaryPart (StateSpace.toPositiveLinearMap φ) a
  rw [← realPart_add_I_smul_imaginaryPart a]
  simp [hre, him]

/-- If $`\varphi(\operatorname{star}(a) \cdot a) = 0` for every state $`\varphi` of {lean}`A`, then
$`a = 0`. -/
theorem eq_zero_of_forall_mem_stateSpace_apply_star_mul_self_eq_zero {a : A}
    (h : ∀ φ ∈ stateSpace A, φ (star a * a) = 0) : a = 0 :=
  star_mul_self_eq_zero.1 (eq_zero_of_forall_mem_stateSpace_apply_eq_zero h)

/-- An element {lean}`a` of a C⋆-algebra is zero if and only if every state vanishes on {lean}`a`.
-/
@[simp]
theorem forall_mem_stateSpace_apply_eq_zero_iff {a : A} :
    (∀ φ ∈ stateSpace A, φ a = 0) ↔ a = 0 :=
  ⟨eq_zero_of_forall_mem_stateSpace_apply_eq_zero, by rintro rfl φ _; simp⟩

/-- *States separate points.* Two elements of a C⋆-algebra are equal if every state takes the
same value on them. -/
theorem eq_of_forall_mem_stateSpace_apply_eq {a b : A}
    (h : ∀ φ ∈ stateSpace A, φ a = φ b) : a = b :=
  sub_eq_zero.1 <| eq_zero_of_forall_mem_stateSpace_apply_eq_zero fun φ hφ => by
    rw [map_sub, h φ hφ, sub_self]

/-- Two elements of a C⋆-algebra are equal if and only if every state takes the same value on
them. -/
@[simp]
theorem forall_mem_stateSpace_apply_eq_iff {a b : A} :
    (∀ φ ∈ stateSpace A, φ a = φ b) ↔ a = b :=
  ⟨eq_of_forall_mem_stateSpace_apply_eq, fun h _ _ => h ▸ rfl⟩

end TauCeti
