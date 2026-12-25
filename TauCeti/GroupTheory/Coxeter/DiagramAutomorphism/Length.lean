/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.GroupTheory.Coxeter.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagram automorphisms preserve lengths and standard parabolic subgroups

Let $`cs : \operatorname{CoxeterSystem}(M, W)` be a Coxeter system and $`e` a diagram automorphism
of $`M`, a permutation of the index type with $`M(e(i), e(i')) = M(i, i')`. The automorphism
{name}`CoxeterSystem.diagramAut` of $`W` it induces permutes the simple reflections, so it preserves
everything defined from them: the length function, the descents (transported along $`e`), the
standard parabolic subgroups (the one of $`J` is carried onto the one of $`e '' J`) and the minimal
representatives of their cosets.

These are the facts needed to study the elements of $`W` fixed by the automorphism, as in the
construction of the twisted groups of Lie type, where $`e` is a symmetry of a Dynkin diagram.

## Main results

* {forward}`CoxeterSystem.length_diagramAut`: the automorphism preserves lengths.
* {forward}`CoxeterSystem.isRightDescent_diagramAut_iff`,
  {forward}`CoxeterSystem.isLeftDescent_diagramAut_iff`: $`e(i)` is a descent of the image of $`w`
  exactly when $`i` is a descent of $`w`.
* {forward}`CoxeterSystem.map_parabolic_diagramAut`: the image of the standard parabolic subgroup of
  $`J` is the standard parabolic subgroup of $`e '' J`.
* {forward}`CoxeterSystem.isMinimalCosetRep_diagramAut_iff`,
  {forward}`CoxeterSystem.minimalCosetRep_diagramAut`: the automorphism carries the minimal coset
  representatives for $`J` to those for $`e '' J`.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (e : B ≃ B) (he : ∀ i i', M (e i) (e i') = M i i') {J : Set B} {w : W} {i : B}

local prefix:100 "ℓ " => cs.length

/-- *The automorphism induced by a diagram automorphism preserves lengths.* -/
@[simp]
theorem length_diagramAut (w : W) : ℓ (cs.diagramAut e he w) = ℓ w := by
  rw [diagramAut_apply, length_parabolicHom]

/-- The index {lean}`e i` is a right descent of the image of {lean}`w` under the automorphism
induced by a diagram automorphism {lean}`e` exactly when {lean}`i` is a right descent of {lean}`w`.
-/
@[simp]
theorem isRightDescent_diagramAut_iff :
    cs.IsRightDescent (cs.diagramAut e he w) (e i) ↔ cs.IsRightDescent w i := by
  rw [IsRightDescent, IsRightDescent, ← cs.diagramAut_simple e he, ← map_mul, length_diagramAut,
    length_diagramAut]

/-- The index {lean}`e i` is a left descent of the image of {lean}`w` under the automorphism induced
by a diagram automorphism {lean}`e` exactly when {lean}`i` is a left descent of {lean}`w`. -/
@[simp]
theorem isLeftDescent_diagramAut_iff :
    cs.IsLeftDescent (cs.diagramAut e he w) (e i) ↔ cs.IsLeftDescent w i := by
  rw [IsLeftDescent, IsLeftDescent, ← cs.diagramAut_simple e he, ← map_mul, length_diagramAut,
    length_diagramAut]

/-- *The automorphism induced by a diagram automorphism {lean}`e` carries the standard parabolic
subgroup of {lean}`J` onto the standard parabolic subgroup of $`e '' J`.* -/
theorem map_parabolic_diagramAut (J : Set B) :
    (cs.parabolic J).map (cs.diagramAut e he : W →* W) = cs.parabolic (e '' J) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (cs.parabolic_le_iff.mpr fun i hi ↦ ?_))
    (cs.parabolic_le_iff.mpr ?_)
  · rw [Subgroup.mem_comap, MonoidHom.coe_ofClass, diagramAut_simple]
    exact cs.simple_mem_parabolic (Set.mem_image_of_mem e hi)
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨cs.simple i, cs.simple_mem_parabolic hi, cs.diagramAut_simple e he i⟩

/-- The image of {lean}`w` under the automorphism induced by a diagram automorphism {lean}`e` lies
in the standard parabolic subgroup of $`e '' J` exactly when {lean}`w` lies in that of {lean}`J`. -/
@[simp]
theorem diagramAut_mem_parabolic_image_iff :
    cs.diagramAut e he w ∈ cs.parabolic (e '' J) ↔ w ∈ cs.parabolic J := by
  rw [← cs.map_parabolic_diagramAut e he]
  exact Subgroup.mem_map_iff_mem (cs.diagramAut e he).injective

/-- The image of {lean}`w` under the automorphism induced by a diagram automorphism {lean}`e` is a
minimal coset representative for $`e '' J` exactly when {lean}`w` is one for {lean}`J`. -/
theorem isMinimalCosetRep_diagramAut_iff :
    cs.IsMinimalCosetRep (e '' J) (cs.diagramAut e he w) ↔ cs.IsMinimalCosetRep J w := by
  simp only [isMinimalCosetRep_iff, Set.forall_mem_image, isRightDescent_diagramAut_iff]

/-- The automorphism induced by a diagram automorphism {lean}`e` carries the minimal representative
of the coset $`w W_J` to the minimal representative of the coset of the image of {lean}`w` modulo
the standard parabolic subgroup of $`e '' J`. -/
theorem minimalCosetRep_diagramAut (J : Set B) (w : W) :
    cs.minimalCosetRep (e '' J) (cs.diagramAut e he w) =
      cs.diagramAut e he (cs.minimalCosetRep J w) := by
  refine (cs.eq_minimalCosetRep_iff.mpr ⟨?_, ?_⟩).symm
  · exact (cs.isMinimalCosetRep_diagramAut_iff e he).mpr (cs.isMinimalCosetRep_minimalCosetRep J w)
  · rw [← map_inv, ← map_mul, diagramAut_mem_parabolic_image_iff]
    exact cs.inv_mul_minimalCosetRep_mem J w

end CoxeterSystem
