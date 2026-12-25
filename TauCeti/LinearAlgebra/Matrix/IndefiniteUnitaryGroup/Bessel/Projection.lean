/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import Mathlib.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection of the Bessel subgroup onto the unitary group of $`X_0`

Let $`G` be the unitary group of the split form of $`\operatorname{diag}(1_{\kappa}, -N)` over a
commutative ring $`R` with involution, with its Bessel subgroup $`S` = {name}`TauCeti.besselS`, its
unipotent Bessel group $`U` = {name}`TauCeti.besselU` and the embedding $`\iota` =
{name}`TauCeti.splitInclusion` applied to $`\varrho` and $`N` of $`U(\kappa)`. The block of an
element of $`S` on the $`x_i` is a unitary matrix, and taking this block is a homomorphism from $`S`
to $`U(\kappa)`, for every $`N`. It is a left inverse of $`\iota` and trivial on $`U`. If $`N` is
not a zero divisor, its kernel is $`U`.

This is the projection
{name (scope := "TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group")}`TauCeti.gradedBesselProj`
of the graded model of $`G`, in the split basis.

## Main definitions and results

* {forward}`TauCeti.besselSProj`: the homomorphism from $`S` to $`U(\kappa)`.
* {forward}`TauCeti.besselSProj_splitInclusion`, {forward}`TauCeti.besselSProj_comp_splitInclusion`,
  {forward}`TauCeti.besselSProj_surjective`: it is a left inverse of $`\iota`, hence surjective.
* {forward}`TauCeti.besselSProj_eq_one_of_mem_besselU`, {forward}`TauCeti.ker_besselSProj`: it is
  trivial on $`U`, and its kernel is $`U` when $`N` is not a zero divisor.
* {forward}`TauCeti.continuous_besselSProj`: it is continuous.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : R}

private theorem apply_x_inl_of_mem_besselS
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N)) (i : κ) (a : Fin ϱ) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
      (.inr (.inl (.inl i))) (.inl a) = 0 :=
  blockTriangular_of_mem_besselS hs (by simp)

variable (ϱ κ N) in
/-- The *projection of the Bessel subgroup onto $`U(\kappa)`*: the block on the $`x_i`. -/
def besselSProj : besselS ϱ (middleGram (κ := κ) N) →* unitaryGroup κ R where
  toFun s := ⟨_, submatrix_mem_unitaryGroup_of_mem_besselS s.property⟩
  map_one' := by ext; simp [Matrix.one_apply]
  map_mul' s t := by
    ext i j
    have hz := apply_inr_z_of_mem_besselS s.property
    simp only [BesselIndex.z] at hz
    simp [Matrix.mul_apply, Fintype.sum_sum_type, apply_x_inl_of_mem_besselS s.property,
      apply_eStar_middle_of_mem_besselS t.property, hz]

@[simp]
theorem coe_besselSProj (s : besselS ϱ (middleGram (κ := κ) N)) :
    (besselSProj ϱ κ N s : Matrix κ κ R) =
      ((s.val : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
        (fun i ↦ .inr (.inl (.inl i))) (fun i ↦ .inr (.inl (.inl i))) :=
  (rfl)

/-- The projection of the Bessel subgroup onto $`U(\kappa)` is a left inverse of $`\iota`. -/
@[simp]
theorem besselSProj_splitInclusion (h : unitaryGroup κ R) :
    besselSProj ϱ κ N ⟨splitInclusion ϱ N h, splitInclusion_mem_besselS N h⟩ = h := by
  ext
  simp

/-- The projection of the Bessel subgroup onto $`U(\kappa)` retracts $`\iota`. -/
@[simp]
theorem besselSProj_comp_splitInclusion :
    (besselSProj ϱ κ N).comp ((splitInclusion ϱ N).codRestrict _ (splitInclusion_mem_besselS N)) =
      MonoidHom.id _ :=
  MonoidHom.ext besselSProj_splitInclusion

/-- The projection of the Bessel subgroup onto $`U(\kappa)` is surjective. -/
theorem besselSProj_surjective : Function.Surjective (besselSProj ϱ κ N) :=
  fun h ↦ ⟨_, besselSProj_splitInclusion h⟩

/-- The projection of the Bessel subgroup onto $`U(\kappa)` is trivial on the unipotent Bessel
group. -/
theorem besselSProj_eq_one_of_mem_besselU {s : besselS ϱ (middleGram (κ := κ) N)}
    (hs : s.val ∈ besselU ϱ (middleGram N)) : besselSProj ϱ κ N s = 1 := by
  ext i j
  simpa [Matrix.one_apply] using apply_middle_middle_of_mem_besselU hs (.inl i) (.inl j)

/-- The kernel of the projection of the Bessel subgroup onto $`U(\kappa)` is the unipotent Bessel
group, when {lean}`N` is not a zero divisor. -/
theorem ker_besselSProj (hN : IsLeftRegular N) :
    (besselSProj ϱ κ N).ker = (besselU ϱ (middleGram N)).subgroupOf (besselS ϱ (middleGram N)) := by
  ext s
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  refine ⟨fun h ↦ ?_, besselSProj_eq_one_of_mem_besselU⟩
  have hx (i j : κ) := congrFun₂ (congrArg Subtype.val h) i j
  have hz (j : κ) := hN ((mul_apply_z_x_of_mem_besselS s.property j).trans (mul_zero N).symm)
  simp only [BesselIndex.z] at hz
  rw [mem_besselU, blockUnitriangular_iff_forall_le]
  rintro i (b | (j | ⟨⟩) | b) hij
  · exact mem_partialUnitriangularSubgroup.1 s.property _ _ hij (.inl (by simp))
  · rcases i with a | (i | ⟨⟩) | a
    · simp at hij; omega
    · simpa [Matrix.one_apply] using hx i j
    · simpa [Matrix.one_apply] using hz j
    · simpa using apply_eStar_middle_of_mem_besselS s.property a (.inl j)
  · exact mem_partialUnitriangularSubgroup.1 s.property _ _ hij (.inl (by simp))
  · rcases i with a | (i | ⟨⟩) | a
    · simp at hij; omega
    · simp at hij; omega
    · simp at hij; omega
    · exact apply_eStar_eStar_of_mem_partialUnitriangularSubgroup s.property (by omega)
        (Fin.le_def.2 (by simp at hij; omega))

/-- The projection of the Bessel subgroup onto $`U(\kappa)` is continuous, for any topology on
{lean}`R`. -/
theorem continuous_besselSProj [TopologicalSpace R] : Continuous (besselSProj ϱ κ N) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun s : besselS ϱ (middleGram (κ := κ) N) ↦
      ((s.val : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :=
    Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  exact h.matrix_submatrix _ _

end TauCeti
