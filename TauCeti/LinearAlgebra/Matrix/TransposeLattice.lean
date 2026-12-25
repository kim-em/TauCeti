/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Group.Subgroup.Finsupp
import scripts.DocRoles

set_option doc.verso true

/-!
# The transpose lattice of a linear map

For a linear map $`L : \mathbb{R}^{\iota} \to \mathbb{R}^{\kappa}`, the *transpose lattice*
$`L^T \mathbb{Z}^{\kappa} \subseteq \mathbb{R}^{\iota}`
({forward}`ContinuousLinearMap.transposeLattice`) is the subgroup of vectors $`v` whose one-form
$`v \cdot (\,\cdot\,)` is an integral combination $`\sum_i n_i L_i` of the components of $`L`. When
$`L` is invertible, it is the lattice with basis the rows of the matrix of $`L`.

This file shows that the lattice determines $`L` up to a change of basis by
$`\operatorname{GL}(\iota, \mathbb{Z})`.

## Main results

* {forward}`Matrix.exists_generalLinearGroup_mulVec_eq_of_mulVec_eq`: if $`L' = M L` and $`L = N L'`
  for integer matrices $`M`, $`N` and $`L` is onto, then $`M` is an element of
  $`\operatorname{GL}(\kappa, \mathbb{Z})`.
* {forward}`ContinuousLinearMap.transposeLattice_le_iff`:
  $`L_1^T \mathbb{Z}^{\kappa}_1 \subseteq L_2^T \mathbb{Z}^{\kappa}_2` exactly when $`L_1 = N L_2`
  for an integer matrix $`N`.
* {forward}`ContinuousLinearMap.exists_generalLinearGroup_mulVec_eq_of_transposeLattice_eq`: two
  linear maps, the first injective, with the same transpose lattice differ by an element of
  $`\operatorname{GL}(\iota, \mathbb{Z})`.
* {forward}`ContinuousLinearMap.transposeLattice_toLin'_comp`: conversely, composing with an element
  of $`\operatorname{GL}(\kappa, \mathbb{Z})` does not change the transpose lattice.
* {forward}`ContinuousLinearMap.transposeLattice_comp_toLin'`: for mutually inverse matrices $`A`
  and $`B`, $`(L B)^T \mathbb{Z}^{\kappa}` is the preimage of $`L^T \mathbb{Z}^{\kappa}` under
  $`w \mapsto w A`.
* {forward}`ContinuousLinearMap.closure_range_proj_comp_le_iff`: for linear maps $`L_1`, $`L_2` to
  $`\mathbb{R}^{\kappa}` and $`\mathbb{R}^{\kappa'}` on any space, the components of $`L_1` lie in
  the subgroup spanned by those of $`L_2` exactly when $`L_1 = N L_2` for an integer matrix $`N`.
* {forward}`ContinuousLinearMap.exists_generalLinearGroup_mulVec_eq_of_closure_range_proj_comp_eq`:
  two linear maps to $`\mathbb{R}^{\kappa}`, the first onto, whose components span the same subgroup
  of covectors differ by an element of $`\operatorname{GL}(\kappa, \mathbb{Z})`.
-/

public section

open Function Matrix

namespace Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- *Mutually inverse integer changes of basis.* If $`L' = M L` and $`L = N L'` for integer matrices
{lean}`M`, {lean}`N` and the map {lean}`L` is onto, then $`N M = 1`, so {lean}`M` is an element of
$`\operatorname{GL}(\kappa, \mathbb{Z})`. -/
theorem exists_generalLinearGroup_mulVec_eq_of_mulVec_eq {F : Type*}
    {L L' : F → κ → ℝ} (hL : Surjective L) {M N : Matrix κ κ ℤ}
    (hM : ∀ w, L' w = M.map (↑) *ᵥ L w) (hN : ∀ w, L w = N.map (↑) *ᵥ L' w) :
    ∃ M' : GL κ ℤ, ∀ w, L' w = (M' : Matrix κ κ ℤ).map (↑) *ᵥ L w := by
  have hcast : (N * M).map ((↑) : ℤ → ℝ) = (1 : Matrix κ κ ℤ).map ((↑) : ℤ → ℝ) := by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one]
    refine Matrix.toLin'.injective (LinearMap.ext fun u ↦ ?_)
    obtain ⟨w, rfl⟩ := hL u
    have hmap : (N * M).map ((↑) : ℤ → ℝ) = N.map (↑) * M.map (↑) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, hmap, ← mulVec_mulVec, ← hM, ← hN,
      one_mulVec]
  have hNM : N * M = 1 := Matrix.map_injective Int.cast_injective hcast
  exact ⟨⟨M, N, mul_eq_one_comm.1 hNM, hNM⟩, hM⟩

end Matrix

namespace ContinuousLinearMap

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- The *transpose lattice* $`L^T \mathbb{Z}^{\kappa} \subseteq \mathbb{R}^{\iota}` of a linear map
$`L : \mathbb{R}^{\iota} \to \mathbb{R}^{\kappa}`: the vectors $`v` whose one-form
$`v \cdot (\,\cdot\,)` is an integral combination $`\sum_i n_i L_i` of the components of {lean}`L`.
-/
def transposeLattice (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) : AddSubgroup (ι → ℝ) where
  carrier := {v | ∃ n : κ → ℤ, ∀ w, v ⬝ᵥ w = ∑ i, n i * L w i}
  add_mem' := by
    rintro v v' ⟨n, hn⟩ ⟨n', hn'⟩
    exact ⟨n + n', fun w ↦ by simp [add_dotProduct, hn, hn', add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro v ⟨n, hn⟩
    exact ⟨-n, fun w ↦ by simp [hn]⟩

/-- A vector lies in $`L^T \mathbb{Z}^{\kappa}` exactly when its one-form is an integral combination
of the components of {lean}`L`. -/
@[simp]
theorem mem_transposeLattice {L : (ι → ℝ) →L[ℝ] (κ → ℝ)} {v : ι → ℝ} :
    v ∈ L.transposeLattice ↔ ∃ n : κ → ℤ, ∀ w, v ⬝ᵥ w = ∑ i, n i * L w i :=
  Iff.rfl

/-- $`\sum_i n_i (N x)_i = \sum_k (n N)_k x_k` for an integer matrix {lean}`N`. -/
private theorem sum_intCast_mul_map_intCast_mulVec (N : Matrix κ κ' ℤ) (n : κ → ℤ)
    (x : κ' → ℝ) :
    ∑ i, (n i : ℝ) * (N.map (↑) *ᵥ x) i = ∑ k, ((n ᵥ* N) k : ℝ) * x k := by
  simp only [mulVec, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, Int.cast_sum,
    Int.cast_mul, Matrix.map_apply, mul_assoc]
  exact Finset.sum_comm

/-- *Comparing transpose lattices.* The lattice $`L_1^T \mathbb{Z}^{\kappa}` lies in
$`L_2^T \mathbb{Z}^{\kappa'}` exactly when $`L_1 = N L_2` for an integer matrix $`N`. -/
theorem transposeLattice_le_iff {L₁ : (ι → ℝ) →L[ℝ] (κ → ℝ)} {L₂ : (ι → ℝ) →L[ℝ] (κ' → ℝ)} :
    L₁.transposeLattice ≤ L₂.transposeLattice ↔
      ∃ N : Matrix κ κ' ℤ, ∀ w, L₁ w = N.map (↑) *ᵥ L₂ w := by
  classical
  constructor
  · intro h
    -- The `i`-th row of the matrix of `L₁` is the lattice vector with `n = eᵢ`.
    have hrow (i : κ) (w : ι → ℝ) :
        LinearMap.toMatrix' (L₁ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) i ⬝ᵥ w = L₁ w i :=
      congrFun (LinearMap.toMatrix'_mulVec (L₁ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) w) i
    have hmem (i : κ) :
        LinearMap.toMatrix' (L₁ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) i ∈ L₂.transposeLattice :=
      h ⟨Pi.single i 1, fun w ↦ by simp [hrow, Pi.single_apply]⟩
    choose n hn using hmem
    refine ⟨Matrix.of n, fun w ↦ funext fun i ↦ ?_⟩
    rw [← hrow, hn]
    simp [mulVec, dotProduct]
  · -- `∑ᵢ nᵢ (L₁)ᵢ = ∑ₖ (n N)ₖ (L₂)ₖ`.
    rintro ⟨N, hN⟩ v ⟨n, hn⟩
    exact ⟨n ᵥ* N, fun w ↦ by rw [hn, hN, sum_intCast_mul_map_intCast_mulVec]⟩

/-- *Two bases of one lattice differ by an element of $`\operatorname{GL}(\iota, \mathbb{Z})`.* If
the injective linear map {lean}`L` and the linear map {lean}`L'` have the same transpose lattice
$`L^T \mathbb{Z}^{\iota} = L'^T \mathbb{Z}^{\iota}`, then $`L' = M L` for an invertible integer
matrix $`M`. -/
theorem exists_generalLinearGroup_mulVec_eq_of_transposeLattice_eq [DecidableEq ι]
    {L L' : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hL : Injective L)
    (h : L.transposeLattice = L'.transposeLattice) :
    ∃ M : GL ι ℤ, ∀ w, L' w = (M : Matrix ι ι ℤ).map (↑) *ᵥ L w := by
  obtain ⟨M, hM⟩ := transposeLattice_le_iff.1 h.ge
  obtain ⟨N, hN⟩ := transposeLattice_le_iff.1 h.le
  exact exists_generalLinearGroup_mulVec_eq_of_mulVec_eq
    (LinearMap.injective_iff_surjective (f := (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))).1 hL) hM hN

/-- *Changing the basis by $`\operatorname{GL}(\kappa, \mathbb{Z})` preserves the transpose
lattice.* For an invertible integer matrix {lean}`M`, the maps $`M L` and {lean}`L` have the same
transpose lattice. -/
theorem transposeLattice_toLin'_comp [DecidableEq κ] (M : GL κ ℤ) (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) :
    ((Matrix.toLin' ((M : Matrix κ κ ℤ).map (↑))).toContinuousLinearMap.comp L).transposeLattice =
      L.transposeLattice := by
  refine le_antisymm (transposeLattice_le_iff.2 ⟨M, fun w ↦ rfl⟩)
    (transposeLattice_le_iff.2 ⟨(M⁻¹ : GL κ ℤ), fun w ↦ ?_⟩)
  -- `L = M⁻¹ (M L)`.
  have hmap : ((M⁻¹ : GL κ ℤ) * M : Matrix κ κ ℤ).map ((↑) : ℤ → ℝ) =
      ((M⁻¹ : GL κ ℤ) : Matrix κ κ ℤ).map (↑) * (M : Matrix κ κ ℤ).map (↑) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply',
      Matrix.mulVecLin_apply, mulVec_mulVec,
    ← hmap, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ Int.cast_zero
    Int.cast_one, one_mulVec]

/-- *Changing the basis by $`\operatorname{GL}(\kappa, \mathbb{Z})` preserves the transpose
lattice*, stated with {name}`Matrix.mulVecLin`, the simp normal form of {name}`Matrix.toLin'`. -/
@[simp]
theorem transposeLattice_mulVecLin_comp [DecidableEq κ] (M : GL κ ℤ)
    (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) :
    (((M : Matrix κ κ ℤ).map (↑)).mulVecLin.toContinuousLinearMap.comp L).transposeLattice =
      L.transposeLattice :=
  transposeLattice_toLin'_comp M L

/-- *Transpose lattices under a linear change of coordinates.* For mutually inverse square matrices
{lean}`A` and {lean}`B`, the transpose lattice of $`L B` is the preimage of that of {lean}`L` under
$`w \mapsto w A`, that is $`(L B)^T \mathbb{Z}^{\kappa} = (A^T)^{-1} (L^T \mathbb{Z}^{\kappa})`. -/
theorem transposeLattice_comp_toLin' [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] (κ → ℝ))
    {A B : Matrix ι ι ℝ} (hAB : A * B = 1) :
    (L.comp (Matrix.toLin' B).toContinuousLinearMap).transposeLattice =
      L.transposeLattice.comap A.vecMulLinear.toAddMonoidHom := by
  ext w
  simp only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, Matrix.vecMulLinear_apply,
    mem_transposeLattice, comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  refine exists_congr fun n ↦ ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · -- `(w A) ⬝ᵥ c = w ⬝ᵥ A c` and `B A c = c`.
    rw [← dotProduct_mulVec, h, mulVec_mulVec, mul_eq_one_comm.1 hAB, one_mulVec]
  · -- `w ⬝ᵥ c = (w A) ⬝ᵥ B c` since `A B c = c`.
    rw [← h, ← dotProduct_mulVec, mulVec_mulVec, hAB, one_mulVec]

omit [Fintype κ] in
/-- *Comparing the subgroups spanned by the components.* For linear maps
$`L_1 : F \to \mathbb{R}^{\kappa}` and $`L_2 : F \to \mathbb{R}^{\kappa'}`, the components
$`(L_1)_i` lie in the subgroup of covectors spanned by the components $`(L_2)_k` exactly when
$`L_1 = N L_2` for an integer matrix $`N`. -/
theorem closure_range_proj_comp_le_iff {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {L₁ : F →L[ℝ] (κ → ℝ)} {L₂ : F →L[ℝ] (κ' → ℝ)} :
    AddSubgroup.closure (Set.range fun i ↦ (proj i : (κ → ℝ) →L[ℝ] ℝ).comp L₁) ≤
        AddSubgroup.closure (Set.range fun k ↦ (proj k : (κ' → ℝ) →L[ℝ] ℝ).comp L₂) ↔
      ∃ N : Matrix κ κ' ℤ, ∀ w, L₁ w = N.map (↑) *ᵥ L₂ w := by
  constructor
  · intro h
    choose n hn using fun i ↦ AddSubgroup.mem_closure_range_iff_of_fintype.1
      (h (AddSubgroup.subset_closure ⟨i, rfl⟩))
    refine ⟨Matrix.of n, fun w ↦ funext fun i ↦ ?_⟩
    simpa [mulVec, dotProduct] using congrArg (fun α : F →L[ℝ] ℝ ↦ α w) (hn i)
  · rintro ⟨N, hN⟩
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    refine AddSubgroup.mem_closure_range_iff_of_fintype.2 ⟨N i, ext fun w ↦ ?_⟩
    simp [hN, mulVec, dotProduct]

omit [Fintype ι] in
/-- *Two bases of one subgroup of covectors differ by an element of
$`\operatorname{GL}(\kappa, \mathbb{Z})`.* If the linear maps $`L, L' : F \to \mathbb{R}^{\kappa}`,
the first onto, have components spanning the same subgroup of covectors, then $`L' = M L` for an
invertible integer matrix $`M`. -/
theorem exists_generalLinearGroup_mulVec_eq_of_closure_range_proj_comp_eq [DecidableEq κ]
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] {L L' : F →L[ℝ] (κ → ℝ)}
    (hL : Surjective L)
    (h : AddSubgroup.closure (Set.range fun i ↦ (proj i : (κ → ℝ) →L[ℝ] ℝ).comp L) =
      AddSubgroup.closure (Set.range fun i ↦ (proj i : (κ → ℝ) →L[ℝ] ℝ).comp L')) :
    ∃ M : GL κ ℤ, ∀ w, L' w = (M : Matrix κ κ ℤ).map (↑) *ᵥ L w := by
  obtain ⟨M, hM⟩ := closure_range_proj_comp_le_iff.1 h.ge
  obtain ⟨N, hN⟩ := closure_range_proj_comp_le_iff.1 h.le
  exact exists_generalLinearGroup_mulVec_eq_of_mulVec_eq hL hM hN

end ContinuousLinearMap
