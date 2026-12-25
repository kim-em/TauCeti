/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Rotations of $`R^3` as oriented orthonormal frames

Over a commutative ring $`R`, call $`u, v \in R^3` orthonormal when $`u \cdot u = v \cdot v = 1` and
$`u \cdot v = 0`. A rotation $`A \in \operatorname{SO}(3, R)`, that is, a matrix with
$`A^T \cdot A = 1` and $`\det A = 1`, is determined by its first two columns $`u = A e_0` and
$`v = A e_1`, which are orthonormal, and its third column is their cross product $`u \times v`.
Conversely, for any orthonormal pair the matrix
{forward}`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame` applied to $`u` and $`v` with columns $`u`,
$`v` and $`u \times v` lies in $`\operatorname{SO}(3, R)`. So $`\operatorname{SO}(3, R)` is the set
of orthonormal pairs of $`R^3`. Multiplying a frame matrix on the left by
$`g \in \operatorname{SO}(3, R)` multiplies both vectors of the pair by $`g`, since such matrices
preserve the cross product ({name}`Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup`).

For $`R = \mathbb{R}` the dot product is the Euclidean inner product: $`(u, v, u \times v)` is then
the unique positively oriented orthonormal basis starting with $`u` and $`v`, and an orthonormal
pair is a unit tangent vector $`v` at the point $`u` of the unit sphere. The topological form of
this identification is
{name (scope := "TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal")}`TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup`.

## Main declarations

* {forward}`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame`: the matrix with columns $`u`, $`v`,
  $`u \times v`.
* {forward}`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff`: it lies in
  $`\operatorname{SO}(3, R)` exactly when $`u` and $`v` are orthonormal.
* {forward}`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero_col_one`: every rotation is the
  matrix of the frame of its first two columns.
* {forward}`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mulVec_mulVec`: rotating the frame by $`g`
  multiplies its matrix by $`g`.
-/

public section

open Matrix

namespace TauCeti.Matrix.SpecialOrthogonalGroup

variable {R : Type*} [CommRing R]

attribute [local instance] starRingOfComm

/-- The $`3 \times 3` matrix whose columns are {lean}`u`, {lean}`v` and {lean}`u ⨯₃ v`. When
{lean}`u` and {lean}`v` are orthonormal for the dot product it lies in $`\operatorname{SO}(3, R)`
and carries the standard basis to {lean}`(u, v, u ⨯₃ v)`
({forward}`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff`). -/
def ofFrame (u v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  (of ![u, v, u ⨯₃ v])ᵀ

/-- The entries of {lean}`ofFrame u v`: its {lean}`j`th column is the {lean}`j`th vector of
{lean}`(u, v, u ⨯₃ v)`. -/
theorem ofFrame_apply (u v : Fin 3 → R) (i j : Fin 3) :
    ofFrame u v i j = ![u, v, u ⨯₃ v] j i :=
  (rfl)

/-- The first column of {lean}`ofFrame u v` is {lean}`u`. -/
@[simp]
theorem ofFrame_col_zero (u v : Fin 3 → R) : (ofFrame u v).col 0 = u :=
  (rfl)

/-- The second column of {lean}`ofFrame u v` is {lean}`v`. -/
@[simp]
theorem ofFrame_col_one (u v : Fin 3 → R) : (ofFrame u v).col 1 = v :=
  (rfl)

/-- The third column of {lean}`ofFrame u v` is {lean}`u ⨯₃ v`. -/
@[simp]
theorem ofFrame_col_two (u v : Fin 3 → R) : (ofFrame u v).col 2 = u ⨯₃ v :=
  (rfl)

/-- The transpose of {lean}`ofFrame u v` times {lean}`ofFrame u v` is the Gram matrix of
{lean}`(u, v, u ⨯₃ v)`. -/
theorem transpose_ofFrame_mul_ofFrame (u v : Fin 3 → R) :
    (ofFrame u v)ᵀ * ofFrame u v = of fun i j ↦ ![u, v, u ⨯₃ v] i ⬝ᵥ ![u, v, u ⨯₃ v] j := by
  ext i j
  rw [mul_apply', ofFrame, transpose_transpose]
  rfl

/-- The determinant of {lean}`ofFrame u v` is the dot product of {lean}`u ⨯₃ v` with itself (over
$`\mathbb{R}`, the squared norm of {lean}`u ⨯₃ v`). -/
theorem det_ofFrame (u v : Fin 3 → R) : (ofFrame u v).det = (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := by
  have h := triple_product_eq_det u v (u ⨯₃ v)
  rw [triple_product_permutation, triple_product_permutation] at h
  rw [ofFrame, det_transpose]
  exact h.symm

/-- *A frame matrix lies in $`\operatorname{SO}(3, R)` exactly when the frame starts with two
orthonormal vectors*, that is, $`u \cdot u = v \cdot v = 1` and {lean}`u ⬝ᵥ v = 0`. The third vector
$`w = u \times v` then automatically satisfies $`w \cdot w = 1` and $`u \cdot w = v \cdot w = 0`,
and the matrix has determinant one; over $`\mathbb{R}` this says the frame is orthonormal and
positively oriented. -/
theorem ofFrame_mem_iff {u v : Fin 3 → R} :
    ofFrame u v ∈ specialOrthogonalGroup (Fin 3) R ↔
      u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', transpose_ofFrame_mul_ofFrame,
    det_ofFrame]
  refine ⟨fun ⟨h, _⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hu, hv, huv⟩ ↦ ?_⟩
  · simpa using congrFun₂ h 0 0
  · simpa using congrFun₂ h 1 1
  · simpa using congrFun₂ h 0 1
  have hcross : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 := by
    rw [cross_dot_cross, hu, hv, dotProduct_comm v u, huv]
    ring
  refine ⟨?_, hcross⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hu, hv, huv, dotProduct_comm v u, hcross, dot_self_cross, dot_cross_self,
      dotProduct_comm (u ⨯₃ v)]

/-- *A rotation is the frame matrix of its first two columns*: its third column is the cross
product of the first two. -/
theorem ofFrame_col_zero_col_one {A : Matrix (Fin 3) (Fin 3) R}
    (hA : A ∈ specialOrthogonalGroup (Fin 3) R) : ofFrame (A.col 0) (A.col 1) = A := by
  have h2 : A.col 0 ⨯₃ A.col 1 = A.col 2 := by
    rw [← mulVec_single_one, ← mulVec_single_one, ← mulVec_single_one,
      mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hA]
    congr 1
    ext i
    fin_cases i <;> simp [cross_apply]
  refine ext_col fun j ↦ ?_
  fin_cases j <;> simp [h2]

/-- *Rotating a frame rotates its matrix*:
$`\operatorname{ofFrame}(g u, g v) = g \cdot \operatorname{ofFrame}(u, v)` for a rotation {lean}`g`.
-/
theorem ofFrame_mulVec_mulVec {g : Matrix (Fin 3) (Fin 3) R}
    (hg : g ∈ specialOrthogonalGroup (Fin 3) R) (u v : Fin 3 → R) :
    ofFrame (g *ᵥ u) (g *ᵥ v) = g * ofFrame u v := by
  have h2 : (g *ᵥ u) ⨯₃ (g *ᵥ v) = g *ᵥ (u ⨯₃ v) :=
    mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hg u v
  refine ext_col fun j ↦ ?_
  fin_cases j <;> simp [col_mul_eq_mulVec_col, h2]

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The frame matrix depends continuously on the frame. -/
@[fun_prop]
theorem continuous_ofFrame : Continuous fun p : (Fin 3 → R) × (Fin 3 → R) ↦ ofFrame p.1 p.2 := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases j
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, ofFrame_apply,
        Nat.succ_eq_add_one, Nat.reduceAdd, cross_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, cons_val] <;>
      fun_prop

end TauCeti.Matrix.SpecialOrthogonalGroup
