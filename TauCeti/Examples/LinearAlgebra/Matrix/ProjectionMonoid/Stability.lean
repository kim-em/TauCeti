/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ProjectionKZero.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Stability
public import Mathlib.Analysis.Complex.Basic

set_option doc.verso true

/-!
# Checks: rank-one and rank-two corners of $`\mathbb{C}` in $`K_0`

Matrix stability of $`K_0` ({name}`TauCeti.ProjectionKZero.cornerEquiv`) uses a rank-one corner
$`\lambda \mapsto \lambda e_{ii}`. For $`A = \mathbb{C}` and $`M_2(\mathbb{C})`, identify
$`K_0(M_2(\mathbb{C}))` with $`K_0(\mathbb{C})` through the stability isomorphism of the corner
$`e_{00}`, and $`K_0(\mathbb{C})` with $`\mathbb{Z}` by the rank
({name}`TauCeti.ProjectionKZero.rankAddEquiv`).

* The corner $`\lambda \mapsto \lambda e_{00}` sends the class $`[1]` of $`K_0(\mathbb{C})` to the
  class of the projection $`e_{00}`, which corresponds to the generator $`1` of $`\mathbb{Z}`.
* The corner $`\lambda \mapsto \lambda (e_{00} + e_{11}) = \lambda 1` of the rank-two projection
  $`1 = e_{00} + e_{11}` of $`M_2(\mathbb{C})` sends $`[1]` to $`2`, so it induces multiplication by
  $`2` on $`\mathbb{Z}` and is not an isomorphism, unlike the rank-one corner $`e_{00}`.

These are finite-matrix analogues of the corresponding statements for the compact operators.
-/

public section

open Matrix Algebra

namespace TauCeti.CornerKZeroExample

/-- The class $`[1]` of $`K_0(\mathbb{C})`, of the $`1 \times 1` identity matrix. -/
noncomputable abbrev classOne : ProjectionKZero ℂ :=
  GrothendieckAddGroup.of (ProjectionMonoid.mk (1 : Matrix (Fin 1) (Fin 1) ℂ) (.one _))

/-- The $`1 \times 1` matrix over $`M_2(\mathbb{C})` with entry $`e_{00}`, the image of $`1` under
the corner. -/
noncomputable abbrev cornerOne : Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℂ) :=
  (1 : Matrix (Fin 1) (Fin 1) ℂ).map (singleNonUnitalStarRingHom ℂ (0 : Fin 2))

/-- The entry of {name}`cornerOne` is $`e_{00}`. -/
theorem cornerOne_apply (i j : Fin 1) : cornerOne i j = single 0 0 1 := by
  simp [Subsingleton.elim i j]

/-- {name}`cornerOne` is a projection. -/
theorem isStarProjection_cornerOne : IsStarProjection cornerOne :=
  (IsStarProjection.one _).matrix_map _

/-- *The rank-one corner sends `[1]` to `[e₀₀]`.* -/
example : ProjectionKZero.map (singleNonUnitalStarRingHom ℂ (0 : Fin 2)) classOne =
    GrothendieckAddGroup.of (ProjectionMonoid.mk cornerOne isStarProjection_cornerOne) :=
  ProjectionKZero.map_of_mk _ _

/-- *`[e₀₀]` corresponds to the generator `1`.* Under the stability isomorphism of the corner
`e₀₀` and the rank, the image `[e₀₀]` of `[1]` corresponds to the generator `1` of `ℤ`. -/
example : ProjectionKZero.rankAddEquiv ℂ ((ProjectionKZero.cornerEquiv (0 : Fin 2)).symm
    (GrothendieckAddGroup.of (ProjectionMonoid.mk cornerOne isStarProjection_cornerOne))) = 1 := by
  rw [ProjectionKZero.cornerEquiv_symm_of, ProjectionMonoid.cornerEquiv_symm_mk,
    ProjectionKZero.rankAddEquiv_of_mk]
  have h : cornerOne = single 0 0 (single 0 0 1) := by
    ext1 i j
    rw [cornerOne_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, single_apply_same]
  rw [h, comp_single_single, ← diagonal_single, rank_diagonal]
  simp

/-- The unital corner $`\lambda \mapsto \lambda 1` of the rank-two projection $`1 = e_{00} + e_{11}`
of $`M_2(\mathbb{C})`. -/
noncomputable def rankTwoCorner : ℂ →⋆ₙ+* Matrix (Fin 2) (Fin 2) ℂ :=
  NonUnitalStarRingHom.ofClass (StarAlgHom.ofId ℂ (Matrix (Fin 2) (Fin 2) ℂ))

/-- The rank-two corner is $`\lambda \mapsto \lambda 1`. -/
theorem rankTwoCorner_apply (c : ℂ) : rankTwoCorner c = c • 1 := by
  rw [rankTwoCorner, NonUnitalStarRingHom.coe_ofClass, StarAlgHom.ofId_apply,
    Algebra.algebraMap_eq_smul_one]

/-- The rank-two corner, read through the stability isomorphism of the corner $`e_{00}` and the
rank, as an endomorphism of $`\mathbb{Z}`. -/
noncomputable def rankTwoCornerInt : ℤ →+ ℤ :=
  (ProjectionKZero.rankAddEquiv ℂ).toAddMonoidHom.comp <|
    (ProjectionKZero.cornerEquiv (0 : Fin 2)).symm.toAddMonoidHom.comp <|
      (ProjectionKZero.map rankTwoCorner).comp (ProjectionKZero.rankAddEquiv ℂ).symm.toAddMonoidHom

/-- *The rank-two corner sends $`[1]` to $`2`.* -/
theorem rankTwoCornerInt_one : rankTwoCornerInt 1 = 2 := by
  have h : (ProjectionKZero.rankAddEquiv ℂ).symm 1 = classOne := by
    simpa using ProjectionKZero.rankAddEquiv_symm_natCast ℂ 1
  simp only [rankTwoCornerInt, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
    Function.comp_apply, h, ProjectionKZero.map_of_mk, ProjectionKZero.cornerEquiv_symm_of,
    ProjectionMonoid.cornerEquiv_symm_mk, ProjectionKZero.rankAddEquiv_of_mk]
  have h1 : comp (Fin 1) (Fin 1) (Fin 2) (Fin 2) ℂ
      ((1 : Matrix (Fin 1) (Fin 1) ℂ).map rankTwoCorner) = 1 := by
    rw [Matrix.map_one rankTwoCorner (map_zero _) (by simp [rankTwoCorner_apply]), comp_one]
  rw [h1, rank_one]
  simp

/-- *The rank-two corner induces multiplication by $`2` on $`\mathbb{Z}`.* -/
theorem rankTwoCornerInt_apply (n : ℤ) : rankTwoCornerInt n = 2 * n := by
  have h := map_zsmul rankTwoCornerInt n 1
  rw [zsmul_one, Int.cast_id, rankTwoCornerInt_one, smul_eq_mul] at h
  rw [h, mul_comm]

/-- *The rank-two corner is not an isomorphism on `K₀`*: its image misses the class
corresponding to `1`. -/
example : ¬ Function.Surjective (ProjectionKZero.map rankTwoCorner) := by
  intro h
  obtain ⟨x, hx⟩ := h ((ProjectionKZero.cornerEquiv (0 : Fin 2))
    ((ProjectionKZero.rankAddEquiv ℂ).symm 1))
  have h2 := rankTwoCornerInt_apply (ProjectionKZero.rankAddEquiv ℂ x)
  simp only [rankTwoCornerInt, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
    Function.comp_apply, AddEquiv.symm_apply_apply, hx, AddEquiv.apply_symm_apply] at h2
  omega

end TauCeti.CornerKZeroExample
