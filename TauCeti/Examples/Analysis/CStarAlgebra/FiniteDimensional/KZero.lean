/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.MultiplicityMatrix.KZero
public import TauCeti.Examples.Analysis.CStarAlgebra.FiniteDimensional.MultiplicityMatrix

set_option doc.verso true

/-!
# Examples: $`K_0` of matrix algebras in minimal-projection coordinates

* *Corner embeddings $`M_1(\mathbb{C}) \to M_2(\mathbb{C})`*: both have multiplicity $`1`, so they
  induce the identity of $`\mathbb{Z}` on $`K_0`, sending the class of a rank-one projection to the
  class of a rank-one projection.
* *Scales of $`M_2(\mathbb{C})` and $`M_3(\mathbb{C})`*: both have ordered $`K_0`-group
  $`\mathbb{Z}` with positive cone $`\mathbb{N}`, but their scales are $`\{0, 1, 2\}` and
  $`\{0, 1, 2, 3\}`; the element $`3` lies in the second and not in the first.
-/

public section

namespace TauCeti.KZeroMatrixExample

open ProjectionKZero MultiplicityMatrixExample

/-- The corner embeddings $`M_1(\mathbb{C}) \to M_2(\mathbb{C})` induce the identity of
$`\mathbb{Z}` on $`K_0` in minimal-projection coordinates. -/
theorem cstarMatrixPiRankEquiv_map_cornerEmbedding (c : Fin 2)
    (x : ProjectionKZero (Unit → CStarMatrix (Fin 1) (Fin 1) ℂ)) :
    cstarMatrixPiRankEquiv _ (map (NonUnitalStarRingHom.ofClass (cornerEmbedding c)) x) =
      cstarMatrixPiRankEquiv _ x := by
  rw [NonUnitalStarAlgHom.cstarMatrixPiRankEquiv_map, multiplicityMatrix_cornerEmbedding,
    Matrix.map_one _ Nat.cast_zero Nat.cast_one, Matrix.one_mulVec]

/-- The element $`3` of $`K_0(M_3(\mathbb{C})) \cong \mathbb{Z}` is the class of a projection of
$`M_3(\mathbb{C})`. -/
theorem symm_three_mem_scale_cstarMatrix_three :
    (cstarMatrixRankEquiv (Fin 3)).symm 3 ∈ scale (CStarMatrix (Fin 3) (Fin 3) ℂ) := by
  rw [mem_scale_iff_cstarMatrixRankEquiv_mem_Icc, AddEquiv.apply_symm_apply]
  simp

/-- The element $`3` of $`K_0(M_2(\mathbb{C})) \cong \mathbb{Z}` is not the class of a projection of
$`M_2(\mathbb{C})`. -/
theorem symm_three_notMem_scale_cstarMatrix_two :
    (cstarMatrixRankEquiv (Fin 2)).symm 3 ∉ scale (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [mem_scale_iff_cstarMatrixRankEquiv_mem_Icc, AddEquiv.apply_symm_apply]
  simp

end TauCeti.KZeroMatrixExample
