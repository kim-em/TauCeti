/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Cramer's rule in the coordinates of a basis

Let $`b` be a basis of a module $`F`, let $`v` be a family of $`p` vectors of $`F`, and let
$`\sigma` pick $`p` coordinates. Write $`A` for the $`p \times p` matrix of the coordinates
$`\sigma` of the vectors $`v`. Combining the vectors $`v(i)` by row $`j_0` of the adjugate of $`A`
gives a vector whose $`l`-th coordinate is the determinant of $`A` with column $`j_0` replaced by
the $`l`-th coordinates of the $`v(i)`: this is Cramer's rule, applied to each coordinate.

## Main results

* {forward}`Module.Basis.coord_sum_adjugate_smul_eq_det_updateCol`: Cramer's rule in coordinates.

## References

* M. Raynaud and L. Gruson, _Critères de platitude et de projectivité_, Première partie, proof of
  Lemme 5.4.2, which applies this to the relations of a presentation.
-/

public section

namespace Module.Basis

variable {R F ι : Type*} [CommRing R] [AddCommGroup F] [Module R F] (b : Basis ι R F)

/-- *Cramer's rule in coordinates.* The {lean}`l`-th coordinate of the combination of the vectors
$`v(i)` by row {lean}`j₀` of the adjugate of their coordinate matrix
$`A = \bigl(\operatorname{coord}_{b,\sigma(j)}(v(i))\bigr)_{i,j}` is the determinant of $`A` with
column {lean}`j₀` replaced by the {lean}`l`-th coordinates of the $`v(i)`. -/
theorem coord_sum_adjugate_smul_eq_det_updateCol {p : ℕ} (σ : Fin p → ι) (v : Fin p → F)
    (j₀ : Fin p) (l : ι) :
    b.coord l (∑ i, (Matrix.of fun i j ↦ b.coord (σ j) (v i)).adjugate j₀ i • v i) =
      ((Matrix.of fun i j ↦ b.coord (σ j) (v i)).updateCol j₀ fun i ↦ b.coord l (v i)).det := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, map_sum]
  simp [Matrix.mulVec, dotProduct]

end Module.Basis
