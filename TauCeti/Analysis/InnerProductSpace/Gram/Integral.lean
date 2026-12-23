/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral Gram matrices

Whenever an integer matrix {forward_lean (ns := Matrix)}`(G : Matrix ι ι ℤ)` agrees after coercion
to $`\mathbb{R}` with the Gram matrix $`\operatorname{gram}_{\mathbb{R}}(v)` of a finite family $`v`
in a real inner product space, $`(\det G : \mathbb{R}) = \det(\operatorname{gram}_{\mathbb{R}}(v))`.
Linear independence of $`v` therefore yields $`1 \le \det G` and Hadamard's logarithmic bound
$`\log(\det G) \le \sum_i 2 \log \lVert v(i) \rVert`.

## Main results

* {forward}`Matrix.one_le_det_of_map_eq_gram`, {forward}`Matrix.log_det_le_of_map_eq_gram`:
  positivity $`1 \le \det G` and Hadamard's logarithmic upper bound for linearly independent $`v`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

/-- An integer matrix matching the Gram matrix of a linearly independent real family has
determinant at least $`1`. -/
theorem one_le_det_of_map_eq_gram {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : Matrix ι ι ℤ} {v : ι → E}
    (hG : G.map (Int.castRingHom ℝ) = Matrix.gram ℝ v) (hv : LinearIndependent ℝ v) :
    1 ≤ G.det := by
  have hpos : (0 : ℝ) < G.det := by
    rw [Int.cast_det]
    exact hG ▸ Matrix.det_gram_pos_iff.mpr hv
  exact Int.add_one_le_of_lt (mod_cast hpos)

/-- Logarithmic Hadamard bound for an integer matrix matching the Gram matrix of a linearly
independent real family. -/
theorem log_det_le_of_map_eq_gram {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : Matrix ι ι ℤ} {v : ι → E}
    (hG : G.map (Int.castRingHom ℝ) = Matrix.gram ℝ v) (hv : LinearIndependent ℝ v) :
    Real.log (G.det : ℝ) ≤ ∑ i : ι, 2 * Real.log ‖v i‖ := by
  rw [Int.cast_det]
  exact hG ▸ Matrix.log_det_gram_le hv

end Matrix
