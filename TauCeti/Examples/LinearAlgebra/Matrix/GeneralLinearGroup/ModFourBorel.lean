/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ModFourBorel
import Mathlib.Data.ZMod.Basic

set_option doc.verso true

/-!
# Examples of the selection of the Borel subgroup modulo four

* The unipotent matrices $`\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}` over
  $`\mathbb{Z}/4\mathbb{Z}`, the image of {name}`Matrix.GeneralLinearGroup.upperRightHom`, fix
  $`2 e_1`, satisfy $`\det (1 - g) = 0`, and include $`\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}`
  with odd upper-right entry, so {name}`MonoidHom.apply_mem_GL2Borel_of_odd` applies to them.
* Each of $`\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}` and
  $`\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}` fixes $`2 e_1` and satisfies $`\det (1 - g) = 0`,
  but their product $`\begin{pmatrix} 3 & 1 \\ 2 & 1 \end{pmatrix}` has $`\det (1 - g) = 2`: the
  hypotheses are needed on the products as well.
* The matrices $`\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}` and $`1` form a group fixing $`2 e_1`
  with $`\det (1 - g) = 0` and no odd upper-right entry, and
  $`\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}` is not upper triangular: without the odd entry,
  only the other alternative of {name}`MonoidHom.forall_mulVec_eq_or_forall_mem_GL2Borel`, that
  $`2 e_2` is fixed, holds.
-/

open Matrix
open Matrix.GeneralLinearGroup (upperRightHom)

/-! ## The unipotent matrices -/

example (x : ZMod 4) :
    det (1 - (upperRightHom x : Matrix (Fin 2) (Fin 2) (ZMod 4))) = 0 := by
  simp [det_fin_two]

example (x : ZMod 4) :
    (upperRightHom x : Matrix (Fin 2) (Fin 2) (ZMod 4)) *ᵥ ![2, 0] = ![2, 0] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

example (x : ZMod 4) : upperRightHom x ∈ TauCeti.GL2Borel (ZMod 4) := by
  have h := (upperRightHom (R := ZMod 4)).toMonoidHom.apply_mem_GL2Borel_of_odd
    (fun _ ↦ by simp [det_fin_two])
    (fun _ ↦ by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two])
    (τ := Multiplicative.ofAdd 1) (by simp) (Multiplicative.ofAdd x)
  rwa [AddChar.toMonoidHom_apply, toAdd_ofAdd] at h

/-! ### The hypotheses on products -/

example : det (1 - !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 0 := by
  simp [det_fin_two]

example : det (1 - !![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 0 := by
  simp [det_fin_two]

example : (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) *ᵥ ![2, 0] = ![2, 0] := by
  decide

example :
    det (1 - !![1, 1; 0, 1] * !![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 2 := by
  rw [det_fin_two]
  decide

/-! ### The odd upper-right entry -/

example : (!![1, 0; 2, 1] * !![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 1 := by
  decide

example : (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) *ᵥ ![0, 2] = ![0, 2] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

example : (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) (ZMod 4)) 1 0 ≠ 0 := by
  decide
