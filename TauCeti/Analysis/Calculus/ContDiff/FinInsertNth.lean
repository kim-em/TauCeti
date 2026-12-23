/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of coordinate insertion and of homogeneous ratios

Inserting a coordinate into a tuple, $`x \mapsto \operatorname{insertNth}(i, f(x), g(x))`, is as
smooth as its inputs; this is the differentiable counterpart of Mathlib's
{name}`Continuous.finInsertNth`.

As a consequence, the homogeneous-ratio maps
$`z \mapsto (\operatorname{insertNth}(i, c, z)(\operatorname{succAbove}(j, k)) / \operatorname{insertNth}(i, c, z)(j))_k`
are smooth, indeed analytic, wherever the denominator is nonzero, for coordinates in any normed
division algebra over the base field. For $`c = 1` these are the transition maps between the
standard affine charts of projective space, so this file supplies the smoothness of every atlas of
projective space built from homogeneous ratios.
-/

public section

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n : ℕ} {r : ℕ∞ω}

/-- Inserting a coordinate into a tuple preserves smoothness: if {lean}`f` and {lean}`g` are $`C^r`,
then so is $`x \mapsto \operatorname{insertNth}(i, f(x), g(x))`. -/
theorem ContDiff.finInsertNth {F : Fin (n + 1) → Type*} [∀ j, NormedAddCommGroup (F j)]
    [∀ j, NormedSpace 𝕜 (F j)] (i : Fin (n + 1)) {f : E → F i}
    {g : E → ∀ j : Fin n, F (i.succAbove j)} (hf : ContDiff 𝕜 r f) (hg : ContDiff 𝕜 r g) :
    ContDiff 𝕜 r fun x ↦ i.insertNth (f x) (g x) := by
  refine contDiff_pi.2 fun j ↦ ?_
  induction j using i.succAboveCases with
  | x => simpa using hf
  | p j => simpa using contDiff_pi.1 hg j

namespace Fin

variable {𝕜' : Type*} [NormedDivisionRing 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- The homogeneous-ratio map $`z \mapsto (w(\operatorname{succAbove}(j, k)) / w(j))_k`, where
{forward_lean}`w = Fin.insertNth i c z` inserts the constant coordinate {lean}`c` in position
{lean}`i`, is $`C^r` over {lean}`𝕜` on the set where $`w j \ne 0`. The coordinates may lie in any
normed division algebra {lean}`𝕜'` over {lean}`𝕜`, such as $`\mathbb{C}` or the quaternions over
$`\mathbb{R}`. For $`c = 1` these maps are the transition maps between the standard affine charts of
projective space over {lean}`𝕜'`, for instance over {lean}`𝕜`, $`\mathbb{C}` or the quaternions. -/
theorem contDiffOn_insertNth_div (i j : Fin (n + 1)) (c : 𝕜') :
    ContDiffOn 𝕜 r
      (fun z : Fin n → 𝕜' ↦ fun k ↦
        Fin.insertNth (α := fun _ ↦ 𝕜') i c z (j.succAbove k) /
          Fin.insertNth (α := fun _ ↦ 𝕜') i c z j)
      {z | Fin.insertNth (α := fun _ ↦ 𝕜') i c z j ≠ 0} := by
  have hw (l : Fin (n + 1)) :
      ContDiff 𝕜 r fun z : Fin n → 𝕜' ↦ Fin.insertNth (α := fun _ ↦ 𝕜') i c z l :=
    contDiff_pi.1 ((contDiff_const (c := c)).finInsertNth (F := fun _ ↦ 𝕜') i contDiff_id) l
  have hinv (x : 𝕜') (hx : x ≠ 0) : ContDiffAt 𝕜 r Inv.inv x := by
    simpa only [Ring.inverse_eq_inv', Units.val_mk0] using contDiffAt_ringInverse 𝕜 (Units.mk0 x hx)
  refine contDiffOn_pi.2 fun k ↦ ?_
  simpa only [div_eq_mul_inv, Function.comp_def] using (hw _).contDiffOn.mul fun z hz ↦
    ((hinv _ hz).comp z (hw j).contDiffAt).contDiffWithinAt

end Fin
