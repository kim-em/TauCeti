/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiability of functions pre-composed with absolute value

If the even reflection $`s \mapsto f |s|` of a curve $`f : \mathbb{R} \to E` is differentiable at
$`t : \mathbb{R}`, then $`f` is differentiable at $`|t|` when $`t \ne 0`, and right-differentiable
on {name}`Set.Ici` $`|t|` at $`|t|` for every $`t : \mathbb{R}` (including $`t = 0`, where
$`s \mapsto f |s|` depends only on the values of $`f` on $`[0, \infty)`).

Contrapositively, a curve that is nowhere right-differentiable on $`[0, \infty)` reflects via
$`s \mapsto f |s|` to a curve on $`\mathbb{R}` that is differentiable at no real number.

## Main statements

* {forward}`DifferentiableAt.of_comp_abs` — differentiability of $`s \mapsto f |s|` at $`t \ne 0`
  implies that $`f` is differentiable at $`|t|`.
* {forward}`DifferentiableAt.differentiableWithinAt_Ici_of_comp_abs` — differentiability of
  $`s \mapsto f |s|` at any $`t : \mathbb{R}` implies that $`f` is differentiable within
  $`[|t|, \infty)` at $`|t|`.
-/

public section

open Filter Set
open scoped Topology

namespace DifferentiableAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ}

/-- If $`s \mapsto f |s|` is differentiable at $`t \ne 0`, then {lean}`f` is differentiable at
$`|t|`. -/
theorem of_comp_abs (h : DifferentiableAt ℝ (fun s ↦ f |s|) t) (ht : t ≠ 0) :
    DifferentiableAt ℝ f |t| := by
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · have hpos : 0 < -t := neg_pos.mpr ht_neg
    have h' : DifferentiableAt ℝ (fun s ↦ f |s|) (- -t) := by rwa [neg_neg]
    have hd_neg : DifferentiableAt ℝ (fun s ↦ f |-s|) (-t) :=
      h'.comp (-t) differentiableAt_id.fun_neg
    have heq : (fun s : ℝ ↦ f |-s|) =ᶠ[𝓝 (-t)] f := by
      filter_upwards [Ioi_mem_nhds hpos] with s (hs : 0 < s)
      rw [abs_neg, abs_of_pos hs]
    rw [abs_of_neg ht_neg]
    exact hd_neg.congr_of_eventuallyEq heq.symm
  · have heq : (fun s : ℝ ↦ f |s|) =ᶠ[𝓝 t] f := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s)
      rw [abs_of_pos hs]
    rw [abs_of_pos ht_pos]
    exact h.congr_of_eventuallyEq heq.symm

/-- If $`s \mapsto f |s|` is differentiable at $`t : \mathbb{R}`, then {lean}`f` is
right-differentiable at $`|t|`. -/
theorem differentiableWithinAt_Ici_of_comp_abs (h : DifferentiableAt ℝ (fun s ↦ f |s|) t) :
    DifferentiableWithinAt ℝ f (Ici |t|) |t| := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [abs_zero]
    exact h.differentiableWithinAt.congr (fun s hs ↦ by rw [abs_of_nonneg hs]) (by simp)
  · exact (h.of_comp_abs ht).differentiableWithinAt

end DifferentiableAt
