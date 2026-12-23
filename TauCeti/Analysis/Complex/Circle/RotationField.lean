/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Normed.Operator.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous fields of rotations of the plane

A field $`g : E \to` {name}`Circle` of unit complex numbers on a topological space $`E` gives a
field of rotations $`p \mapsto` {name}`rotation`$`(g(p))` of the plane. This file records that the
field of rotations, as real-linear maps of $`\mathbb{C}`, depends continuously on $`p` wherever $`g`
does.

## Main results

* {forward}`ContinuousOn.rotation_toContinuousLinearEquiv`: the rotations $`w \mapsto g(p) w` depend
  continuously on $`p \in s`, as elements of {lean}`ℂ →L[ℝ] ℂ`, when $`g` is continuous on $`s`.
-/

public section

variable {E : Type*} [TopologicalSpace E] {g : E → Circle} {s : Set E}

/-- The rotations $`w \mapsto g(p) w` depend continuously on $`p \in s` as real-linear maps of
$`\mathbb{C}` when {lean}`g` is continuous on {lean}`s`. -/
theorem ContinuousOn.rotation_toContinuousLinearEquiv (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s) :
    ContinuousOn (fun p ↦ ((rotation (g p)).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)) s :=
  -- `rotation (g p) z` and `ContinuousLinearMap.mul ℝ ℂ (g p) z` both simplify to `g p * z`.
  ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn hg).congr fun _ _ ↦
    ContinuousLinearMap.ext fun _ ↦ by simp
