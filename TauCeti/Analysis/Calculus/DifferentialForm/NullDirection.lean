/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed differential forms are constant along their null directions

Let $`\omega` be a differential form of positive degree on a normed space $`E`. A vector $`w` is a
_null direction_ of $`\omega` at $`y` when $`\omega_y(w, v_1, \ldots, v_k) = 0` for all $`v_i`. If
$`w` is a null direction of $`\omega` at every point near $`x` and $`d\omega_x = 0`, then $`\omega`
does not change to first order in the direction $`w`: $`D\omega_x(w) = 0`
({forward}`TauCeti.fderiv_apply_eq_zero_of_extDeriv_eq_zero`). Indeed, for the constant vector field
$`w`, Cartan's formula $`L_w \omega = \iota_w d\omega + d \iota_w \omega`
({name}`TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add`) has left side $`D\omega_x(w)`, the term
$`\iota_w d\omega` vanishes at $`x`, and $`\iota_w \omega` vanishes near $`x`, so its exterior
derivative vanishes at $`x`.

Integrating along segments: if $`\omega` is closed on an open convex set $`s`, and every vector of a
subspace $`K` is a null direction of $`\omega` at every point of $`s`, then $`\omega` takes the same
value at two points of $`s` whose difference lies in $`K`
({forward}`Convex.eq_of_extDeriv_eq_zero_of_sub_mem`). In submersion charts, where $`K` is the
kernel of the projection, this says that a closed form whose null directions contain the vertical
vectors is locally constant along the fibres; that is the local step in descending such forms to the
base of a submersion with connected fibres.

## Main results

* {forward}`TauCeti.fderiv_apply_eq_zero_of_extDeriv_eq_zero`: a closed form does not change to
  first order along a direction that is null for it near the point.
* {forward}`Convex.eq_of_extDeriv_eq_zero_of_sub_mem`: on an open convex set, a closed form is
  constant along a subspace of null directions.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 14.32 (the coordinate formula for the exterior derivative) and
  Theorem 14.35 (Cartan's formula).
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}

/-- *A closed form does not change along its null directions.* If {lean}`w` is a null direction of
the differential form {lean}`ω` at every point near {lean}`x`, that is
$`\omega_y(w, v_1, \ldots) = 0`, and the exterior derivative of {lean}`ω` vanishes at {lean}`x`,
then the derivative of {lean}`ω` at {lean}`x` in the direction {lean}`w` is zero. -/
theorem fderiv_apply_eq_zero_of_extDeriv_eq_zero {ω : E → E [⋀^Fin (k + 1)]→L[𝕜] F} {x w : E}
    (hω : DifferentiableAt 𝕜 ω x) (hd : extDeriv ω x = 0)
    (hw : ∀ᶠ y in 𝓝 x, ∀ v : Fin k → E, ω y (Fin.cons w v) = 0) :
    fderiv 𝕜 ω x w = 0 := by
  -- Cartan's formula for the constant vector field `w`; `ι_w ω` vanishes near `x`.
  have hloc : (fun y ↦ (ω y).curryLeft w) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hw] with y hy
    ext v
    exact hy v
  have h := lieDerivForm_eq_curryLeft_extDeriv_add (V := fun _ ↦ w) hω (differentiableAt_const w)
  rw [hloc.extDeriv_eq, ContinuousAlternatingMap.extDeriv_const, hd] at h
  simpa [lieDerivForm_def] using h

end TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ} {ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F}

/-- *A closed form is constant along a subspace of null directions.* Let {lean}`ω` be a differential
form, differentiable and closed on an open convex set {lean}`s`, such that every vector of a
subspace {lean}`K` is a null direction of {lean}`ω` at every point of {lean}`s`. Then {lean}`ω`
takes the same value at any two points of {lean}`s` whose difference lies in {lean}`K`. -/
theorem Convex.eq_of_extDeriv_eq_zero_of_sub_mem {s : Set E} (hsc : Convex ℝ s) (hs : IsOpen s)
    (hω : DifferentiableOn ℝ ω s) (hd : ∀ x ∈ s, extDeriv ω x = 0) {K : Submodule ℝ E}
    (hK : ∀ x ∈ s, ∀ w ∈ K, ∀ v : Fin k → E, ω x (Fin.cons w v) = 0) {x y : E} (hx : x ∈ s)
    (hy : y ∈ s) (hxy : y - x ∈ K) : ω y = ω x := by
  -- `ω` is constant along the segment `t ↦ x + t • (y - x)`.
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ∈ s :=
    hsc.add_smul_sub_mem hx hy ht
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ ω (x + t • (y - x))) 0 t := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hωt : DifferentiableAt ℝ ω (x + t • (y - x)) :=
      hω.differentiableAt (hs.mem_nhds (hmem t ht))
    convert hωt.hasFDerivAt.comp_hasDerivAt t hline using 1
    · rfl
    refine (TauCeti.fderiv_apply_eq_zero_of_extDeriv_eq_zero hωt (hd _ (hmem t ht)) ?_).symm
    filter_upwards [hs.mem_nhds (hmem t ht)] with z hz v
    exact hK z hz _ hxy v
  have hconst := constant_of_has_deriv_right_zero (f := fun t : ℝ ↦ ω (x + t • (y - x)))
    (a := 0) (b := 1) (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (by simp)
  simpa using hconst
