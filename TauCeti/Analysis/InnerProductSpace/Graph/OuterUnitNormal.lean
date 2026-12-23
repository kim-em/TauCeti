/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.OuterUnitNormal
public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Algebra.Module.AddSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The outer unit normal inside a graph patch

Let $`\Omega` be a set in a real Hilbert space with a graph patch on an open set $`U`:

$`U \cap \Omega = U \cap \{z \mid \gamma(z) < \langle z, \nu\rangle\}`,

with $`\nu \ne 0`, $`\gamma` continuous on $`U` and invariant along $`\nu` (see
{module}`TauCeti.Analysis.InnerProductSpace.Graph.Patch`). At a frontier point $`x \in U` where
$`\gamma` is differentiable, the set has exactly one outer unit normal, namely

$`n = (\nabla\gamma(x) - \nu) / \|\nabla\gamma(x) - \nu\|`

({forward}`TauCeti.isOuterUnitNormalAt_iff_of_inter_eq`): $`\nabla\gamma(x) - \nu` is the gradient
at $`x` of $`\gamma - \langle \cdot, \nu\rangle`, which is negative on $`\Omega` and vanishes on the
frontier. In the coordinates $`(\langle z, \nu\rangle, z - \langle z, \nu\rangle \nu)` of a boundary
chart, where $`\Omega` lies above the graph of $`\gamma`, this is the familiar
$`(-1, \nabla\gamma) / \sqrt{1 + \|\nabla\gamma\|^2}` when $`\|\nu\| = 1`. If $`\gamma` is $`C^1` on
$`U`, the outer unit normal is therefore continuous on the frontier inside the patch
({forward}`TauCeti.continuousOn_outerUnitNormal_of_inter_eq`).

Existence is a first-order expansion of $`\gamma - \langle \cdot, \nu\rangle` at $`x`. Uniqueness
uses the frontier curves $`s \mapsto x + s v + c(s) \nu`, with $`c(s)` chosen so that the point lies
on the graph: their tangent vectors at $`x` are
$`v + \langle \nabla\gamma(x) - \nu, v\rangle \nu / \|\nu\|^2`, and an outer unit normal must be
orthogonal to all of them ({name}`Set.IsOuterUnitNormalAt.inner_eq_zero_of_tendsto`). This forces it
onto the line through $`\nabla\gamma(x) - \nu`, and the direction condition fixes the sign.

## References

* R. Kress, _Linear Integral Equations_, 3rd ed., Springer, 2014, §2.5 (the normal of a $`C^2`
  boundary in local charts).
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped RealInnerProductSpace Gradient

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {U Ω : Set F} {ν x : F} {γ : F → ℝ}

/-- The vector $`\nabla\gamma(y) - \nu`, the gradient of $`\gamma - \langle \cdot, \nu\rangle`, is
nonzero: {lean}`γ` has no derivative along {lean}`ν`, so its inner product with {lean}`ν` is
$`-\|\nu\|^2`. -/
private theorem gradient_sub_ne_zero (hν : ν ≠ 0) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (y : F) : ∇ γ y - ν ≠ 0 := fun h ↦ by
  have := congrArg (fun v ↦ ⟪v, ν⟫) h
  simp only [inner_sub_left, inner_gradient_left,
    fderiv_apply_eq_zero_of_forall_periodic_smul (fun t z ↦ hγν z t), zero_sub, inner_zero_left,
    neg_eq_zero] at this
  exact hν (inner_self_eq_zero.1 this)

/-- Along the line $`s \mapsto x + s v`, the function $`\gamma - \langle \cdot, \nu\rangle` has
derivative {lean}`⟪∇ γ x - ν, v⟫` at $`s = 0`. -/
private theorem hasDerivAt_sub_inner (hγ : DifferentiableAt ℝ γ x) (v : F) :
    HasDerivAt (fun s : ℝ ↦ γ (x + s • v) - ⟪x + s • v, ν⟫) ⟪∇ γ x - ν, v⟫ 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ γ (x + s • v)) (fderiv ℝ γ x v) 0 :=
    hγ.hasFDerivAt.hasLineDerivAt v
  have h2 : HasDerivAt (fun s : ℝ ↦ ⟪x + s • v, ν⟫) ⟪v, ν⟫ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const ⟪v, ν⟫).const_add ⟪x, ν⟫
    convert h using 1
    · ext s
      simp [inner_add_left, real_inner_smul_left]
    · simp
  rw [inner_sub_left, inner_gradient_left, real_inner_comm v ν]
  exact h1.sub h2

/-- At a point {lean}`x` of the graph,
$`(\gamma - \langle \cdot, \nu\rangle)(x + s v) / s \to \langle \nabla\gamma(x) - \nu, v\rangle` as
$`s \to 0^+`.
-/
private theorem tendsto_slope_sub_inner (hγ : DifferentiableAt ℝ γ x) (hx0 : γ x = ⟪x, ν⟫)
    (v : F) :
    Tendsto (fun s : ℝ ↦ s⁻¹ * (γ (x + s • v) - ⟪x + s • v, ν⟫)) (𝓝[>] 0)
      (𝓝 ⟪∇ γ x - ν, v⟫) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_sub_inner (ν := ν) hγ v)).mono_left
    (nhdsGT_le_nhdsNE (0 : ℝ))
  simpa [hx0] using h

/-- *Existence of the outer unit normal in a graph patch*: at a frontier point $`x \in U` where
{lean}`γ` is differentiable, $`(\nabla\gamma(x) - \nu) / \|\nabla\gamma(x) - \nu\|` is an outer unit
normal. -/
private theorem isOuterUnitNormalAt_of_inter_eq (hU : IsOpen U) (hν : ν ≠ 0)
    (hγ : ContinuousOn γ U) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}) (hxU : x ∈ U) (hx : x ∈ frontier Ω)
    (hγx : DifferentiableAt ℝ γ x) :
    Ω.IsOuterUnitNormalAt x (‖∇ γ x - ν‖⁻¹ • (∇ γ x - ν)) := by
  set w := ∇ γ x - ν with hw_def
  have hw : w ≠ 0 := gradient_sub_ne_zero hν hγν x
  have hx0 : γ x = ⟪x, ν⟫ := apply_eq_inner_of_mem_frontier hU hν hγ hγν hΩ hxU hx
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hxU
  have hwn : ⟪w, ‖w‖⁻¹ • w⟫ = ‖w‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hline (a : F) : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • a ∈ U :=
    ((Continuous.tendsto' (f := fun s : ℝ ↦ x + s • a) (by fun_prop) 0 x (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_mem hUx
  refine isOuterUnitNormalAt_iff.2 ⟨norm_smul_inv_norm hw, ?_, ?_⟩
  · -- Along `±n`, the function `γ - ⟪·, ν⟫` has slope `∓‖w‖` at `x`.
    have hin := (tendsto_slope_sub_inner hγx hx0 (-(‖w‖⁻¹ • w))).eventually
      (gt_mem_nhds (show ⟪w, -(‖w‖⁻¹ • w)⟫ < 0 by rw [inner_neg_right, hwn]; linarith))
    have hout := (tendsto_slope_sub_inner hγx hx0 (‖w‖⁻¹ • w)).eventually
      (lt_mem_nhds (show 0 < ⟪w, ‖w‖⁻¹ • w⟫ by rw [hwn]; exact hwpos))
    filter_upwards [hline (-(‖w‖⁻¹ • w)), hline (‖w‖⁻¹ • w), hin, hout, self_mem_nhdsWithin]
      with s hsU hsU' hsin hsout (hs : 0 < s)
    rw [smul_neg, ← sub_eq_add_neg] at hsU hsin
    refine ⟨(mem_iff_lt_inner_of_inter_eq hΩ hsU).2 ?_, fun hcl ↦ ?_⟩
    · have := mul_neg_of_pos_of_neg hs hsin
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
      linarith
    · have hle : γ (x + s • ‖w‖⁻¹ • w) ≤ ⟪x + s • ‖w‖⁻¹ • w, ν⟫ :=
        ((Set.ext_iff.1 (inter_closure_eq_inter_setOf_le_inner hU hν hγ hγν hΩ) _).1
          ⟨hsU', hcl⟩).2
      have := mul_pos hs hsout
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
      linarith
  · -- On the frontier `⟪y, ν⟫ = γ y`, so `⟪n, y - x⟫` is a multiple of the remainder of the
    -- first-order expansion of `γ` at `x`.
    have hfr : ∀ᶠ y in 𝓝[frontier Ω \ {x}] x, ⟪y, ν⟫ = γ y := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hUx, self_mem_nhdsWithin] with y hyU hy
      exact ((Set.ext_iff.1 (inter_frontier_eq_inter_setOf_inner_eq hU hν hγ hγν hΩ) y).1
        ⟨hyU, hy.1⟩).2
    have hlo := ((hγx.hasFDerivAt.isLittleO.mono nhdsWithin_le_nhds).norm_right.const_mul_left
      (-‖w‖⁻¹) : (fun y ↦ -‖w‖⁻¹ * (γ y - γ x - fderiv ℝ γ x (y - x))) =o[𝓝[frontier Ω \ {x}] x]
        fun y ↦ ‖y - x‖)
    refine (hlo.congr' ?_ EventuallyEq.rfl).tendsto_div_nhds_zero
    filter_upwards [hfr] with y hy
    simp only [hw_def, real_inner_smul_left, inner_sub_left, inner_gradient_left, inner_sub_right,
      map_sub]
    linear_combination ‖∇ γ x - ν‖⁻¹ * (real_inner_comm y ν + hy + hx0 - real_inner_comm x ν)

/-- In a graph patch, every outer unit normal at a frontier point $`x \in U` where {lean}`γ` is
differentiable is a multiple of $`\nabla\gamma(x) - \nu`: it is orthogonal to the tangent vectors
$`v + \langle \nabla\gamma(x) - \nu, v\rangle \nu / \|\nu\|^2` of the frontier curves
$`s \mapsto x + s v + c(s) \nu`. -/
private theorem eq_smul_of_isOuterUnitNormalAt (hU : IsOpen U) (hν : ν ≠ 0)
    (hγ : ContinuousOn γ U) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}) (hxU : x ∈ U) (hx : x ∈ frontier Ω)
    (hγx : DifferentiableAt ℝ γ x) {m : F} (hm : Ω.IsOuterUnitNormalAt x m) :
    m = (-(⟪ν, ν⟫⁻¹ * ⟪m, ν⟫)) • (∇ γ x - ν) := by
  set w := ∇ γ x - ν
  set k := ⟪ν, ν⟫⁻¹
  have hk : k * ⟪ν, ν⟫ = 1 := inv_mul_cancel₀ (inner_self_ne_zero.2 hν)
  have hx0 : γ x = ⟪x, ν⟫ := apply_eq_inner_of_mem_frontier hU hν hγ hγν hΩ hxU hx
  have htan : ∀ v, ⟪m, v + (k * ⟪w, v⟫) • ν⟫ = 0 := fun v ↦ by
    -- The curve `c s = x + s v + c(s) ν` on the graph, with `c(s) = k (γ - ⟪·, ν⟫)(x + s v)`.
    set c : ℝ → F := fun s ↦ x + s • v + (k * (γ (x + s • v) - ⟪x + s • v, ν⟫)) • ν
    have hd : Tendsto (fun s ↦ s⁻¹ • (c s - x)) (𝓝[>] 0) (𝓝 (v + (k * ⟪w, v⟫) • ν)) := by
      have h := ((tendsto_slope_sub_inner hγx hx0 v).const_mul k).smul_const ν |>.const_add v
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [show c s - x = s • v + (k * (γ (x + s • v) - ⟪x + s • v, ν⟫)) • ν by
        simp only [c]; abel, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
        mul_left_comm]
    -- The curve tends to `x`, so it eventually lies in `U`, and there on the frontier.
    refine hm.inner_eq_zero_of_tendsto ?_ hd
    filter_upwards [tendsto_of_tendsto_inv_smul_sub hd (hU.mem_nhds hxU)] with s hsU
    refine ((Set.ext_iff.1 (inter_frontier_eq_inter_setOf_inner_eq hU hν hγ hγν hΩ) _).2
      ⟨hsU, ?_⟩).2
    simp only [c, mem_ofPred_eq, hγν, inner_add_left, real_inner_smul_left]
    linear_combination (γ (x + s • v) - (⟪x, ν⟫ + s * ⟪v, ν⟫)) * hk
  -- `u = m + k ⟪m, ν⟫ w` is orthogonal to every vector, hence zero.
  set u := m + (k * ⟪m, ν⟫) • w
  have hu : ∀ v, ⟪u, v⟫ = 0 := fun v ↦ by
    have := htan v
    rw [inner_add_right, real_inner_smul_right] at this
    rw [inner_add_left, real_inner_smul_left, ← this]
    ring
  have hu0 : u = 0 := inner_self_eq_zero.1 (hu u)
  rw [neg_smul, eq_neg_iff_add_eq_zero]
  exact hu0

/-- *The outer unit normal in a graph patch.* Let {lean}`U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}` on an open
set {lean}`U`, with $`\nu \ne 0` and {lean}`γ` continuous on {lean}`U` and invariant along
{lean}`ν`. At a frontier point $`x \in U` where {lean}`γ` is differentiable, the outer unit normals
of {lean}`Ω` at {lean}`x` are exactly the vector
$`(\nabla\gamma(x) - \nu) / \|\nabla\gamma(x) - \nu\|`. -/
theorem isOuterUnitNormalAt_iff_of_inter_eq (hU : IsOpen U) (hν : ν ≠ 0)
    (hγ : ContinuousOn γ U) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}) (hxU : x ∈ U) (hx : x ∈ frontier Ω)
    (hγx : DifferentiableAt ℝ γ x) {n : F} :
    Ω.IsOuterUnitNormalAt x n ↔ n = ‖∇ γ x - ν‖⁻¹ • (∇ γ x - ν) := by
  have hn₀ := isOuterUnitNormalAt_of_inter_eq hU hν hγ hγν hΩ hxU hx hγx
  refine ⟨fun hn ↦ ?_, fun h ↦ h ▸ hn₀⟩
  have hw := norm_ne_zero_iff.2 (gradient_sub_ne_zero hν hγν x)
  -- `n` is a multiple of the outer unit normal `n₀`, so it is `n₀`.
  have hn' : n = ((-(⟪ν, ν⟫⁻¹ * ⟪n, ν⟫)) * ‖∇ γ x - ν‖) • (‖∇ γ x - ν‖⁻¹ • (∇ γ x - ν)) := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hw, mul_one]
    exact eq_smul_of_isOuterUnitNormalAt hU hν hγ hγν hΩ hxU hx hγx hn
  have h1 := hn₀.eq_one_of_smul (hn' ▸ hn)
  rw [hn', h1, one_smul]

/-- *The formula for the outer unit normal in a graph patch*: at a frontier point $`x \in U` where
{lean}`γ` is differentiable, {lean}`Set.outerUnitNormal Ω x = ‖∇ γ x - ν‖⁻¹ • (∇ γ x - ν)`. -/
theorem outerUnitNormal_eq_of_inter_eq (hU : IsOpen U) (hν : ν ≠ 0)
    (hγ : ContinuousOn γ U) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}) (hxU : x ∈ U) (hx : x ∈ frontier Ω)
    (hγx : DifferentiableAt ℝ γ x) :
    Ω.outerUnitNormal x = ‖∇ γ x - ν‖⁻¹ • (∇ γ x - ν) :=
  Set.outerUnitNormal_eq_of_iff fun _ ↦
    isOuterUnitNormalAt_iff_of_inter_eq hU hν hγ hγν hΩ hxU hx hγx

/-- *The outer unit normal is continuous in a $`C^1` graph patch*: if {lean}`γ` is $`C^1` on
{lean}`U`, then {lean}`Set.outerUnitNormal Ω` is continuous on the frontier of {lean}`Ω` inside
{lean}`U`. -/
theorem continuousOn_outerUnitNormal_of_inter_eq (hU : IsOpen U) (hν : ν ≠ 0)
    (hγ : ContDiffOn ℝ 1 γ U) (hγν : ∀ z (t : ℝ), γ (z + t • ν) = γ z)
    (hΩ : U ∩ Ω = U ∩ {z | γ z < ⟪z, ν⟫}) :
    ContinuousOn Ω.outerUnitNormal (U ∩ frontier Ω) := by
  have hd : ∀ y ∈ U, DifferentiableAt ℝ γ y := fun y hy ↦
    (hγ.differentiableOn one_ne_zero y hy).differentiableAt (hU.mem_nhds hy)
  have hgrad : ContinuousOn (∇ γ) U :=
    (hγ.gradient_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  have hN : ContinuousOn (fun y ↦ ‖∇ γ y - ν‖⁻¹ • (∇ γ y - ν)) U :=
    ((hgrad.sub continuousOn_const).norm.inv₀ fun y _ ↦
      norm_ne_zero_iff.2 (gradient_sub_ne_zero hν hγν y)).smul
      (hgrad.sub continuousOn_const)
  exact (hN.mono inter_subset_left).congr fun y hy ↦
    outerUnitNormal_eq_of_inter_eq hU hν hγ.continuousOn hγν hΩ hy.1 hy.2 (hd y hy.1)

end TauCeti
