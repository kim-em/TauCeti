/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Caps of a unit sphere

For a unit vector $`a` of a real inner product space and a real number $`r`, the closed cap of the
unit sphere around $`a` at height $`r` is the set of unit vectors $`x` with
$`\langle x, a\rangle \ge r`. For $`r > 0` it is the closed ball around $`a` of angular radius
$`\operatorname{arccos}(r)`. This file records two criteria, stated through inner products only, for
caps to be disjoint and for a cap to lie in an open hemisphere. They are what keeps knotted arcs
confined to small caps apart when the caps are slid along a great circle. In finite dimension,
finitely many caps at any height below one cover the unit sphere.

## Main results

* {forward}`TauCeti.inner_lt_of_le_inner`: two caps at height $`r` around $`a` and $`b` are disjoint
  when $`\langle a, b\rangle < 2 r^2 - 1`.
* {forward}`TauCeti.inner_pos_of_le_inner`: a cap at height $`r` around $`a` lies in the open
  hemisphere around $`u` when $`\langle a, u\rangle \ge 0` and $`1 - \langle a, u\rangle^2 < r^2`.
* {forward}`TauCeti.exists_finset_forall_exists_le_inner`: for $`\kappa < 1`, finitely many caps at
  height $`\kappa` cover the unit sphere of a finite-dimensional space.
-/

public section

namespace TauCeti

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x a b u : F} {r : ℝ}

/-- *Disjoint caps.* For $`r > 0`, the closed caps {lean}`⟪x, a⟫ ≥ r` and {lean}`⟪x, b⟫ ≥ r` of the
unit sphere around unit vectors {lean}`a` and {lean}`b` are disjoint when
$`\langle a, b\rangle < 2 r^2 - 1`: a unit vector {lean}`x` in the first cap has {lean}`⟪x, b⟫ < r`.
-/
theorem inner_lt_of_le_inner (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hr : 0 < r)
    (hab : ⟪a, b⟫ < 2 * r ^ 2 - 1) (hxa : r ≤ ⟪x, a⟫) : ⟪x, b⟫ < r := by
  by_contra! hxb
  have hab' : ⟪a + b, a + b⟫ = 2 + 2 * ⟪a, b⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
    ring
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have h := real_inner_mul_inner_self_le x (a + b)
  rw [hab', hxx, inner_add_right] at h
  nlinarith

/-- *A cap inside a hemisphere.* For $`r > 0`, the closed cap {lean}`⟪x, a⟫ ≥ r` of the unit sphere
around a unit vector {lean}`a` lies in the open hemisphere {lean}`⟪x, u⟫ > 0` around a unit vector
{lean}`u` when {lean}`⟪a, u⟫ ≥ 0` and $`1 - \langle a, u\rangle^2 < r^2`, that is, when the
component of {lean}`a` orthogonal to {lean}`u` is shorter than {lean}`r`. -/
theorem inner_pos_of_le_inner (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (hr : 0 < r)
    (hau : 0 ≤ ⟪a, u⟫) (hau' : 1 - ⟪a, u⟫ ^ 2 < r ^ 2) (hxa : r ≤ ⟪x, a⟫) : 0 < ⟪x, u⟫ := by
  by_contra! hxu
  have hd : ⟪a - ⟪a, u⟫ • u, a - ⟪a, u⟫ • u⟫ = 1 - ⟪a, u⟫ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hu, real_inner_comm u a]
    ring
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have h := real_inner_mul_inner_self_le x (a - ⟪a, u⟫ • u)
  rw [hd, hxx, inner_sub_right, real_inner_smul_right] at h
  have h₂ : r ≤ ⟪x, a⟫ - ⟪a, u⟫ * ⟪x, u⟫ := by nlinarith
  nlinarith

/-- *Finitely many caps cover the sphere.* In a finite-dimensional real inner product space, for
$`\kappa < 1` there are finitely many unit vectors $`\theta` such that every unit vector $`v`
satisfies $`\kappa \le \langle \theta, v\rangle` for one of them. -/
theorem exists_finset_forall_exists_le_inner [FiniteDimensional ℝ F] {κ : ℝ} (hκ : κ < 1) :
    ∃ S : Finset F, (∀ θ ∈ S, ‖θ‖ = 1) ∧ ∀ v : F, ‖v‖ = 1 → ∃ θ ∈ S, κ ≤ ⟪θ, v⟫ := by
  -- Cover the unit sphere by finitely many balls of radius `1 - κ` around unit vectors.
  obtain ⟨S, hSs, hcov⟩ := (isCompact_sphere (0 : F) 1).elim_nhds_subcover
    (Metric.ball · (1 - κ)) fun θ _ ↦ Metric.ball_mem_nhds θ (sub_pos.2 hκ)
  refine ⟨S, fun θ hθ ↦ by simpa using hSs θ hθ, fun v hv ↦ ?_⟩
  obtain ⟨θ, hθS, hvθ⟩ := Set.mem_iUnion₂.1 (hcov (by simpa using hv))
  have hd : ‖v - θ‖ < 1 - κ := by simpa [dist_eq_norm] using hvθ
  exact ⟨θ, hθS, by linarith [one_sub_norm_sub_le_inner (by simpa using hSs θ hθS) v]⟩

end TauCeti
