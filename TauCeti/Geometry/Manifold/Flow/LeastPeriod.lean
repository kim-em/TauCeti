/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Least periods and images of closed orbits of a maximal flow

Let $`v` be a $`C^1` vector field on a Hausdorff boundaryless manifold, with maximal flow
$`\operatorname{flowOf}(v)`. A point $`p` returning to itself at a nonzero time has a trajectory
defined for all time and periodic ({name}`TauCeti.mem_flowDomain_of_flowOf_eq_of_ne_zero`,
{name}`TauCeti.periodic_flowOf_of_flowOf_eq`). This file collects the facts about such closed orbits
that treat the orbit as a whole rather than one of its points.

* *Least periods.* A point of nonzero velocity returning to itself at a time $`T > 0` has a least
  period $`T_0 \in (0, T]` ({name}`TauCeti.exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne`).
  The return times are bounded away from $`0` near a point of nonzero velocity
  ({name}`TauCeti.exists_pos_period_le_nhds_flowOf`), and they form a closed set. Its returns are
  then the multiples of $`T_0` ({name}`TauCeti.exists_natCast_mul_eq_of_flowOf_eq`). A zero of $`v`
  returns at every time and has no least period.
* *Returns along an orbit.* Flowing a point $`\operatorname{flowOf}(v, s, p)` of the orbit for time
  $`t` gives $`\operatorname{flowOf}(v, s + t, p)`
  ({forward}`TauCeti.flowOf_flowOf_eq_flowOf_add_of_flowOf_eq`), with no domain hypothesis. So a
  point of the orbit returns to itself at exactly the times at which $`p` does: one direction is
  {name}`TauCeti.flowOf_flowOf_of_flowOf_eq`, and the other is
  {forward}`TauCeti.flowOf_eq_self_of_flowOf_flowOf_eq`.
* *The orbit.* The trajectory of $`p` is continuous
  ({forward}`TauCeti.continuous_flowOf_of_flowOf_eq`) and periodic, so the orbit is the compact
  image of one period. The trajectories of two points of the same closed orbit have the same image
  ({forward}`TauCeti.range_flowOf_eq_of_flowOf_eq`), so distinct closed orbits are disjoint.

## Main results

* {forward}`TauCeti.flowOf_eq_self_of_flowOf_flowOf_eq`: the returns of a point of the orbit are
  returns of $`p`.
* {forward}`TauCeti.flowOf_flowOf_eq_flowOf_add_of_flowOf_eq`: the flow along a closed orbit is
  additive.
* {forward}`TauCeti.continuous_flowOf_of_flowOf_eq`: the trajectory of a closed orbit is continuous.
* {forward}`TauCeti.range_flowOf_eq_of_flowOf_eq`: points of one closed orbit have trajectories with
  the same image.
-/

public section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M] [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}
  {T s t : ℝ} {p x z : M}

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
include hv

/-- *The flow along a closed orbit is additive.* If {lean}`p` returns to itself at a nonzero time,
flowing the point {lean}`flowOf v s p` of its trajectory for time {lean}`t` gives
{lean}`flowOf v (s + t) p`, for all times {lean}`s` and {lean}`t`. -/
theorem flowOf_flowOf_eq_flowOf_add_of_flowOf_eq (hP : (T, p) ∈ flowDomain v)
    (hp : flowOf v T p = p) (hT : T ≠ 0) (s t : ℝ) :
    flowOf v t (flowOf v s p) = flowOf v (s + t) p := by
  have hdom := mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT
  exact (flowOf_add hv (hdom s) ((mem_flowDomain_flowOf_iff hv (hdom s)).2 (hdom _))).2

/-- *The trajectory of a closed orbit is continuous.* If {lean}`p` returns to itself at a nonzero
time, its trajectory {lean}`fun t ↦ flowOf v t p` is continuous on all of $`\mathbb{R}`. -/
theorem continuous_flowOf_of_flowOf_eq (hP : (T, p) ∈ flowDomain v)
    (hp : flowOf v T p = p) (hT : T ≠ 0) : Continuous fun t ↦ flowOf v t p :=
  continuousOn_univ.1 ((isMIntegralCurveOn_flowOf hv p).continuousOn.mono fun t _ ↦
    mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT t)

/-- *The returns of a point of an orbit are returns of the orbit.* If {lean}`p` returns to itself at
a nonzero time, every return of a point {lean}`flowOf v s p` of its trajectory to itself at time
{lean}`t` is a return of {lean}`p` at time {lean}`t`. -/
theorem flowOf_eq_self_of_flowOf_flowOf_eq (hP : (T, p) ∈ flowDomain v) (hp : flowOf v T p = p)
    (hT : T ≠ 0) (h : flowOf v t (flowOf v s p) = flowOf v s p) : flowOf v t p = p := by
  have h₂ := flowOf_flowOf_eq_flowOf_add_of_flowOf_eq hv hP hp hT (s + t) (-s)
  rw [show s + t + -s = t by ring] at h₂
  rw [← h₂, ← flowOf_flowOf_eq_flowOf_add_of_flowOf_eq hv hP hp hT s t, h,
    flowOf_neg_flowOf hv (mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT s)]

/-- *Points of one closed orbit have the same trajectory image.* If {lean}`x` returns to itself at a
nonzero time and {lean}`z` lies on its trajectory, the trajectories of {lean}`z` and of {lean}`x`
have the same image. -/
theorem range_flowOf_eq_of_flowOf_eq (hP : (T, x) ∈ flowDomain v) (hx : flowOf v T x = x)
    (hT : T ≠ 0) (hz : flowOf v s x = z) :
    (range fun r ↦ flowOf v r z) = range fun r ↦ flowOf v r x := by
  have h (r : ℝ) : flowOf v r z = flowOf v (s + r) x := by
    rw [← hz]
    exact flowOf_flowOf_eq_flowOf_add_of_flowOf_eq hv hP hx hT s r
  ext w
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨s + r, (h r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r - s, by beta_reduce; rw [h, add_sub_cancel]⟩

end TauCeti
