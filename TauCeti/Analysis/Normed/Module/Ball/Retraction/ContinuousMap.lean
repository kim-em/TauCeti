/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The radial retraction of a continuous function

For a continuous function $`f : C(K, E)` into a real seminormed space and a height $`r \ge 0`,
{forward}`ContinuousMap.radialRetraction` applied to $`r` and $`f` is the continuous function
$`x \mapsto R_r(f(x))` obtained by applying the radial retraction {name}`TauCeti.radialRetraction`
at height $`r` pointwise. It truncates the modulus of $`f` at $`r`: where $`f` has positive seminorm
its direction is kept, and values of seminorm zero are sent to zero. Its values have norm at most
$`r`. It fixes every function bounded by $`r`: exactly for a normed target, and up to seminorm zero
(as an inseparable point) for a seminormed one. The difference of the retractions at two heights
$`s \le r` is the layer of $`f` between these heights: it has norm at most $`r - s` and vanishes
where $`\|f\| \le s`. On a compact space these bounds hold for the supremum norm. Cutting a function
into such layers is how estimates for operators on $`C(K, E)` are compared with Lorentz-type
estimates.

## Main declarations

* {forward}`ContinuousMap.radialRetraction`: the pointwise radial retraction of a continuous
  function.
* {forward}`ContinuousMap.eNorm_radialRetraction_le`: its supremum norm is at most the height.
* {forward}`ContinuousMap.inseparable_radialRetraction_of_forall_norm_le`,
  {forward}`ContinuousMap.inseparable_radialRetraction_of_norm_le`: for a seminormed target, it
  fixes functions bounded by the height up to seminorm zero.
* {forward}`ContinuousMap.radialRetraction_of_forall_norm_le`,
  {forward}`ContinuousMap.radialRetraction_of_norm_le`: for a normed target, it fixes functions
  bounded by the height.
* {forward}`ContinuousMap.eNorm_radialRetraction_sub_radialRetraction_apply_le`,
  {forward}`ContinuousMap.eNorm_radialRetraction_sub_radialRetraction_le`: the pointwise and
  supremum norm bounds on a layer.
-/

public section

open Set
open scoped ENNReal NNReal

namespace ContinuousMap

variable {K E : Type*} [TopologicalSpace K] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *radial retraction* of $`f : C(K, E)` at height {lean}`r`: the continuous function
{lean}`fun x ↦ TauCeti.radialRetraction r (f x)`, which truncates the modulus of {lean}`f` at
{lean}`r`. Where {lean}`f` has positive seminorm it keeps the direction of {lean}`f`; values of
seminorm zero are sent to zero. -/
noncomputable def radialRetraction (r : ℝ≥0) (f : C(K, E)) : C(K, E) :=
  ⟨fun x ↦ TauCeti.radialRetraction (r : ℝ) (f x),
    continuous_const.radialRetraction (fun _ ↦ .inr (NNReal.coe_nonneg r)) f.continuous⟩

@[simp]
theorem radialRetraction_apply (r : ℝ≥0) (f : C(K, E)) (x : K) :
    radialRetraction r f x = TauCeti.radialRetraction (r : ℝ) (f x) := (rfl)

/-- The radial retraction at height zero sends every continuous function to zero. -/
@[simp]
theorem radialRetraction_zero (f : C(K, E)) : radialRetraction 0 f = 0 := by
  ext x
  simp

/-- The layer of {lean}`f` between the heights $`s \le r` has norm at most $`r - s` at each point,
and vanishes where $`\|f\| \le s`. -/
theorem eNorm_radialRetraction_sub_radialRetraction_apply_le (f : C(K, E)) {s r : ℝ≥0}
    (hsr : s ≤ r) (x : K) :
    ‖(radialRetraction r f - radialRetraction s f) x‖ₑ ≤
      {x | (s : ℝ≥0∞) < ‖f x‖ₑ}.indicator (fun _ ↦ ((r - s : ℝ≥0) : ℝ≥0∞)) x := by
  simpa only [sub_apply, radialRetraction_apply, indicator_apply, mem_ofPred_eq] using
    TauCeti.enorm_radialRetraction_sub_radialRetraction_le hsr (f x)

/-- The radial retraction at height {lean}`r` fixes, up to seminorm zero, every continuous function
whose values have norm at most {lean}`r`. -/
theorem inseparable_radialRetraction_of_forall_norm_le {r : ℝ≥0} {f : C(K, E)}
    (h : ∀ x, ‖f x‖ ≤ r) : Inseparable (radialRetraction r f) f := by
  have hx (x : K) : Inseparable (radialRetraction r f x) (f x) := by
    rw [Metric.inseparable_iff, dist_eq_norm, radialRetraction_apply, norm_sub_rev,
      TauCeti.norm_sub_radialRetraction (NNReal.coe_nonneg r)]
    exact max_eq_right (sub_nonpos.2 (h x))
  exact inseparable_coe.1 (inseparable_pi.2 hx)

/-- The radial retraction at height {lean}`r` fixes every continuous function with values of norm at
most {lean}`r` in a normed space. -/
theorem radialRetraction_of_forall_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ≥0} {f : C(K, F)} (h : ∀ x, ‖f x‖ ≤ r) : radialRetraction r f = f :=
  (inseparable_radialRetraction_of_forall_norm_le h).eq

variable [CompactSpace K]

/-- The radial retraction of $`f : C(K, E)` at height {lean}`r` has supremum norm at most {lean}`r`.
-/
theorem eNorm_radialRetraction_le (r : ℝ≥0) (f : C(K, E)) : ‖radialRetraction r f‖ₑ ≤ r := by
  rw [eNorm_eq_iSup_eNorm]
  refine iSup_le fun x ↦ ?_
  rw [radialRetraction_apply, TauCeti.enorm_radialRetraction (NNReal.coe_nonneg r),
    ENNReal.ofReal_coe_nnreal]
  exact min_le_right _ _

/-- The layer of $`f : C(K, E)` between the heights $`s \le r` has supremum norm at most $`r - s`.
-/
theorem eNorm_radialRetraction_sub_radialRetraction_le (f : C(K, E)) {s r : ℝ≥0}
    (hsr : s ≤ r) : ‖radialRetraction r f - radialRetraction s f‖ₑ ≤ ((r - s : ℝ≥0) : ℝ≥0∞) := by
  rw [eNorm_eq_iSup_eNorm]
  refine iSup_le fun x ↦ ?_
  rw [sub_apply, radialRetraction_apply, radialRetraction_apply]
  refine (TauCeti.enorm_radialRetraction_sub_radialRetraction_le hsr (f x)).trans ?_
  split_ifs <;> simp

/-- The radial retraction at height {lean}`r` fixes, up to seminorm zero, every continuous function
of supremum norm at most {lean}`r`. -/
theorem inseparable_radialRetraction_of_norm_le {r : ℝ≥0} {f : C(K, E)} (h : ‖f‖ ≤ r) :
    Inseparable (radialRetraction r f) f :=
  inseparable_radialRetraction_of_forall_norm_le fun x ↦ (f.norm_coe_le_norm x).trans h

/-- The radial retraction at height {lean}`r` fixes every continuous function of supremum norm at
most {lean}`r` with values in a normed space. -/
@[simp]
theorem radialRetraction_of_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ≥0} {f : C(K, F)} (h : ‖f‖ ≤ r) : radialRetraction r f = f :=
  (inseparable_radialRetraction_of_norm_le h).eq

end ContinuousMap
