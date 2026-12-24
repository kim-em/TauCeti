/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Dynamics.Flow.Basic
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Dynamics.Flow.OmegaLimit
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.Instances.ENNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Exit times of a flow from a closed set

Let $`\phi` be a flow of $`\mathbb{R}` on a topological space $`\alpha` and let $`P` be a subset of
$`\alpha`. The *exit time* of a point $`x` from $`P` ($`\operatorname{exitTime}(\phi, P, x)`) is the
supremum in $`[0, \infty]` of the times $`t \ge 0` such that the trajectory of $`x` stays in $`P`
during $`[0, t]`. It is $`0` outside $`P` and on the points of $`P` leaving it immediately, and
$`\infty` exactly on the points whose forward orbit stays in $`P`
({forward}`Flow.exitTime_eq_top_iff`). Flowing for a time $`s` up to the exit time lowers the exit
time by $`s` ({forward}`Flow.exitTime_flow_eq_sub`). When $`P` is closed, the trajectory of a point
of $`P` stays in $`P` up to and including its exit time ({forward}`Flow.le_exitTime_iff`).

These are the data of the index-pair arguments of Conley index theory. For $`t \ge 0` the sets

* $`N_t = \{x \in P \mid t \le \operatorname{exitTime}(x)\}` of points staying in $`P` for time
  $`t`,
* $`E_t = \{x \in P \mid \operatorname{exitTime}(x) \le t\}` of points leaving $`P` by time $`t`,
* $`S^+ = \{x \mid \operatorname{exitTime}(x) = \infty\}` of points whose forward orbit stays in
  $`P`

cover $`P` as $`P = N_t \cup E_t` with $`S^+ = \bigcap_t N_t`. The sets $`N_t` and $`S^+` are closed
({forward}`Flow.isClosed_setOf_le_exitTime`, {forward}`Flow.isClosed_setOf_exitTime_eq_top`), and so
is $`E_t` when the exit time is continuous on $`P` as a map to $`[0, \infty]`
({forward}`Flow.isClosed_setOf_exitTime_le`).

The exit time vanishes exactly when the trajectory leaves $`P` at times arbitrarily close to $`0`
({forward}`Flow.exitTime_eq_zero_iff_frequently`). For closed $`P` it is always upper semicontinuous
({forward}`Flow.upperSemicontinuous_exitTime`): a trajectory found outside $`P` at some time keeps
nearby trajectories outside $`P` at that time. So exit times tend to $`0` near a point leaving $`P`
immediately ({forward}`Flow.tendsto_exitTime_nhds_zero`). Lower semicontinuity is a genuine
condition: it fails, for instance, when a trajectory touches the boundary of $`P` from inside and
only leaves $`P` later, since nearby trajectories may leave at the touching time. It holds at a
point $`x` of $`P` ({forward}`Flow.lowerSemicontinuousWithinAt_exitTime`) when the trajectory of
$`x` lies in the interior of $`P` at every positive time before its exit and the points of $`P` near
$`x` all stay in $`P` during a common initial time interval. When this holds at every point of a
closed set $`P` of positive exit time, the exit time is continuous on $`P`
({forward}`Flow.continuousOn_exitTime`), which is the hypothesis of the deformation below. The file
{module -checked}`TauCeti.Dynamics.Flow.ExitTime.Deriv` verifies the common-initial-interval
condition, and immediate exit, by the signs of derivatives along the flow of functions describing
$`P`; the interior-trajectory condition must be proved separately.

The *flow stopped at the exit* ($`\operatorname{stopAtExit}(\phi, P, t)`) sends $`x` to its position
at time $`\min(t, \operatorname{exitTime}(x))`. It maps $`P` into $`P`, it fixes the points of exit
time zero, and it maps $`E_t` to points of $`P` of exit time zero
({forward}`Flow.mapsTo_stopAtExit_setOf_exitTime_le`). When the exit time is continuous on $`P`, it
is a continuous self-map of $`P` ({forward}`Flow.stopAtExitMap`) homotopic to the identity relative
to any set $`L` of points of exit time zero ({forward}`Flow.homotopicRel_stopAtExitMap`): flow each
point for the fraction $`u \in [0, 1]` of its stopped time. When $`L` is exactly the set of points
of $`P` of exit time zero, as for the exit set of the index pair $`(P, L)` in the Conley–Zehnder
argument, the stopped flow is therefore a self-map of the pair $`(P, L)` homotopic to the identity
relative to $`L` which carries $`E_t` into $`L`.

Finally the forward-trapped set $`S^+` is carried by the flow towards the maximal invariant subset
$`\operatorname{Inv}(P) = \{x \mid \forall t,\ \phi(t, x) \in P\}`, which is closed when $`P` is
({name}`Flow.isClosed_setOf_forall_apply_mem` in {module}`TauCeti.Dynamics.Flow.OmegaLimit`): when
$`P` is compact and $`\alpha` is Hausdorff, $`S^+` is eventually carried into every open
neighbourhood of $`\operatorname{Inv}(P)` ({forward}`Flow.eventually_mapsTo_setOf_exitTime_eq_top`),
by the attraction of sets eventually mapped into $`P`
({name}`Flow.eventually_mapsTo_of_isCompact_of_isOpen` in the same file). On the forward invariant
set $`S^+` ({forward}`Flow.isForwardInvariant_setOf_exitTime_eq_top`), each time-$`t` map with
$`t \ge 0` is homotopic to the identity ({name}`Flow.homotopic_id_restrict` in
{module}`TauCeti.Dynamics.Flow.Basic`).

Exit times are natural under semiconjugacies. If a map $`\pi : \beta \to \alpha` carries the
trajectories of a flow $`\psi` on $`\beta` to those of $`\phi`, then the exit time of $`x` from
$`\pi^{-1}(P)` under $`\psi` is the exit time of $`\pi x` from $`P` under $`\phi`
({forward}`Flow.exitTime_preimage`). When $`\pi` is a surjective local homeomorphism, such as the
projection of a space onto its quotient by a discrete group, continuity of the exit time therefore
descends from $`\pi^{-1}(P)` to $`P` ({forward}`Flow.continuousOn_exitTime_of_isLocalHomeomorph`);
this is how exit times of a flow on a quotient are computed from a lifted flow.

## Main definitions

* {forward}`Flow.exitTime`: the exit time from a set, with values in $`[0, \infty]`.
* {forward}`Flow.stopAtExit`: the flow stopped on leaving a set.
* {forward}`Flow.stopAtExitMap`: the stopped flow as a continuous self-map of a closed set, for a
  continuous exit time.

## Main results

* {forward}`Flow.le_exitTime_iff`: from a point of a closed set $`P`, the trajectory stays in $`P`
  during $`[0, t]` exactly when $`t` is at most the exit time.
* {forward}`Flow.exitTime_flow_eq_sub`: the exit time decreases at unit speed along the trajectory.
* {forward}`Flow.isClosed_setOf_le_exitTime`, {forward}`Flow.isClosed_setOf_exitTime_le`: the sets
  $`N_t` and $`E_t` are closed.
* {forward}`Flow.exitTime_eq_zero_iff_frequently`: the exit time vanishes exactly at immediate
  exits.
* {forward}`Flow.exitTime_preimage`: exit times are preserved by semiconjugacies of flows.
* {forward}`Flow.upperSemicontinuous_exitTime`: the exit time from a closed set is upper
  semicontinuous.
* {forward}`Flow.lowerSemicontinuousWithinAt_exitTime`, {forward}`Flow.continuousOn_exitTime`: lower
  semicontinuity at a point with an interior trajectory and a common initial interval in $`P` for
  its neighbours, and continuity on $`P` when this holds at every point of positive exit time.
* {forward}`Flow.homotopicRel_stopAtExitMap`: the stopped flow is homotopic to the identity relative
  to the points of exit time zero.
* {forward}`Flow.mapsTo_stopAtExit_setOf_exitTime_le`: the stopped flow at time $`t` sends the
  points leaving by time $`t` to points of exit time zero.
* {forward}`Flow.continuousOn_exitTime_of_isLocalHomeomorph`: continuity of the exit time descends
  along a local homeomorphism.
* {forward}`Flow.eventually_mapsTo_setOf_exitTime_eq_top`: for compact $`P`, the points whose
  forward orbit stays in $`P` eventually enter every open neighbourhood of the maximal invariant
  subset of $`P`.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Inventiones Mathematicae 73 (1983), 33–49 (the deformation of an index pair by
  the flow stopped at the exit, and the injectivity of restriction to the invariant set).
* D. Salamon, _Connected simple systems and the Conley index of isolated invariant sets_,
  Transactions of the American Mathematical Society 291 (1985), 1–41 (exit times of index pairs).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α]

section ExitTime

variable (ϕ : Flow ℝ α) (P : Set α)

/-- The *exit time* of {lean}`x` from {lean}`P`: the supremum in $`[0, \infty]` of the times
$`t \ge 0` such that the trajectory of {lean}`x` stays in {lean}`P` during $`[0, t]`. It is $`0` for
$`x \notin P`. -/
noncomputable def exitTime (x : α) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : ∀ s ∈ Icc (0 : ℝ) t, ϕ s x ∈ P), (t : ℝ≥0∞)

variable {ϕ P} {x : α}

/-- A time during which the trajectory stays in {lean}`P` is at most the exit time. -/
theorem le_exitTime {t : ℝ≥0} (h : ∀ s ∈ Icc (0 : ℝ) t, ϕ s x ∈ P) :
    (t : ℝ≥0∞) ≤ ϕ.exitTime P x :=
  le_iSup₂ (f := fun (t : ℝ≥0) (_ : ∀ s ∈ Icc (0 : ℝ) t, ϕ s x ∈ P) ↦ (t : ℝ≥0∞)) t h

/-- Before its exit time the trajectory lies in {lean}`P`. -/
theorem apply_mem_of_lt_exitTime {s : ℝ} (hs₀ : 0 ≤ s) (hs : ENNReal.ofReal s < ϕ.exitTime P x) :
    ϕ s x ∈ P := by
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 hs
  obtain ⟨hPt, hst⟩ := lt_iSup_iff.1 ht
  exact hPt s ⟨hs₀, ((ENNReal.ofReal_lt_coe_iff hs₀).1 hst).le⟩

/-- Outside {lean}`P` the exit time is zero. -/
theorem exitTime_eq_zero_of_notMem (hx : x ∉ P) : ϕ.exitTime P x = 0 := by
  refine ENNReal.iSup_eq_zero.2 fun t ↦ ENNReal.iSup_eq_zero.2 fun h ↦ absurd ?_ hx
  simpa using h 0 ⟨le_rfl, t.coe_nonneg⟩

/-- *Characterization of the exit time.* From a point of a closed set {lean}`P`, the trajectory
stays in {lean}`P` during $`[0, t]` exactly when {lean}`t` is at most the exit time: the supremum
defining the exit time is attained when it is finite. -/
theorem le_exitTime_iff (hP : IsClosed P) (hx : x ∈ P) {t : ℝ≥0} :
    (t : ℝ≥0∞) ≤ ϕ.exitTime P x ↔ ∀ s ∈ Icc (0 : ℝ) t, ϕ s x ∈ P := by
  refine ⟨fun h ↦ ?_, le_exitTime⟩
  -- the times at which the trajectory lies in `P` form a closed set containing `[0, t)` and `0`
  have hA : IsClosed {s : ℝ | ϕ s x ∈ P} :=
    hP.preimage (ϕ.continuous continuous_id continuous_const)
  have hIco : Ico (0 : ℝ) t ⊆ {s : ℝ | ϕ s x ∈ P} := fun s hs ↦
    apply_mem_of_lt_exitTime hs.1 (((ENNReal.ofReal_lt_coe_iff hs.1).2 hs.2).trans_le h)
  rcases eq_or_ne (t : ℝ) 0 with ht | ht
  · intro s hs
    obtain rfl : s = 0 := le_antisymm (ht ▸ hs.2) hs.1
    simpa using hx
  · exact (closure_Ico ht.symm).symm.subset.trans (hA.closure_subset_iff.2 hIco)

/-- From a point of a closed set {lean}`P`, the trajectory lies in {lean}`P` at every time
$`s \ge 0` up to and including the exit time. -/
theorem apply_mem_of_le_exitTime (hP : IsClosed P) (hx : x ∈ P) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : ENNReal.ofReal s ≤ ϕ.exitTime P x) : ϕ s x ∈ P :=
  (le_exitTime_iff hP hx).1 hs s ⟨hs₀, (Real.coe_toNNReal s hs₀).ge⟩

/-- The exit time is infinite exactly when the forward orbit stays in {lean}`P`. -/
theorem exitTime_eq_top_iff : ϕ.exitTime P x = ∞ ↔ ∀ s : ℝ, 0 ≤ s → ϕ s x ∈ P :=
  ⟨fun h _ hs ↦ apply_mem_of_lt_exitTime hs (h ▸ ENNReal.ofReal_lt_top),
    fun h ↦ ENNReal.eq_top_of_forall_nnreal_le fun _ ↦ le_exitTime fun s hs ↦ h s hs.1⟩

/-- *The exit time decreases at unit speed.* Flowing a point for a time {lean}`s` at most its exit
time lowers the exit time by {lean}`s`. -/
theorem exitTime_flow_eq_sub {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ ϕ.exitTime P x) :
    ϕ.exitTime P (ϕ s x) = ϕ.exitTime P x - s := by
  -- the trajectory of `ϕ s x` during `[0, r]` is that of `x` during `[s, s + r]`, and the
  -- trajectory of `x` lies in `P` during `[0, s)`
  refine le_antisymm (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_)
    (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_)
  · rw [ENNReal.le_sub_iff_add_le_left ENNReal.coe_ne_top hs, ← ENNReal.coe_add]
    refine le_exitTime fun q hq ↦ ?_
    rcases lt_or_ge q s with hqs | hsq
    · exact apply_mem_of_lt_exitTime hq.1 (((ENNReal.ofReal_lt_coe_iff hq.1).2 hqs).trans_le hs)
    · have hq' : q - s ≤ r := by push_cast at hq; linarith [hq.2]
      have :=
        apply_mem_of_lt_exitTime (sub_nonneg.2 hsq) ((ENNReal.ofReal_le_coe.2 hq').trans_lt hr)
      rwa [← map_add, sub_add_cancel] at this
  · refine le_exitTime fun q hq ↦ ?_
    rw [← map_add]
    refine apply_mem_of_lt_exitTime (add_nonneg hq.1 s.coe_nonneg)
      (lt_of_le_of_lt ?_ (lt_tsub_iff_left.1 hr))
    rw [← ENNReal.coe_add, ENNReal.ofReal_le_coe]
    push_cast
    linarith [hq.2]

/-- At a finite exit time, the trajectory reaches a point of exit time zero. -/
theorem exitTime_flow_exitTime_eq_zero (h : ϕ.exitTime P x ≠ ∞) :
    ϕ.exitTime P (ϕ (ϕ.exitTime P x).toReal x) = 0 := by
  rw [← ENNReal.coe_toNNReal_eq_toReal, exitTime_flow_eq_sub ENNReal.coe_toNNReal_le_self,
    ENNReal.coe_toNNReal h, tsub_self]

/-- The points of a closed set {lean}`P` staying in {lean}`P` for time {lean}`t` form a closed set.
-/
theorem isClosed_setOf_le_exitTime (hP : IsClosed P) (t : ℝ≥0) :
    IsClosed {x ∈ P | (t : ℝ≥0∞) ≤ ϕ.exitTime P x} := by
  have : {x ∈ P | (t : ℝ≥0∞) ≤ ϕ.exitTime P x} = ⋂ s ∈ Icc (0 : ℝ) t, ϕ s ⁻¹' P := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    refine ⟨fun h ↦ (le_exitTime_iff hP h.1).1 h.2, fun h ↦ ?_⟩
    have hx : x ∈ P := by simpa using h 0 ⟨le_rfl, t.coe_nonneg⟩
    exact ⟨hx, (le_exitTime_iff hP hx).2 h⟩
  rw [this]
  exact isClosed_biInter fun s _ ↦ hP.preimage (ϕ.continuous_toFun s)

/-- The points whose forward orbit stays in a closed set {lean}`P` form a closed set. -/
theorem isClosed_setOf_exitTime_eq_top (hP : IsClosed P) :
    IsClosed {x | ϕ.exitTime P x = ∞} := by
  have : {x | ϕ.exitTime P x = ∞} = ⋂ s ∈ Ici (0 : ℝ), ϕ s ⁻¹' P := by
    ext x
    simp [exitTime_eq_top_iff]
  rw [this]
  exact isClosed_biInter fun s _ ↦ hP.preimage (ϕ.continuous_toFun s)

/-- If the exit time is continuous on a closed set {lean}`P`, the points of {lean}`P` leaving it by
time {lean}`t` form a closed set. -/
theorem isClosed_setOf_exitTime_le (hP : IsClosed P) (hτ : ContinuousOn (ϕ.exitTime P) P)
    (t : ℝ≥0∞) : IsClosed {x ∈ P | ϕ.exitTime P x ≤ t} :=
  hτ.preimage_isClosed_of_isClosed hP isClosed_Iic

/-- The points whose forward orbit stays in {lean}`P` form a forward invariant set. -/
theorem isForwardInvariant_setOf_exitTime_eq_top :
    IsForwardInvariant ϕ {x | ϕ.exitTime P x = ∞} := fun t ht x hx ↦ by
  simp only [mem_ofPred_eq, exitTime_eq_top_iff] at hx ⊢
  intro s hs
  rw [← map_add]
  exact hx _ (add_nonneg hs ht)

end ExitTime

/-! ### Semicontinuity of the exit time -/

section Semicontinuity

variable {ϕ : Flow ℝ α} {P : Set α} {x : α}

/-- A time {lean}`t` during which the trajectory stays in {lean}`P` is at most the exit time; for
$`t < 0` there is no condition. -/
theorem ofReal_le_exitTime {t : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) t, ϕ s x ∈ P) :
    ENNReal.ofReal t ≤ ϕ.exitTime P x := by
  rcases lt_or_ge t 0 with ht | ht
  · simp [ENNReal.ofReal_of_nonpos ht.le]
  · exact le_exitTime fun s hs ↦ h s ⟨hs.1, hs.2.trans_eq (Real.coe_toNNReal t ht)⟩

/-- *Exit times under a semiconjugacy.* If {lean}`f` carries the trajectories of a flow {lean}`ψ` to
those of {lean}`ϕ`, the exit time of {lean}`y` from {lean}`f ⁻¹' P` under {lean}`ψ` is the exit time
of {lean}`f y` from {lean}`P` under {lean}`ϕ`. -/
theorem exitTime_preimage {β : Type*} [TopologicalSpace β] {ψ : Flow ℝ β} {f : β → α}
    (hf : ∀ t y, f (ψ t y) = ϕ t (f y)) (y : β) :
    ψ.exitTime (f ⁻¹' P) y = ϕ.exitTime P (f y) := by
  simp only [exitTime, mem_preimage, hf]

/-- A trajectory lying outside {lean}`P` at a time $`s \ge 0` leaves {lean}`P` by time {lean}`s`. -/
theorem exitTime_le_of_apply_notMem {s : ℝ} (hs : 0 ≤ s) (h : ϕ s x ∉ P) :
    ϕ.exitTime P x ≤ ENNReal.ofReal s :=
  not_lt.1 fun hlt ↦ h (apply_mem_of_lt_exitTime hs hlt)

/-- *Immediate exits.* The exit time of {lean}`x` from {lean}`P` is zero exactly when the trajectory
of {lean}`x` lies outside {lean}`P` at times $`s \ge 0` arbitrarily close to $`0`. -/
theorem exitTime_eq_zero_iff_frequently :
    ϕ.exitTime P x = 0 ↔ ∃ᶠ s in 𝓝[≥] (0 : ℝ), ϕ s x ∉ P := by
  refine ⟨fun h hP ↦ ?_, fun h ↦ ?_⟩
  · -- staying in `P` during `[0, b)` for some `b > 0` gives the exit time at least `b / 2`
    obtain ⟨b, hb, hbP⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hP
    have := ofReal_le_exitTime (ϕ := ϕ) (P := P) (x := x) (t := b / 2) fun s hs ↦
      not_not.1 (hbP ⟨hs.1, hs.2.trans_lt (half_lt_self hb)⟩)
    rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith [mem_Ioi.1 hb]
  · by_contra h0
    -- a positive exit time keeps the trajectory in `P` during an initial interval
    obtain ⟨b, -, hb0, hbx⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 h0)
    refine h ?_
    filter_upwards [Ico_mem_nhdsGE (ENNReal.ofReal_pos.1 hb0)] with s hs
    exact not_not.2 <| apply_mem_of_lt_exitTime hs.1
      (((ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.1 hb0)).2 hs.2).trans hbx)

/-- A trajectory lying outside {lean}`P` at all small times $`s > 0` leaves {lean}`P` at once. -/
theorem exitTime_eq_zero_of_eventually_notMem (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ϕ s x ∉ P) :
    ϕ.exitTime P x = 0 :=
  exitTime_eq_zero_iff_frequently.2
    (h.frequently.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))

/-- *Upper semicontinuity of the exit time.* The exit time from a closed set {lean}`P` is upper
semicontinuous: the trajectories of points near {lean}`x` leave {lean}`P` at most slightly later
than that of {lean}`x`. -/
theorem upperSemicontinuous_exitTime (hP : IsClosed P) : UpperSemicontinuous (ϕ.exitTime P) := by
  intro x r hr
  obtain ⟨s, -, hxs, hsr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  -- the trajectory of `x` lies outside `P` at some time `u ∈ [0, s]`
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ Icc (0 : ℝ) s, ϕ u x ∉ P := by
    by_contra! h
    exact (ofReal_le_exitTime h).not_gt hxs
  -- and so do the trajectories of the points near `x`
  filter_upwards [(ϕ.continuous_toFun u).continuousAt.preimage_mem_nhds
    (hP.isOpen_compl.mem_nhds hux)] with y hy
  exact (exitTime_le_of_apply_notMem hu.1 hy).trans_lt
    ((ENNReal.ofReal_le_ofReal hu.2).trans_lt hsr)

/-- Near a point of a closed set {lean}`P` leaving {lean}`P` immediately, the exit times tend to
$`0`. -/
theorem tendsto_exitTime_nhds_zero (hP : IsClosed P) (hx : ϕ.exitTime P x = 0) :
    Tendsto (ϕ.exitTime P) (𝓝 x) (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.2 fun ε hε ↦
    (upperSemicontinuousAt_iff.1 (upperSemicontinuous_exitTime hP x) ε (by rwa [hx])).mono
      fun _ h ↦ h.le

/-- *Lower semicontinuity of the exit time.* Let {lean}`x` be a point whose trajectory lies in the
interior of {lean}`P` at every time $`s > 0` before its exit time, and suppose that the points of
{lean}`P` near {lean}`x` all stay in {lean}`P` during a common time interval $`[0, \delta]`,
$`\delta > 0`. Then the exit time is lower semicontinuous at {lean}`x` within {lean}`P`: the
trajectories of the points of {lean}`P` near {lean}`x` stay in {lean}`P` at least almost as long as
that of {lean}`x`. -/
theorem lowerSemicontinuousWithinAt_exitTime
    (hin : ∃ δ > 0, ∀ᶠ y in 𝓝[P] x, ∀ s ∈ Icc (0 : ℝ) δ, ϕ s y ∈ P)
    (hint : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < ϕ.exitTime P x → ϕ s x ∈ interior P) :
    LowerSemicontinuousWithinAt (ϕ.exitTime P) P x := by
  intro r hr
  obtain ⟨δ, hδ, hδP⟩ := hin
  obtain ⟨b, -, hrb, hbx⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hb : 0 < b := ENNReal.ofReal_pos.1 (bot_le.trans_lt hrb)
  -- on the compact time interval `[min δ b, b]` the trajectory of `x` lies in the open interior
  -- of `P`, and so do the trajectories of the points near `x`
  have hK : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (min δ b) b, ϕ s y ∈ interior P :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦
      (ϕ.continuous continuous_snd continuous_fst).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (hint s ((lt_min hδ hb).trans_le hs.1)
          ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hbx)))
  -- before the time `min δ b` the points of `P` near `x` stay in `P` by hypothesis
  filter_upwards [hδP, nhdsWithin_le_nhds hK] with y hyδ hyK
  refine hrb.trans_le (ofReal_le_exitTime fun s hs ↦ ?_)
  rcases le_total s (min δ b) with hsδ | hsδ
  · exact hyδ s ⟨hs.1, hsδ.trans (min_le_left _ _)⟩
  · exact interior_subset (hyK s ⟨hsδ, hs.2⟩)

/-- *Continuity of the exit time.* Let {lean}`P` be closed. Suppose that the trajectory of every
point of {lean}`P` lies in the interior of {lean}`P` at every time $`s > 0` before its exit time,
and that every point {lean}`x` of {lean}`P` of positive exit time has a common time interval
$`[0, \delta]`, $`\delta > 0`, during which the points of {lean}`P` near {lean}`x` stay in
{lean}`P`. Then the exit time is continuous on {lean}`P` as a map to $`[0, \infty]`. -/
theorem continuousOn_exitTime (hP : IsClosed P)
    (hin : ∀ x ∈ P, ϕ.exitTime P x ≠ 0 →
      ∃ δ > 0, ∀ᶠ y in 𝓝[P] x, ∀ s ∈ Icc (0 : ℝ) δ, ϕ s y ∈ P)
    (hint : ∀ x ∈ P, ∀ s : ℝ, 0 < s → ENNReal.ofReal s < ϕ.exitTime P x → ϕ s x ∈ interior P) :
    ContinuousOn (ϕ.exitTime P) P := by
  refine continuousOn_iff_lower_upperSemicontinuousOn.2
    ⟨fun x hx ↦ ?_, (upperSemicontinuous_exitTime hP).semicontinuousOn P⟩
  rcases eq_or_ne (ϕ.exitTime P x) 0 with h | h
  · intro r hr
    exact absurd (h ▸ hr) (ENNReal.not_lt_zero)
  · exact lowerSemicontinuousWithinAt_exitTime (hin x hx h) (hint x hx)

end Semicontinuity

section StopAtExit

variable (ϕ : Flow ℝ α) (P : Set α)

/-- The *flow stopped at the exit* from {lean}`P`: the position of {lean}`x` at time
$`\min(t, \operatorname{exitTime}(x))`. Points of {lean}`P` flow for time {lean}`t`, or until they
leave {lean}`P` if that happens first. -/
noncomputable def stopAtExit (t : ℝ≥0) (x : α) : α :=
  ϕ (ENNReal.truncateToReal t (ϕ.exitTime P x)) x

variable {ϕ P} {x : α} {t : ℝ≥0}

/-- The stopped flow runs for the time $`\min(t, \operatorname{exitTime}(x))`. -/
theorem stopAtExit_eq : ϕ.stopAtExit P t x = ϕ (min (t : ℝ≥0∞) (ϕ.exitTime P x)).toReal x := by
  rw [stopAtExit, ENNReal.truncateToReal]

/-- Stopping the flow at time $`0` does nothing. -/
@[simp]
theorem stopAtExit_zero : ϕ.stopAtExit P 0 x = x := by
  simp [stopAtExit_eq]

/-- The stopped flow fixes the points of exit time zero. -/
theorem stopAtExit_of_exitTime_eq_zero (h : ϕ.exitTime P x = 0) : ϕ.stopAtExit P t x = x := by
  simp [stopAtExit_eq, h]

/-- For times at most the exit time, the stopped flow is the flow. -/
theorem stopAtExit_of_le_exitTime (h : (t : ℝ≥0∞) ≤ ϕ.exitTime P x) :
    ϕ.stopAtExit P t x = ϕ t x := by
  simp [stopAtExit_eq, min_eq_left h]

/-- For times at least the exit time, the stopped flow is the flow at the exit time. -/
theorem stopAtExit_of_exitTime_le (h : ϕ.exitTime P x ≤ t) :
    ϕ.stopAtExit P t x = ϕ (ϕ.exitTime P x).toReal x := by
  rw [stopAtExit, ENNReal.truncateToReal_eq_toReal ENNReal.coe_ne_top h]

/-- The stopped flow maps a closed set {lean}`P` into itself. -/
theorem mapsTo_stopAtExit (hP : IsClosed P) (t : ℝ≥0) : MapsTo (ϕ.stopAtExit P t) P P :=
  fun _ hx ↦ apply_mem_of_le_exitTime hP hx ENNReal.truncateToReal_nonneg
    (ENNReal.ofReal_truncateToReal_le _ _)

/-- *The stopped flow ends at the exit.* At time {lean}`t`, the stopped flow sends the points of a
closed set {lean}`P` which leave {lean}`P` by time {lean}`t` to points of {lean}`P` of exit time
zero. -/
theorem mapsTo_stopAtExit_setOf_exitTime_le (hP : IsClosed P) (t : ℝ≥0) :
    MapsTo (ϕ.stopAtExit P t) {x ∈ P | ϕ.exitTime P x ≤ t} {x ∈ P | ϕ.exitTime P x = 0} :=
  fun x hx ↦ ⟨mapsTo_stopAtExit hP t hx.1, by
    rw [stopAtExit_of_exitTime_le hx.2]
    exact exitTime_flow_exitTime_eq_zero (ne_top_of_le_ne_top ENNReal.coe_ne_top hx.2)⟩

/-- If the exit time is continuous on {lean}`P`, so is the stopped flow. -/
theorem continuousOn_stopAtExit (hτ : ContinuousOn (ϕ.exitTime P) P) (t : ℝ≥0) :
    ContinuousOn (ϕ.stopAtExit P t) P :=
  ϕ.cont'.comp_continuousOn
    (((ENNReal.continuous_truncateToReal ENNReal.coe_ne_top).comp_continuousOn hτ).prodMk
      continuousOn_id)

variable (ϕ)

/-- The flow stopped at the exit from a closed set {lean}`P` as a continuous self-map of {lean}`P`,
for an exit time continuous on {lean}`P`. -/
noncomputable def stopAtExitMap (hP : IsClosed P) (hτ : ContinuousOn (ϕ.exitTime P) P)
    (t : ℝ≥0) : C(P, P) where
  toFun x := ⟨ϕ.stopAtExit P t x, mapsTo_stopAtExit hP t x.property⟩
  continuous_toFun :=
    ((continuousOn_iff_continuous_domRestrict.1 (continuousOn_stopAtExit hτ t))).subtype_mk _

@[simp]
theorem coe_stopAtExitMap_apply (hP : IsClosed P) (hτ : ContinuousOn (ϕ.exitTime P) P)
    (t : ℝ≥0) (x : P) : (ϕ.stopAtExitMap hP hτ t x : α) = ϕ.stopAtExit P t x :=
  (rfl)

/-- *The stopped flow is a deformation of {lean}`P`.* For an exit time continuous on a closed set
{lean}`P`, the stopped flow is homotopic to the identity of {lean}`P` relative to any set {lean}`L`
of points of exit time zero, through the maps flowing each point for the fraction $`u \in [0, 1]` of
its stopped time. -/
theorem homotopicRel_stopAtExitMap (hP : IsClosed P) (hτ : ContinuousOn (ϕ.exitTime P) P)
    (t : ℝ≥0) {L : Set α} (hL : ∀ x ∈ L, ϕ.exitTime P x = 0) :
    (ContinuousMap.id P).HomotopicRel (ϕ.stopAtExitMap hP hτ t) {x : P | (x : α) ∈ L} := by
  -- the stopped time of a point of `P`, a continuous function on `P` with values in `[0, t]`
  set T : P → ℝ := fun x ↦ ENNReal.truncateToReal t (ϕ.exitTime P x) with hT
  have hTc : Continuous T :=
    (ENNReal.continuous_truncateToReal ENNReal.coe_ne_top).comp hτ.domRestrict
  have hmem (u : unitInterval) (x : P) : ϕ (u * T x) x ∈ P := by
    refine apply_mem_of_le_exitTime hP x.property
      (mul_nonneg u.property.1 ENNReal.truncateToReal_nonneg) ?_
    calc ENNReal.ofReal (u * T x) ≤ ENNReal.ofReal (T x) := ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left ENNReal.truncateToReal_nonneg u.property.2)
      _ ≤ ϕ.exitTime P x := ENNReal.ofReal_truncateToReal_le _ _
  refine ⟨{ toFun := fun p ↦ ⟨ϕ (p.1 * T p.2) p.2, hmem p.1 p.2⟩
            continuous_toFun := (ϕ.continuous
              ((continuous_subtypeVal.comp continuous_fst).mul (hTc.comp continuous_snd))
              (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
            map_zero_left := fun x ↦ by ext; simp
            map_one_left := fun x ↦ by ext; simp [hT, stopAtExit]
            prop' := fun u x hx ↦ by
              ext
              simp [hT, ENNReal.truncateToReal_eq_toReal ENNReal.coe_ne_top, hL x hx] }⟩

end StopAtExit

section Limit

variable {ϕ : Flow ℝ α} {P : Set α}

/-- If {lean}`P` is compact in a Hausdorff space, the points whose forward orbit stays in {lean}`P`
are eventually carried by the flow into every open neighbourhood of the maximal invariant subset of
{lean}`P`. -/
theorem eventually_mapsTo_setOf_exitTime_eq_top [T2Space α] (hP : IsCompact P) {U : Set α}
    (hU : IsOpen U) (hPU : {x | ∀ t, ϕ t x ∈ P} ⊆ U) :
    ∀ᶠ t in atTop, MapsTo (ϕ t) {x | ϕ.exitTime P x = ∞} U :=
  eventually_mapsTo_of_isCompact_of_isOpen
    (fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id) hP
    (eventually_ge_atTop 0 |>.mono fun _ ht _ hx ↦ exitTime_eq_top_iff.1 hx _ ht) hU hPU

end Limit

/-! ### Semiconjugate flows -/

section Semiconj

variable {β : Type*} [TopologicalSpace β] {ϕ : Flow ℝ α} {ψ : Flow ℝ β} {π : β → α} {P : Set α}

/-- *Continuity of the exit time descends along a local homeomorphism.* Let a local homeomorphism
{lean}`π` carry the trajectories of {lean}`ψ` to those of {lean}`ϕ`, and let {lean}`P` lie in the
range of {lean}`π`. If the exit time from $`\pi^{-1}(P)` under {lean}`ψ` is continuous on
$`\pi^{-1}(P)`, then the exit time from {lean}`P` under {lean}`ϕ` is continuous on {lean}`P`: near
each point of {lean}`P` it is the lifted exit time composed with a local inverse of {lean}`π`
({name}`IsLocalHomeomorph.continuousOn_of_comp`). -/
theorem continuousOn_exitTime_of_isLocalHomeomorph (hπ : IsLocalHomeomorph π)
    (h : ∀ t x, π (ψ t x) = ϕ t (π x)) (hP : P ⊆ range π)
    (hc : ContinuousOn (ψ.exitTime (π ⁻¹' P)) (π ⁻¹' P)) : ContinuousOn (ϕ.exitTime P) P :=
  hπ.continuousOn_of_comp hP <| hc.congr fun x _ ↦ (exitTime_preimage h x).symm

end Semiconj

end Flow
