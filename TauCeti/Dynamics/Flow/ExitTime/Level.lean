/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ExitTime
import scripts.DocRoles

set_option doc.verso true

/-!
# Exit times from a band of a function decreasing along a flow

Let $`\phi` be a flow of $`\mathbb{R}` on a topological space $`\alpha` and
$`g : \alpha \to \mathbb{R}` a continuous function which is antitone along every orbit, such as a
Morse function along the flow of an adapted pseudo-gradient. For $`a \le b` the *band*
$`g^{-1}[a, b]` is closed, and its trajectories can only leave it downwards, through the lower level
$`g^{-1}(a)`: an orbit starting in the band stays below $`b`. Suppose that the orbits through the
lower level strictly decrease below it, as the orbits of a pseudo-gradient through a regular level
do. This file describes the exit times $`\operatorname{exitTime}(\phi, g^{-1}[a, b])` from the band.

* *Exits are through the lower level.* A point of the band leaves it at once exactly when it lies on
  the lower level ({forward}`Flow.exitTime_preimage_Icc_eq_zero_iff`). The exit time is the time at
  which the orbit reaches the lower level ({forward}`Flow.exitTime_preimage_Icc_eq_ofReal_iff`), so
  at a finite exit time the orbit lies on $`g^{-1}(a)`
  ({forward}`Flow.apply_exitTime_preimage_Icc`). The exit time is infinite exactly when the orbit
  stays above $`a` forever ({forward}`Flow.exitTime_preimage_Icc_eq_top_iff`).
* *Continuity.* If the orbits through the upper level $`g^{-1}(b)` also strictly decrease, the orbit
  of a point of the band lies in the open band $`g^{-1}(a, b)` at every positive time before its
  exit ({forward}`Flow.apply_mem_preimage_Ioo_of_lt_exitTime`), and the exit time is continuous on
  the band as a map to $`[0, \infty]` ({forward}`Flow.continuousOn_exitTime_preimage_Icc`). Without
  the strict decrease at the upper level continuity can fail: a rest point on $`g^{-1}(b)` never
  leaves the band, while the points of the band near it may leave it in bounded time.
* *The stopped flow.* Hence the flow stopped at the exit from the band ({name}`Flow.stopAtExitMap`)
  is a continuous self-map of the band, homotopic to the identity relative to the lower level
  ({forward}`Flow.homotopicRel_stopAtExitMap_preimage_Icc`), which carries every point leaving the
  band by time $`t` to the lower level ({forward}`Flow.mapsTo_stopAtExit_preimage_Icc`).

These are the stopped forward trajectories of the relative Morse theory of a cobordism
$`(W; W_0, W_1)` cut out by $`f^{-1}[0, 1]`: the negative pseudo-gradient flow enters through
$`W_1`, and instead of assuming that the flow preserves $`W`, each trajectory is stopped at its
first exit through $`W_0`. The Morse-theoretic specialization is
{module -checked}`TauCeti.Geometry.Manifold.Morse.PseudoGradient.ExitTime`.

## Main results

* {forward}`Flow.exitTime_preimage_Icc_eq_zero_iff`: the points of exit time zero are those of the
  lower level.
* {forward}`Flow.exitTime_preimage_Icc_eq_ofReal_iff`, {forward}`Flow.apply_exitTime_preimage_Icc`:
  the exit time is the time of arrival at the lower level.
* {forward}`Flow.exitTime_preimage_Icc_eq_top_iff`: the orbits that never exit are those staying
  above the lower level.
* {forward}`Flow.continuousOn_exitTime_preimage_Icc`: the exit time is continuous on the band.
* {forward}`Flow.homotopicRel_stopAtExitMap_preimage_Icc`,
  {forward}`Flow.mapsTo_stopAtExit_preimage_Icc`: the stopped flow is a deformation of the band
  relative to the lower level, ending on it.

## References

* J. Milnor, _Lectures on the h-cobordism theorem_, Princeton University Press, 1965, §3
  (the flow of a gradient-like vector field on a cobordism).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α] {ϕ : Flow ℝ α} {g : α → ℝ} {a b : ℝ} {x : α}

/-- If {lean}`g` is antitone along the orbit of {lean}`x`, it is at most {lean}`g x` along the orbit
at every time $`s \ge 0`. -/
theorem apply_le_of_nonneg (hanti : Antitone fun t ↦ g (ϕ t x)) {s : ℝ} (hs : 0 ≤ s) :
    g (ϕ s x) ≤ g x :=
  (hanti hs).trans_eq (by simp only [map_zero_apply])

/-- An orbit starting in the band $`g^{-1}[a, b]`, along which {lean}`g` is antitone, lies in the
band during $`[0, t]` as long as it is at least {lean}`a` at time {lean}`t`. -/
theorem apply_mem_preimage_Icc (hanti : Antitone fun t ↦ g (ϕ t x))
    (hx : x ∈ g ⁻¹' Icc a b) {s t : ℝ} (hs : s ∈ Icc 0 t) (ht : a ≤ g (ϕ t x)) :
    ϕ s x ∈ g ⁻¹' Icc a b :=
  ⟨ht.trans (hanti hs.2), (apply_le_of_nonneg hanti hs.1).trans hx.2⟩

/-- An orbit strictly above {lean}`a` at time $`0` is strictly above {lean}`a` at some positive
time. -/
theorem exists_pos_lt_apply (hg : Continuous g) (h : a < g x) : ∃ δ > 0, a < g (ϕ δ x) := by
  have hc : Continuous fun t ↦ g (ϕ t x) := hg.comp (ϕ.continuous_eval_const x)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), a < g (ϕ t x) :=
    nhdsWithin_le_nhds <| (hc.tendsto 0).eventually (lt_mem_nhds (by rwa [map_zero_apply]))
  obtain ⟨δ, hδ, hδ'⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ', hδ⟩

/-- *The orbits that never exit.* A point of the band $`g^{-1}[a, b]` along whose orbit {lean}`g` is
antitone never leaves the band exactly when its orbit stays above {lean}`a` forever. -/
theorem exitTime_preimage_Icc_eq_top_iff (hanti : Antitone fun t ↦ g (ϕ t x))
    (hx : x ∈ g ⁻¹' Icc a b) :
    ϕ.exitTime (g ⁻¹' Icc a b) x = ∞ ↔ ∀ t, 0 ≤ t → a ≤ g (ϕ t x) := by
  rw [exitTime_eq_top_iff]
  exact ⟨fun h t ht ↦ (h t ht).1,
    fun h t ht ↦ apply_mem_preimage_Icc hanti hx ⟨ht, le_rfl⟩ (h t ht)⟩

/-- *No arrival at the lower level before the exit.* If the orbits through the level $`g^{-1}(a)`
strictly decrease below it, the orbit of a point is not on $`g^{-1}(a)` at a time $`s \ge 0` before
its exit time from the band $`g^{-1}[a, b]`: it would be below {lean}`a`, outside the band, right
after {lean}`s`. -/
theorem apply_ne_of_ofReal_lt_exitTime (ha : ∀ y, g y = a → ∀ t, 0 < t → g (ϕ t y) < a)
    {s : ℝ} (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < ϕ.exitTime (g ⁻¹' Icc a b) x) :
    g (ϕ s x) ≠ a := fun h ↦ by
  obtain ⟨r, -, hsr, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hsr' : s < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hsr).1
  have hmem := apply_mem_of_lt_exitTime (hs.trans hsr'.le) hr
  have := ha _ h (r - s) (sub_pos.2 hsr')
  rw [← map_add, sub_add_cancel] at this
  exact this.not_ge hmem.1

section LowerLevel

variable (hg : Continuous g) (hanti : ∀ y, Antitone fun t ↦ g (ϕ t y))
  (ha : ∀ y, g y = a → ∀ t, 0 < t → g (ϕ t y) < a)
include hg hanti ha

/-- *Exits are through the lower level.* If the orbits through the level $`g^{-1}(a)` strictly
decrease below it, a point of the band $`g^{-1}[a, b]` leaves the band at once exactly when it lies
on the lower level $`g^{-1}(a)`. -/
theorem exitTime_preimage_Icc_eq_zero_iff (hx : x ∈ g ⁻¹' Icc a b) :
    ϕ.exitTime (g ⁻¹' Icc a b) x = 0 ↔ g x = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ exitTime_eq_zero_of_eventually_notMem <|
    eventually_nhdsWithin_of_forall fun t ht hmem ↦ (ha x h t ht).not_ge hmem.1⟩
  -- a point strictly above `a` stays in the band for a positive time
  by_contra hne
  obtain ⟨δ, hδ, hδx⟩ := exists_pos_lt_apply (ϕ := ϕ) hg (lt_of_le_of_ne hx.1 (Ne.symm hne))
  have := ofReal_le_exitTime (ϕ := ϕ) (t := δ) fun s hs ↦
    apply_mem_preimage_Icc (hanti x) hx hs hδx.le
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  exact this.not_gt hδ

/-- *The exit time is the time of arrival at the lower level.* For a point of the band
$`g^{-1}[a, b]` and a time $`t \ge 0`, the exit time from the band is {lean}`t` exactly when the
orbit is on the lower level $`g^{-1}(a)` at time {lean}`t`. -/
theorem exitTime_preimage_Icc_eq_ofReal_iff (hx : x ∈ g ⁻¹' Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    ϕ.exitTime (g ⁻¹' Icc a b) x = ENNReal.ofReal t ↔ g (ϕ t x) = a := by
  have hP : IsClosed (g ⁻¹' Icc a b) := isClosed_Icc.preimage hg
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ <| ofReal_le_exitTime fun s hs ↦
    apply_mem_preimage_Icc (hanti x) hx hs h.ge⟩
  · -- at its exit time the orbit is at a point of the band of exit time zero
    have hfin : ϕ.exitTime (g ⁻¹' Icc a b) x ≠ ∞ := h ▸ ENNReal.ofReal_ne_top
    have hy := exitTime_flow_exitTime_eq_zero hfin
    rw [h, ENNReal.toReal_ofReal ht] at hy
    exact (exitTime_preimage_Icc_eq_zero_iff hg hanti ha
      (apply_mem_of_le_exitTime hP hx ht h.ge)).1 hy
  · by_contra! hlt
    exact apply_ne_of_ofReal_lt_exitTime ha ht hlt h

/-- *The exit is on the lower level.* At a finite exit time from the band $`g^{-1}[a, b]`, the orbit
of a point of the band lies on the lower level $`g^{-1}(a)`. -/
theorem apply_exitTime_preimage_Icc (hx : x ∈ g ⁻¹' Icc a b)
    (h : ϕ.exitTime (g ⁻¹' Icc a b) x ≠ ∞) :
    g (ϕ (ϕ.exitTime (g ⁻¹' Icc a b) x).toReal x) = a :=
  (exitTime_preimage_Icc_eq_ofReal_iff hg hanti ha hx ENNReal.toReal_nonneg).1
    (ENNReal.ofReal_toReal h).symm

/-- *The stopped flow ends on the lower level.* At time {lean}`t`, the flow stopped at the exit from
the band $`g^{-1}[a, b]` sends the points of the band leaving it by time {lean}`t` to the lower
level $`g^{-1}(a)`. -/
theorem mapsTo_stopAtExit_preimage_Icc (t : ℝ≥0) :
    MapsTo (ϕ.stopAtExit (g ⁻¹' Icc a b) t)
      {x ∈ g ⁻¹' Icc a b | ϕ.exitTime (g ⁻¹' Icc a b) x ≤ t} (g ⁻¹' {a}) := fun _ hx ↦ by
  obtain ⟨hy, hy0⟩ := mapsTo_stopAtExit_setOf_exitTime_le (isClosed_Icc.preimage hg) t hx
  exact (exitTime_preimage_Icc_eq_zero_iff hg hanti ha hy).1 hy0

end LowerLevel

section Continuity

variable (hg : Continuous g) (hanti : ∀ y, Antitone fun t ↦ g (ϕ t y))
  (ha : ∀ y, g y = a → ∀ t, 0 < t → g (ϕ t y) < a)
  (hb : ∀ y, g y = b → ∀ t, 0 < t → g (ϕ t y) < b)
include hanti ha hb

/-- *Trajectories cross the open band.* If the orbits through both levels $`g^{-1}(a)` and
$`g^{-1}(b)` strictly decrease, the orbit of a point of the band $`g^{-1}[a, b]` lies in the open
band $`g^{-1}(a, b)` at every positive time before its exit time. -/
theorem apply_mem_preimage_Ioo_of_lt_exitTime (hx : x ∈ g ⁻¹' Icc a b) {s : ℝ} (hs : 0 < s)
    (hlt : ENNReal.ofReal s < ϕ.exitTime (g ⁻¹' Icc a b) x) : ϕ s x ∈ g ⁻¹' Ioo a b := by
  refine ⟨lt_of_le_of_ne (apply_mem_of_lt_exitTime hs.le hlt).1
    (apply_ne_of_ofReal_lt_exitTime ha hs.le hlt).symm, ?_⟩
  rcases hx.2.lt_or_eq with hxb | hxb
  · exact (apply_le_of_nonneg (hanti x) hs.le).trans_lt hxb
  · exact hb x hxb s hs

include hg

/-- *Continuity of the exit time from a band.* If {lean}`g` is continuous and antitone along orbits,
and the orbits through both levels $`g^{-1}(a)` and $`g^{-1}(b)` strictly decrease, the exit time
from the band $`g^{-1}[a, b]` is continuous on the band as a map to $`[0, \infty]`. -/
theorem continuousOn_exitTime_preimage_Icc :
    ContinuousOn (ϕ.exitTime (g ⁻¹' Icc a b)) (g ⁻¹' Icc a b) := by
  refine continuousOn_exitTime (isClosed_Icc.preimage hg) (fun x hx h0 ↦ ?_)
    fun x hx s hs hlt ↦ interior_maximal (preimage_mono Ioo_subset_Icc_self)
      (isOpen_Ioo.preimage hg) (apply_mem_preimage_Ioo_of_lt_exitTime hanti ha hb hx hs hlt)
  -- a point of positive exit time is strictly above `a`, and so are, at a fixed small time, the
  -- orbits of the points near it, which then stay in the band until that time
  have hxa : a < g x :=
    lt_of_le_of_ne hx.1 fun h ↦ h0 ((exitTime_preimage_Icc_eq_zero_iff hg hanti ha hx).2 h.symm)
  obtain ⟨δ, hδ, hδx⟩ := exists_pos_lt_apply (ϕ := ϕ) hg hxa
  refine ⟨δ, hδ, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [((hg.comp (ϕ.continuous_toFun δ)).tendsto x).eventually (lt_mem_nhds hδx)]
    with y hy hyP s hs
  exact apply_mem_preimage_Icc (hanti y) hyP hs hy.le

/-- *The stopped flow is a deformation of the band relative to its lower level.* If {lean}`g` is
continuous and antitone along orbits, and the orbits through both levels $`g^{-1}(a)` and
$`g^{-1}(b)` strictly decrease, the flow stopped at the exit from the band $`g^{-1}[a, b]` is
homotopic to the identity of the band relative to the lower level $`g^{-1}(a)`. -/
theorem homotopicRel_stopAtExitMap_preimage_Icc (t : ℝ≥0) :
    (ContinuousMap.id (g ⁻¹' Icc a b)).HomotopicRel
      (ϕ.stopAtExitMap (isClosed_Icc.preimage hg)
        (continuousOn_exitTime_preimage_Icc hg hanti ha hb) t)
      {x | g x = a} :=
  homotopicRel_stopAtExitMap ϕ _ _ t (L := g ⁻¹' {a}) fun x hx ↦ by
    by_cases hxP : x ∈ g ⁻¹' Icc a b
    · exact (exitTime_preimage_Icc_eq_zero_iff hg hanti ha hxP).2 hx
    · exact exitTime_eq_zero_of_notMem hxP

end Continuity

end Flow
