/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.NegCosCoordinates
public import TauCeti.Dynamics.TwistMap.OpenStrip.Deck
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import scripts.DocRoles

set_option doc.verso true

/-!
# The billiard lift in the coordinates $`(s, v)`, $`v = \cos \delta`, is a negative twist map

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}`, of class $`C^k`, with billiard lift
$`F(s, \delta) = (s_1, \delta_1)` ({name}`TauCeti.ConvexTable.billiardLift`). The tangential
component $`v = \cos \delta` of the outgoing velocity is a strictly _decreasing_ change of
coordinates from $`(0, \pi)` onto $`(-1, 1)` ({name}`Real.cosPartialHomeomorph`), and in the
coordinates $`(s, v)` the lift reads $`(s, v) \mapsto (s_1, \cos \delta_1)` with
$`(s_1, \delta_1) = F(s, \operatorname{arccos}(v))`
({forward}`TauCeti.ConvexTable.billiardLiftCos`). Since the change of height reverses the order of
the heights, the lift twists negatively in these coordinates (Katok–Hasselblatt, Section 9.2):

* the exit parameter $`s_1` is strictly decreasing in $`v` on every vertical
  ({forward}`TauCeti.ConvexTable.strictAntiOn_billiardLiftCos_fst`), with derivative
  $`\partial s_1/\partial v = -(\partial s_1/\partial\delta)/\sqrt{1 - v^2} < 0`
  ({forward}`TauCeti.ConvexTable.hasDerivAt_billiardLiftCos_fst`,
  {forward}`TauCeti.ConvexTable.deriv_billiardLiftCos_fst_neg`);
* as for the closed strip
  ({name (scope := "TauCeti.Dynamics.TwistMap.TwistLift")}`TauCeti.isTwistLift_symm_iff`), the
  negative twist is described through the inverse: by time reversal the inverse of the lift in the
  coordinates $`(s, v)` is the lift in the coordinates $`(s, y)`, $`y = -\cos \delta`, followed by
  the deck translation $`(s, y) \mapsto (s - \mathcal{l}, y)`
  ({forward}`TauCeti.ConvexTable.billiardLiftCos_symm_eqOnSource`). Hence the inverse is a positive
  twist lift of the open strip $`\mathbb{R} \times (-1, 1)` for every table
  ({forward}`TauCeti.ConvexTable.isOpenStripTwistLift_billiardLiftCos_symm`) and a monotone twist
  map for $`k \ge 2` ({forward}`TauCeti.ConvexTable.isMonotoneTwistMap_billiardLiftCos_symm`).

For the next-collision map of a strictly convex table on the closed strip
$`\mathbb{R} \times [-1, 1]` in the coordinates $`(s, v)` this is
{name (scope := "TauCeti.Dynamics.Billiard.TwistLift")}`TauCeti.StrictConvexBilliardTable.isTwistLift_closedNextCollisionHomeomorph_symm`.

## References

* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- The billiard lift in the coordinates $`(s, v)`, $`v = \cos \delta`: the conjugate of the lift on
the open strip ({name}`TauCeti.ConvexTable.billiardLiftPartialDiffeomorph`, for an admissible
smoothness {lean}`n`) by $`(s, \delta) \mapsto (s, \cos \delta)`. -/
def billiardLiftCos {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  openStripFiberConj Real.cosPartialHomeomorph
    (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph

/-- In the coordinates $`(s, v)` the billiard lift is $`(s, v) \mapsto (s_1, \cos \delta_1)` with
$`(s_1, \delta_1) = F(s, \operatorname{arccos}(v))`. -/
@[simp]
theorem billiardLiftCos_apply {n : WithTop ℕ∞} (hn : n + 1 ≤ k) (p : ℝ × ℝ) :
    T.billiardLiftCos hn p =
      ((T.billiardLift (p.1, Real.arccos p.2)).1,
        Real.cos (T.billiardLift (p.1, Real.arccos p.2)).2) := by
  rw [billiardLiftCos, openStripFiberConj_apply,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_billiardLiftPartialDiffeomorph,
    Real.cosPartialHomeomorph_symm_apply, Real.cosPartialHomeomorph_apply]

/-- In the coordinates $`(s, v)` the inverse of the billiard lift is, by time reversal,
$`(s_1, v_1) \mapsto (s - \mathcal{l}, -\cos \delta)` with
$`(s, \delta) = F(s_1, \operatorname{arccos}(-v_1))`. -/
@[simp]
theorem billiardLiftCos_symm_apply {n : WithTop ℕ∞} (hn : n + 1 ≤ k) (p : ℝ × ℝ) :
    (T.billiardLiftCos hn).symm p =
      ((T.billiardLift (p.1, Real.arccos (-p.2))).1 - ℓ,
        -Real.cos (T.billiardLift (p.1, Real.arccos (-p.2))).2) := by
  -- The inverse of the open partial homeomorphism underlying a `PartialDiffeomorph` is, by
  -- definition, the inverse of its partial equivalence, which
  -- `billiardLiftPartialDiffeomorph_symm_apply` computes.
  have h (q : ℝ × ℝ) :
      (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph.symm q = T.billiardLiftInv q :=
    T.billiardLiftPartialDiffeomorph_symm_apply hn q
  rw [billiardLiftCos, openStripFiberConj_symm, openStripFiberConj_apply, h, billiardLiftInv_def,
    Real.cosPartialHomeomorph_symm_apply, Real.cosPartialHomeomorph_apply]
  simp only [Real.cos_pi_sub, ← Real.arccos_neg]

/-- In the coordinates $`(s, v)` the billiard lift is defined on the open strip
$`\mathbb{R} \times (-1, 1)`. -/
@[simp]
theorem billiardLiftCos_source {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftCos hn).source = univ ×ˢ Ioo (-1) 1 := by
  have hs := T.billiardLiftPartialDiffeomorph_source hn
  have ht := T.billiardLiftPartialDiffeomorph_target hn
  exact openStripFiberConj_source (φ := Real.cosPartialHomeomorph)
    (F := (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph) hs ht

/-- In the coordinates $`(s, v)` the billiard lift maps onto the open strip
$`\mathbb{R} \times (-1, 1)`. -/
@[simp]
theorem billiardLiftCos_target {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftCos hn).target = univ ×ˢ Ioo (-1) 1 := by
  have hs := T.billiardLiftPartialDiffeomorph_source hn
  have ht := T.billiardLiftPartialDiffeomorph_target hn
  exact openStripFiberConj_target (φ := Real.cosPartialHomeomorph)
    (F := (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph) hs ht

/-- *The billiard lift twists negatively in the coordinates $`(s, v)`.* On every vertical, the
exit parameter $`s_1` is strictly decreasing in $`v = \cos \delta`. -/
theorem strictAntiOn_billiardLiftCos_fst {n : WithTop ℕ∞} (hn : n + 1 ≤ k) (s : ℝ) :
    StrictAntiOn (fun v => (T.billiardLiftCos hn (s, v)).1) (Ioo (-1) 1) := by
  intro v hv w hw hvw
  have hδ : ∀ {u}, u ∈ Ioo (-1 : ℝ) 1 → Real.arccos u ∈ Ioo 0 Real.pi := fun hu =>
    Real.cosPartialHomeomorph.map_target hu
  simp only [billiardLiftCos_apply, T.billiardLift_fst (hδ hv), T.billiardLift_fst (hδ hw)]
  exact T.strictMonoOn_exitParam s (Ioo_subset_Icc_self (hδ hw)) (Ioo_subset_Icc_self (hδ hv))
    (Real.strictAntiOn_arccos ⟨hv.1.le, hv.2.le⟩ ⟨hw.1.le, hw.2.le⟩ hvw)

/-- *The twist in the coordinates $`(s, v)`.* On the strip,
$`\partial s_1/\partial v = -(\partial s_1/\partial\delta)/\sqrt{1 - v^2}` with
$`\partial s_1/\partial\delta` taken at $`\delta = \operatorname{arccos}(v)`. -/
theorem hasDerivAt_billiardLiftCos_fst {n : WithTop ℕ∞} (hn : n + 1 ≤ k) (s : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt (fun v' => (T.billiardLiftCos hn (s, v')).1)
      (-(deriv (T.exitParam s) (Real.arccos v) / √(1 - v ^ 2))) v := by
  have hδ : Real.arccos v ∈ Ioo 0 Real.pi := Real.cosPartialHomeomorph.map_target hv
  have he : (fun v' => T.exitParam s (Real.arccos v')) =ᶠ[𝓝 v]
      fun v' => (T.billiardLiftCos hn (s, v')).1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with v' hv'
    have hδ' : Real.arccos v' ∈ Ioo 0 Real.pi := Real.cosPartialHomeomorph.map_target hv'
    rw [billiardLiftCos_apply, T.billiardLift_fst hδ']
  refine HasDerivAt.congr_of_eventuallyEq ?_ he.symm
  refine (((T.hasDerivAt_exitParam hδ).differentiableAt.hasDerivAt).comp v
    (Real.hasDerivAt_arccos hv.1.ne' hv.2.ne)).congr_deriv ?_
  ring

/-- *The twist in the coordinates $`(s, v)` is negative*: $`\partial s_1/\partial v < 0` on the
strip. -/
theorem deriv_billiardLiftCos_fst_neg {n : WithTop ℕ∞} (hn : n + 1 ≤ k) (s : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (-1) 1) :
    deriv (fun v' => (T.billiardLiftCos hn (s, v')).1) v < 0 := by
  rw [(T.hasDerivAt_billiardLiftCos_fst hn s hv).deriv, neg_lt_zero]
  refine div_pos (T.deriv_exitParam_pos (Real.cosPartialHomeomorph.map_target hv))
    (Real.sqrt_pos.2 ?_)
  nlinarith [hv.1, hv.2]

/-- *Time reversal in the coordinates $`(s, v)`.* On the open strip, the inverse of the billiard
lift in the coordinates $`(s, v)` is the billiard lift in the coordinates $`(s, y)`,
$`y = -\cos \delta` ({name}`TauCeti.ConvexTable.billiardLiftNegCos`), followed by the deck
translation $`(s, y) \mapsto (s - \mathcal{l}, y)`.
-/
theorem billiardLiftCos_symm_eqOnSource {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftCos hn).symm ≈
      (T.billiardLiftNegCos hn).transHomeomorph (stripDeck ℓ (-1) ℝ) := by
  refine ⟨?_, fun p _ => ?_⟩
  · simp
  · simp [sub_eq_add_neg]

/-- *The billiard map is a negative twist map in the coordinates $`(s, v)`.* For every convex
table, the inverse of the billiard lift read in the coordinates $`(s, v)`, $`v = \cos \delta`, is a
positive twist lift with period {lean}`ℓ` of the open strip $`\mathbb{R} \times (-1, 1)`. -/
theorem isOpenStripTwistLift_billiardLiftCos_symm {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    IsOpenStripTwistLift ℓ (Ioo (-1) 1) (T.billiardLiftCos hn).symm :=
  ((T.isOpenStripTwistLift_billiardLiftNegCos hn).transHomeomorph_stripDeck (-1)).congr
    (Setoid.symm (T.billiardLiftCos_symm_eqOnSource hn))

/-- *The billiard map is a negative monotone twist map in the coordinates $`(s, v)`.* For a convex
table of class $`C^k`, $`k \ge 2`, the inverse of the billiard lift read in the coordinates
$`(s, v)`, $`v = \cos \delta`, is a monotone twist map with period {lean}`ℓ` of the open strip
$`\mathbb{R} \times (-1, 1)` (Katok–Hasselblatt, Section 9.2). -/
theorem isMonotoneTwistMap_billiardLiftCos_symm (hk : 2 ≤ k) {n : WithTop ℕ∞}
    (hn : n + 1 ≤ k) :
    IsMonotoneTwistMap ℓ (Ioo (-1) 1) (T.billiardLiftCos hn).symm :=
  ((T.isMonotoneTwistMap_billiardLiftNegCos hk hn).transHomeomorph_stripDeck (-1)).congr
    (Setoid.symm (T.billiardLiftCos_symm_eqOnSource hn))

end ConvexTable

end TauCeti
