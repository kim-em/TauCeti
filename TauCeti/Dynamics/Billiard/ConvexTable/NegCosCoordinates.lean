/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.MonotoneTwist
public import TauCeti.Dynamics.TwistMap.FiberConj
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.NegCos
import scripts.DocRoles

set_option doc.verso true

/-!
# The billiard lift in the coordinates $`(s, y)`, $`y = -\cos \delta`

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}`, of class $`C^k`, with billiard lift
$`F(s, \delta) = (s_1, \delta_1)` ({name}`TauCeti.ConvexTable.billiardLift`). The height
$`y = -\cos \delta` is a strictly increasing change of coordinates from $`(0, \pi)` onto $`(-1, 1)`
({name}`TauCeti.negCosPartialHomeomorph`), and in the coordinates $`(s, y)` the lift reads
$`(s, y) \mapsto (s_1, -\cos \delta_1)` with $`(s_1, \delta_1) = F(s, \operatorname{arccos}(-y))`
({forward}`TauCeti.ConvexTable.billiardLiftNegCos`). Conjugating the statements in $`(s, \delta)` by
this change of height ({name}`TauCeti.IsOpenStripTwistLift.openStripFiberConj`,
{name}`TauCeti.IsMonotoneTwistMap.openStripFiberConj`):

* for every table the lift is a positive twist lift of the open strip $`\mathbb{R} \times (-1, 1)`
  ({forward}`TauCeti.ConvexTable.isOpenStripTwistLift_billiardLiftNegCos`);
* for $`k \ge 2` it is a monotone twist map of the open strip $`\mathbb{R} \times (-1, 1)`
  ({forward}`TauCeti.ConvexTable.isMonotoneTwistMap_billiardLiftNegCos`).

In these coordinates the lift is also exact for the primitive $`y\,ds`
({name (scope := "TauCeti.Dynamics.Billiard.ConvexTable.ExactPrimitive")}`TauCeti.ConvexTable.isExactForPrimitive_billiardLift_negCos`).

## References

* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Set

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- The billiard lift in the coordinates $`(s, y)`, $`y = -\cos \delta`: the conjugate of the lift
on the open strip ({name}`TauCeti.ConvexTable.billiardLiftPartialDiffeomorph`, for an admissible
smoothness {lean}`n`) by $`(s, \delta) \mapsto (s, -\cos \delta)`. -/
def billiardLiftNegCos {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  openStripFiberConj negCosPartialHomeomorph
    (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph

/-- In the coordinates $`(s, y)` the billiard lift is $`(s, y) \mapsto (s_1, -\cos \delta_1)` with
$`(s_1, \delta_1) = F(s, \operatorname{arccos}(-y))`. -/
@[simp]
theorem billiardLiftNegCos_apply {n : WithTop ℕ∞} (hn : n + 1 ≤ k) (p : ℝ × ℝ) :
    T.billiardLiftNegCos hn p =
      ((T.billiardLift (p.1, Real.arccos (-p.2))).1,
        -Real.cos (T.billiardLift (p.1, Real.arccos (-p.2))).2) := by
  rw [billiardLiftNegCos, openStripFiberConj_apply,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_billiardLiftPartialDiffeomorph,
    negCosPartialHomeomorph_symm_apply, negCosPartialHomeomorph_apply]

/-- In the coordinates $`(s, y)` the inverse of the billiard lift is
$`(s_1, y_1) \mapsto (s, -\cos \delta)` with
$`(s, \delta) = F^{-1}(s_1, \operatorname{arccos}(-y_1))`. -/
@[simp]
theorem billiardLiftNegCos_symm_apply {n : WithTop ℕ∞} (hn : n + 1 ≤ k) (p : ℝ × ℝ) :
    (T.billiardLiftNegCos hn).symm p =
      ((T.billiardLiftInv (p.1, Real.arccos (-p.2))).1,
        -Real.cos (T.billiardLiftInv (p.1, Real.arccos (-p.2))).2) := by
  have h (q : ℝ × ℝ) :
      (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph.symm q = T.billiardLiftInv q :=
    T.billiardLiftPartialDiffeomorph_symm_apply hn q
  rw [billiardLiftNegCos, openStripFiberConj_symm, openStripFiberConj_apply, h,
    negCosPartialHomeomorph_symm_apply, negCosPartialHomeomorph_apply]

/-- In the coordinates $`(s, y)` the billiard lift is defined on the open strip
$`\mathbb{R} \times (-1, 1)`. -/
@[simp]
theorem billiardLiftNegCos_source {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftNegCos hn).source = univ ×ˢ Ioo (-1) 1 := by
  have hs := T.billiardLiftPartialDiffeomorph_source hn
  have ht := T.billiardLiftPartialDiffeomorph_target hn
  rw [← negCosPartialHomeomorph_source] at hs ht
  rw [billiardLiftNegCos,
    openStripFiberConj_source (F := (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph)
      hs ht, negCosPartialHomeomorph_target]

/-- In the coordinates $`(s, y)` the billiard lift maps onto the open strip
$`\mathbb{R} \times (-1, 1)`. -/
@[simp]
theorem billiardLiftNegCos_target {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftNegCos hn).target = univ ×ˢ Ioo (-1) 1 := by
  have hs := T.billiardLiftPartialDiffeomorph_source hn
  have ht := T.billiardLiftPartialDiffeomorph_target hn
  rw [← negCosPartialHomeomorph_source] at hs ht
  rw [billiardLiftNegCos,
    openStripFiberConj_target (F := (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph)
      hs ht, negCosPartialHomeomorph_target]

/-- *The billiard lift is a twist lift in the coordinates $`(s, y)`.* For every convex table the
billiard lift read in the coordinates $`(s, y)`, $`y = -\cos \delta`, is a positive twist lift with
period {lean}`ℓ` of the open strip $`\mathbb{R} \times (-1, 1)`. -/
theorem isOpenStripTwistLift_billiardLiftNegCos {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    IsOpenStripTwistLift ℓ (Ioo (-1) 1) (T.billiardLiftNegCos hn) := by
  have hF := T.isOpenStripTwistLift_billiardLiftPartialDiffeomorph hn
  rw [← negCosPartialHomeomorph_source] at hF
  rw [billiardLiftNegCos, ← negCosPartialHomeomorph_target]
  refine hF.openStripFiberConj fun a ha b hb hab => ?_
  rw [negCosPartialHomeomorph_source] at ha hb
  rw [negCosPartialHomeomorph_apply, negCosPartialHomeomorph_apply]
  exact neg_lt_neg (Real.cos_lt_cos_of_nonneg_of_le_pi ha.1.le hb.2.le hab)

/-- *The billiard map is a monotone twist map in the coordinates $`(s, y)`.* For a convex table of
class $`C^k`, $`k \ge 2`, the billiard lift read in the coordinates $`(s, y)`, $`y = -\cos \delta`,
is a monotone twist map with period {lean}`ℓ` of the open strip $`\mathbb{R} \times (-1, 1)`: a
$`C^1` diffeomorphism of the strip, a positive twist lift preserving both ends, with
$`\partial s_1/\partial y > 0` everywhere (Katok–Hasselblatt, Section 9.2). -/
theorem isMonotoneTwistMap_billiardLiftNegCos (hk : 2 ≤ k) {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    IsMonotoneTwistMap ℓ (Ioo (-1) 1) (T.billiardLiftNegCos hn) := by
  have hF := T.isMonotoneTwistMap_billiardLiftPartialDiffeomorph hk hn
  rw [← negCosPartialHomeomorph_source] at hF
  rw [billiardLiftNegCos, ← negCosPartialHomeomorph_target]
  refine hF.openStripFiberConj contDiff_negCosPartialHomeomorph.contDiffOn fun δ hδ => ?_
  rw [negCosPartialHomeomorph_source] at hδ
  exact deriv_negCosPartialHomeomorph_pos hδ

end ConvexTable

end TauCeti
