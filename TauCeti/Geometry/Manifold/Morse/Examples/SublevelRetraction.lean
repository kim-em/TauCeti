/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Geometry.Manifold.Morse.Examples.QuadraticWell
import scripts.DocRoles

set_option doc.verso true

/-!
# Retracting the sublevels of the quadratic well

For $`f(x) = x^2` on $`\mathbb{R}` and $`0 \le a`, the sublevel $`\{x^2 \le a\}` is the interval
$`[-\sqrt{a}, \sqrt{a}]`. Clamping to this interval,
$`x \mapsto \max (-\sqrt{a}) (\min \sqrt{a} x)`, maps every sublevel $`\{x^2 \le b\}` into it
({forward}`TauCeti.sqSublevelRetraction`), and for $`a \le b` it is a retraction of $`\{x^2 \le b\}`
onto it ({forward}`TauCeti.sqSublevelRetraction_sublevelInclusion`): it fixes
$`[-\sqrt{a}, \sqrt{a}]` and sends a point $`x` outside it to $`\operatorname{sign}(x) \sqrt{a}`
({forward}`TauCeti.coe_sqSublevelRetraction_apply_of_sqrt_le`,
{forward}`TauCeti.coe_sqSublevelRetraction_apply_of_le_neg_sqrt`). This is where the descent at unit
speed along the field $`-1 / (2x)`, for which $`f` decreases with derivative $`-1`, takes a point
$`x` of the band $`f^{-1}[a, b]` at time $`x^2 - a`.

The sublevels are taken with $`\le`, not $`<`: the point $`x = 1` of the level $`x^2 = 1` lies in
$`\{x^2 \le 1\}` and stays in $`\{x^2 \le 4\}` under the inclusion
{name}`TauCeti.sublevelInclusion`, while the strict sublevel $`\{x^2 < 1\}` excludes it.

This file tests two statements about the retractions across a band without critical points on this
example.

* *Uniqueness up to homotopy.* For $`0 < a \le b` the band $`f^{-1}[a, b]` is compact and contains
  no critical point, so every retraction of $`\{x^2 \le b\}` onto $`\{x^2 \le a\}` is homotopic to
  the clamp relative to $`\{x^2 \le a\}` ({forward}`TauCeti.homotopicRel_sqSublevelRetraction`, an
  instance of {name}`TauCeti.homotopicRel_sublevel_retraction`).
* *Restriction to smaller bands.* For $`a \le a'` and $`b' \le b`, restricting the clamp of
  $`\{x^2 \le b\}` into $`\{x^2 \le a\}` to $`\{x^2 \le b'\}` is equal, not merely homotopic, to the
  composite of the clamp of $`\{x^2 \le b'\}` into $`\{x^2 \le a'\}` and the clamp of
  $`\{x^2 \le a'\}` onto $`\{x^2 \le a\}`
  ({forward}`TauCeti.sqSublevelRetraction_comp_sublevelInclusion`): a point of
  $`[\sqrt{a}', \sqrt{b}']` goes to $`\sqrt{a}'` and then to $`\sqrt{a}`, which is where the clamp
  onto $`[-\sqrt{a}, \sqrt{a}]` sends it. In general these two maps agree only up to homotopy
  relative to the lower sublevel
  ({name}`TauCeti.homotopicRel_sublevel_retraction_comp_sublevelInclusion`).

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

/-- *Sublevels are taken with `≤`, not `<`.* The point `x = 1` on the level `x² = 1` lies in the
sublevel `{x² ≤ 1}`, and the inclusion of `{x² ≤ 1}` into `{x² ≤ 4}` keeps it. -/
example : (sublevelInclusion (fun x : ℝ ↦ x ^ 2) 1 4 (by norm_num) ⟨1, by norm_num⟩ : ℝ) = 1 :=
  coe_sublevelInclusion_apply _ _ _

/-- The strict sublevel `{x² < 1}` does not contain the point `x = 1` of the level `x² = 1`. -/
example : (1 : ℝ) ∉ {x : ℝ | x ^ 2 < 1} := by
  norm_num

/-- The clamp of the sublevel $`\{x^2 \le b\}` of $`x \mapsto x^2` on $`\mathbb{R}` into the
sublevel $`\{x^2 \le a\} = [-\sqrt{a}, \sqrt{a}]`, for $`0 \le a`, sending $`x` to the nearest point
of that interval by {name}`Set.projIcc`. For $`a \le b` it is a retraction of $`\{x^2 \le b\}` onto
$`\{x^2 \le a\}` ({forward}`TauCeti.sqSublevelRetraction_sublevelInclusion`). -/
noncomputable def sqSublevelRetraction {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    C({x : ℝ | x ^ 2 ≤ b}, {x : ℝ | x ^ 2 ≤ a}) where
  toFun x := ⟨projIcc (-√a) √a (neg_le_self (Real.sqrt_nonneg a)) x,
    (Real.sq_le ha).2 (projIcc (-√a) √a (neg_le_self (Real.sqrt_nonneg a)) x).property⟩
  continuous_toFun := (continuous_subtypeVal.comp
    (continuous_projIcc.comp continuous_subtypeVal)).subtype_mk _

@[simp]
theorem coe_sqSublevelRetraction_apply {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (x : {x : ℝ | x ^ 2 ≤ b}) :
    (sqSublevelRetraction ha b x : ℝ) = max (-√a) (min √a x) :=
  (rfl)

/-- {name}`TauCeti.sqSublevelRetraction` is a retraction: it fixes the sublevel $`\{x^2 \le a\}`. -/
@[simp]
theorem sqSublevelRetraction_sublevelInclusion {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (x : {x : ℝ | x ^ 2 ≤ a}) :
    sqSublevelRetraction ha b (sublevelInclusion (fun x : ℝ ↦ x ^ 2) a b hab x) = x := by
  ext
  rw [coe_sqSublevelRetraction_apply, coe_sublevelInclusion_apply,
    ← coe_projIcc _ _ (neg_le_self (Real.sqrt_nonneg a)),
    projIcc_of_mem _ ((Real.sq_le ha).1 x.property)]

/-- {name}`TauCeti.sqSublevelRetraction` sends a point $`x \ge \sqrt{a}` to $`\sqrt{a}`. -/
theorem coe_sqSublevelRetraction_apply_of_sqrt_le {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {x : {x : ℝ | x ^ 2 ≤ b}} (hx : √a ≤ x) : (sqSublevelRetraction ha b x : ℝ) = √a := by
  rw [coe_sqSublevelRetraction_apply, ← coe_projIcc _ _ (neg_le_self (Real.sqrt_nonneg a)),
    projIcc_of_right_le _ hx]

/-- {name}`TauCeti.sqSublevelRetraction` sends a point $`x \le -\sqrt{a}` to $`-\sqrt{a}`. -/
theorem coe_sqSublevelRetraction_apply_of_le_neg_sqrt {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {x : {x : ℝ | x ^ 2 ≤ b}} (hx : (x : ℝ) ≤ -√a) :
    (sqSublevelRetraction ha b x : ℝ) = -√a := by
  rw [coe_sqSublevelRetraction_apply, ← coe_projIcc _ _ (neg_le_self (Real.sqrt_nonneg a)),
    projIcc_of_le_left _ hx]

/-- *Clamping across nested bands.* For $`0 \le a \le a'` and $`b' \le b`, the clamp of
$`\{x^2 \le b\}` into $`\{x^2 \le a\}`, restricted to $`\{x^2 \le b'\}`, is the clamp of
$`\{x^2 \le b'\}` into $`\{x^2 \le a'\}` followed by the retraction of $`\{x^2 \le a'\}` onto
$`\{x^2 \le a\}`. -/
theorem sqSublevelRetraction_comp_sublevelInclusion {a a' b' b : ℝ} (ha : 0 ≤ a)
    (haa' : a ≤ a') (hb'b : b' ≤ b) :
    (sqSublevelRetraction ha b).comp (sublevelInclusion (fun x : ℝ ↦ x ^ 2) b' b hb'b) =
      (sqSublevelRetraction ha a').comp (sqSublevelRetraction (ha.trans haa') b') := by
  ext x
  have h : √a ≤ √a' := Real.sqrt_le_sqrt haa'
  have h0 := Real.sqrt_nonneg a
  simp only [ContinuousMap.comp_apply, coe_sqSublevelRetraction_apply,
    coe_sublevelInclusion_apply, max_def, min_def]
  split_ifs <;> linarith

/-- *The clamp is the retraction across the band, up to homotopy.* For $`0 < a \le b` the band
$`\{a \le x^2 \le b\}` is compact and contains no critical point of $`x \mapsto x^2`, so every
retraction of $`\{x^2 \le b\}` onto $`\{x^2 \le a\}` is homotopic to
{name}`TauCeti.sqSublevelRetraction` relative to $`\{x^2 \le a\}`. -/
theorem homotopicRel_sqSublevelRetraction {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {r : C({x : ℝ | x ^ 2 ≤ b}, {x : ℝ | x ^ 2 ≤ a})}
    (hr : ∀ x, r (sublevelInclusion (fun x : ℝ ↦ x ^ 2) a b hab x) = x) :
    (sqSublevelRetraction ha.le b).HomotopicRel r {x | (x : ℝ) ^ 2 ≤ a} := by
  refine homotopicRel_sublevel_retraction (I := 𝓘(ℝ, ℝ)) (f := fun x : ℝ ↦ x ^ 2)
    (contMDiff_iff_contDiff.2 (contDiff_id.pow 2)) hab ?_ ?_
    (sqSublevelRetraction_sublevelInclusion ha.le hab) hr
  · exact (isCompact_Icc (a := -√b) (b := √b)).of_isClosed_subset
      (isClosed_Icc.preimage (by fun_prop)) fun x hx ↦ (Real.sq_le (ha.le.trans hab)).1 hx.2
  · intro x hax _ h
    have hx : x ∉ criticalPoints 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2) := by
      rw [criticalPoints_sq_real, mem_singleton_iff]
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hax
      linarith
    rw [mem_criticalPoints_iff_fderiv_eq_zero] at hx
    rw [mfderiv_eq_fderiv] at h
    exact hx h

end TauCeti
