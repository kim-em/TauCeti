/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of real affine maps on the extended reals

Addition and multiplication on {name}`EReal` are only continuous away from the indeterminate forms
{lean}`(⊤ : EReal) + ⊥` and $`0 \cdot \pm\top`, so Mathlib states their continuity pointwise
({name}`EReal.continuousAt_add`, {name}`EReal.continuousAt_mul`). A real summand or a nonzero real
factor never produces such a form, and the factor $`0` gives the constant $`0`, so translating and
scaling by a real number are continuous on all of {name}`EReal`.

## Main results

* {forward}`EReal.continuous_coe_mul`: $`x \mapsto r \cdot x` is continuous for a real $`r`.
* {forward}`EReal.continuous_add_coe`: $`x \mapsto x + s` is continuous for a real $`s`.
* {forward}`EReal.continuous_coe_sub`: $`x \mapsto s - x` is continuous for a real $`s`.
* {forward}`EReal.continuous_coe_sub_const` allows an extended-real subtrahend when the varying
  term is real.
* {forward}`EReal.coe_mul_iInf_add_coe_of_neg`: for a negative real $`c` and a real $`d`, the map
  $`x \mapsto c \cdot x + d` sends an infimum to the supremum of the images.
-/

public section

namespace EReal

/-- Multiplication by a real number is continuous on {name}`EReal`. -/
theorem continuous_coe_mul (r : ℝ) : Continuous fun x : EReal ↦ (r : EReal) * x := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [coe_zero, zero_mul]
    exact continuous_const
  exact continuous_iff_continuousAt.2 fun x ↦
    (continuousAt_mul (p := (r, x)) (.inl (coe_ne_zero.2 hr)) (.inl (coe_ne_zero.2 hr))
      (.inl (coe_ne_bot _)) (.inl (coe_ne_top _))).comp
      (continuous_const.prodMk continuous_id).continuousAt

/-- Adding a real number is continuous on {name}`EReal`. -/
theorem continuous_add_coe (s : ℝ) : Continuous fun x : EReal ↦ x + s :=
  continuous_iff_continuousAt.2 fun _ ↦
    ContinuousAt.comp (f := fun y : EReal ↦ (y, (s : EReal)))
      (g := fun p : EReal × EReal ↦ p.1 + p.2)
      (continuousAt_add (.inr (coe_ne_bot _)) (.inr (coe_ne_top _)))
      (continuousAt_id.prodMk continuousAt_const)

/-- Subtracting from a real number is continuous on {name}`EReal`. -/
theorem continuous_coe_sub (s : ℝ) : Continuous fun x : EReal ↦ (s : EReal) - x := by
  simp_rw [sub_eq_add_neg, add_comm (s : EReal)]
  exact (continuous_add_coe s).comp continuous_neg

/-- Subtracting a fixed extended real from a real variable is continuous, including when
the subtrahend is infinite. -/
theorem continuous_coe_sub_const (a : EReal) : Continuous fun x : ℝ ↦ (x : EReal) - a := by
  simp_rw [sub_eq_add_neg]
  exact continuous_iff_continuousAt.2 fun _ ↦
    ContinuousAt.comp (f := fun x : ℝ ↦ ((x : EReal), -a))
      (continuousAt_add (.inl (coe_ne_top _)) (.inl (coe_ne_bot _)))
      (continuous_coe_real_ereal.prodMk continuous_const).continuousAt

/-- For a negative real {lean}`c` and a real {lean}`d`, the map $`x \mapsto c \cdot x + d` sends an
infimum to the supremum of the images, including the empty infimum {lean}`(⊤ : EReal)`, which it
sends to {lean}`(⊥ : EReal)`: the map is antitone and continuous. -/
theorem coe_mul_iInf_add_coe_of_neg {ι : Sort*} {c : ℝ} (hc : c < 0) (d : ℝ) (f : ι → EReal) :
    (c : EReal) * (⨅ i, f i) + d = ⨆ i, ((c : EReal) * f i + d) := by
  have hanti : Antitone fun x : EReal ↦ (c : EReal) * x + d := fun x y hxy ↦ add_le_add_left (by
    simpa only [mul_comm] using mul_le_mul_of_nonpos_right hxy (EReal.coe_nonpos.2 hc.le)) _
  exact hanti.map_iInf_of_continuousAt
    ((continuous_add_coe d).comp (continuous_coe_mul c)).continuousAt
    (by simp only [Function.comp_apply, EReal.coe_mul_top_of_neg hc, EReal.bot_add])

end EReal
