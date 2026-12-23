/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Log
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.RCLike.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A branched double cover of the strip by the upper half-plane

Let $`p`, $`q` and $`r` be real numbers with $`q` strictly between $`p` and $`r`, that is
$`0 < (q - p) \cdot (r - q)`. The rational function $`G(w) = (w - p) \cdot (w - r) / (w - q)` is
real on the real line, has zeros at $`p` and $`r` and poles at $`q` and $`\infty`, and maps the
upper half-plane into itself, because
$`\operatorname{Im}(G(w)) = \operatorname{Im}(w) \cdot (1 + (q - p) \cdot (r - q) / \operatorname{normSq}(w - q))`
({forward}`TauCeti.im_sub_mul_sub_div_sub`). So $`\Lambda(w) = \log(G(w)) / \pi` maps the upper
half-plane holomorphically into the strip $`0 < \operatorname{Im}(z) < 1`, and:

* $`\Lambda` is continuous on the closed upper half-plane with $`p`, $`q` and $`r` removed, and maps
  the real points other than $`p`, $`q` and $`r` to the two boundary lines of the strip, according
  to the sign of $`G` ({forward}`TauCeti.im_log_sub_mul_sub_div_sub_div_pi_ofReal`);
* $`\operatorname{Re}(\Lambda(w))` tends to $`-\infty` as $`w` tends to $`p` or to $`r`, and to
  $`+\infty` as $`w` tends to $`q` or to infinity;
* every point $`\zeta` of the strip has exactly two preimages in the upper half-plane, except the
  image of {forward_lean}`b = q + √((q - p) * (r - q)) * I`, which has exactly one
  ({forward}`TauCeti.ncard_inter_preimage_log_sub_mul_sub_div_sub_div_pi`). The preimages of
  $`\zeta` are the two roots of the quadratic
  $`(w - p) \cdot (w - r) = \exp(\pi(\zeta)) \cdot (w - q)`; both lie in the upper half-plane, and
  they coincide exactly at the critical point $`b` of $`G`;
* every point $`\zeta` of a boundary line of the strip has exactly two preimages in the closed upper
  half-plane with $`p`, $`q` and $`r` removed
  ({forward}`TauCeti.exists_inter_preimage_log_sub_mul_sub_div_sub_div_pi_eq_pair`). They are the
  two real roots of the same quadratic, now with $`\exp(\pi(\zeta))` real, one on the side of $`p`
  and one on the side of $`r`: for $`\exp(\pi(\zeta)) > 0`, with $`p < q < r`, they lie in $`(p, q)`
  and $`(r, \infty)`, and for $`\exp(\pi(\zeta)) < 0` in $`(-\infty, p)` and $`(q, r)`.

So $`\Lambda` is a branched double cover of the strip by the upper half-plane, with one branch
point. It is the upper half-plane model of the holomorphic strips of Heegaard Floer homology whose
domain is a rectangle: the boundary of the half-plane, cut at $`p`, $`q`, $`r` and $`\infty`,
consists of four arcs mapped alternately to the two boundary lines of the strip, with the two
corners $`p` and $`r` at the negative end and the two corners $`q` and $`\infty` at the positive
end.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. 159 (2004), 1027--1158.
* R. Lipshitz, _A cylindrical reformulation of Heegaard Floer homology_, Geom. Topol. 10 (2006),
  955--1097.
-/

public section

open Bornology Complex Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Real

namespace TauCeti

/-- The imaginary part of $`(w - p) \cdot (w - r) / (w - q)` for real {lean}`p`, {lean}`q`,
{lean}`r` and $`w \ne q`. When {lean}`q` lies between {lean}`p` and {lean}`r` the factor
{lean}`1 + (q - p) * (r - q) / normSq (w - q)` is positive, so the map preserves the upper and the
lower half-plane. -/
theorem im_sub_mul_sub_div_sub (p q r : ℝ) {w : ℂ} (hw : w ≠ q) :
    ((w - p) * (w - r) / (w - q)).im = w.im * (1 + (q - p) * (r - q) / normSq (w - q)) := by
  have hw' : w - q ≠ 0 := sub_ne_zero.mpr hw
  have key : (w - p) * (w - r) / (w - q) =
      (w - q) + ((2 * q - p - r : ℝ) : ℂ) + (((q - p) * (q - r) : ℝ) : ℂ) / (w - q) := by
    field_simp
    push_cast
    ring
  simp only [key, add_im, sub_im, div_im, ofReal_re, ofReal_im]
  ring

/-- For {lean}`q` strictly between {lean}`p` and {lean}`r`, the factor in
{name}`TauCeti.im_sub_mul_sub_div_sub` is positive. -/
private theorem one_add_div_normSq_pos {p q r : ℝ} (hq : 0 < (q - p) * (r - q)) (w : ℂ) :
    0 < 1 + (q - p) * (r - q) / normSq (w - q) :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg hq.le (normSq_nonneg _))

/-- The function $`(w - p) \cdot (w - r) / (w - q)` is nonzero away from {lean}`p`, {lean}`q` and
{lean}`r`. -/
private theorem sub_mul_sub_div_sub_ne_zero {p q r : ℝ} {w : ℂ} (hp : w ≠ p) (hq : w ≠ q)
    (hr : w ≠ r) : (w - p) * (w - r) / (w - q) ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hr)) (sub_ne_zero.mpr hq)

/-- The function $`(w - p) \cdot (w - r) / (w - q)` is continuous away from the pole {lean}`q`. -/
private theorem continuousAt_sub_mul_sub_div_sub (p r : ℝ) {q : ℝ} {w : ℂ} (hq : w ≠ q) :
    ContinuousAt (fun w : ℂ => (w - p) * (w - r) / (w - q)) w := by
  fun_prop (disch := exact sub_ne_zero.mpr hq)

/-- For {lean}`q` strictly between {lean}`p` and {lean}`r`, the map
$`w \mapsto (w - p) \cdot (w - r) / (w - q)` sends a point $`w \ne q` to the upper half-plane
exactly when {lean}`w` lies in the upper half-plane. -/
theorem im_sub_mul_sub_div_sub_pos_iff {p q r : ℝ} (hq : 0 < (q - p) * (r - q)) {w : ℂ}
    (hw : w ≠ q) : 0 < ((w - p) * (w - r) / (w - q)).im ↔ 0 < w.im := by
  rw [im_sub_mul_sub_div_sub p q r hw]
  exact mul_pos_iff_of_pos_right (one_add_div_normSq_pos hq w)

/-- The map $`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` sends the upper half-plane
into the strip $`0 < \operatorname{Im}(z) < 1` when {lean}`q` lies strictly between {lean}`p` and
{lean}`r`. -/
theorem mapsTo_log_sub_mul_sub_div_sub_div_pi {p q r : ℝ} (hq : 0 < (q - p) * (r - q)) :
    MapsTo (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) upperHalfPlaneSet
      {z : ℂ | z.im ∈ Ioo 0 1} := by
  intro w hw
  have hG := (im_sub_mul_sub_div_sub_pos_iff hq (sub_ofReal_ne_zero_of_mem_upperHalfPlaneSet hw q
    |> sub_ne_zero.mp)).mpr hw
  have := bijOn_log_upperHalfPlaneSet.mapsTo hG
  simp only [mem_ofPred_eq, mem_Ioo, div_ofReal_im] at this ⊢
  exact ⟨div_pos this.1 Real.pi_pos, (div_lt_one Real.pi_pos).mpr this.2⟩

/-- The map $`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` is holomorphic on the upper
half-plane when {lean}`q` lies strictly between {lean}`p` and {lean}`r`. -/
theorem differentiableOn_log_sub_mul_sub_div_sub_div_pi {p q r : ℝ}
    (hq : 0 < (q - p) * (r - q)) :
    DifferentiableOn ℂ (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π)
      upperHalfPlaneSet := by
  intro w hw
  have hwq := sub_ofReal_ne_zero_of_mem_upperHalfPlaneSet hw q
  have hG := (im_sub_mul_sub_div_sub_pos_iff hq (sub_ne_zero.mp hwq)).mpr hw
  have hd : DifferentiableAt ℂ (fun w : ℂ => (w - p) * (w - r) / (w - q)) w := by
    fun_prop (disch := exact hwq)
  exact ((hd.clog (mem_slitPlane_iff.mpr (.inr hG.ne'))).div_const _).differentiableWithinAt

/-- The map $`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` is continuous on the closed
upper half-plane with the three points {lean}`p`, {lean}`q` and {lean}`r` removed, when {lean}`q`
lies strictly between {lean}`p` and {lean}`r`. On the real line the principal logarithm is
approached from above. -/
theorem continuousOn_log_sub_mul_sub_div_sub_div_pi {p q r : ℝ} (hq : 0 < (q - p) * (r - q)) :
    ContinuousOn (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π)
      ({w : ℂ | 0 ≤ w.im} \ {(p : ℂ), (q : ℂ), (r : ℂ)}) := by
  -- `(w - p) * (w - r) / (w - q)` stays in the punctured closed upper half-plane, where the
  -- logarithm is continuous
  have hmaps : MapsTo (fun w : ℂ => (w - p) * (w - r) / (w - q))
      ({w : ℂ | 0 ≤ w.im} \ {(p : ℂ), (q : ℂ), (r : ℂ)}) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
    rintro v ⟨hv, hvpqr⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hvpqr
    obtain ⟨hvp, hvq, hvr⟩ := hvpqr
    refine ⟨?_, sub_mul_sub_div_sub_ne_zero hvp hvq hvr⟩
    rw [im_sub_mul_sub_div_sub p q r hvq]
    exact mul_nonneg hv (one_add_div_normSq_pos hq v).le
  intro w hw
  have hwq : w ≠ q := fun h => hw.2 (by simp [h])
  exact ((continuousOn_log_im_nonneg_ne_zero _ (hmaps hw)).comp (x := w)
    (continuousAt_sub_mul_sub_div_sub p r hwq).continuousWithinAt hmaps).div_const _

/-- At a real point {lean}`t`, the imaginary part of {lean}`log ((t - p) * (t - r) / (t - q)) / π`
is $`1` where $`(t - p) \cdot (t - r) / (t - q)` is negative and $`0` elsewhere. Away from
{lean}`p`, {lean}`q` and {lean}`r` this says which boundary line of the strip the point {lean}`t` is
sent to. -/
theorem im_log_sub_mul_sub_div_sub_div_pi_ofReal (p q r t : ℝ) :
    (log (((t : ℂ) - p) * ((t : ℂ) - r) / ((t : ℂ) - q)) / π).im =
      if (t - p) * (t - r) / (t - q) < 0 then 1 else 0 := by
  have h : ((t : ℂ) - p) * ((t : ℂ) - r) / ((t : ℂ) - q) =
      (((t - p) * (t - r) / (t - q) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, div_ofReal_im, log_im]
  split_ifs with hneg
  · rw [arg_ofReal_of_neg hneg, div_self Real.pi_ne_zero]
  · rw [arg_ofReal_of_nonneg (not_lt.mp hneg), zero_div]

/-- The map $`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` sends the real line to the two
boundary lines of the strip: away from {lean}`p`, {lean}`q` and {lean}`r`, to the line
$`\operatorname{Im}(z) = 0` where $`(w - p) \cdot (w - r) / (w - q)` is positive, and to the line
$`\operatorname{Im}(z) = 1` where it is negative
({name}`TauCeti.im_log_sub_mul_sub_div_sub_div_pi_ofReal`). -/
theorem mapsTo_log_sub_mul_sub_div_sub_div_pi_boundary (p q r : ℝ) :
    MapsTo (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) {w : ℂ | w.im = 0}
      {z : ℂ | z.im = 0 ∨ z.im = 1} := by
  intro w hw
  have hwre : (w.re : ℂ) = w := RCLike.re_eq_self_of_im_eq_zero hw
  rw [mem_ofPred_eq, ← hwre, im_log_sub_mul_sub_div_sub_div_pi_ofReal]
  split_ifs <;> simp

/-- Near any real point {lean}`a`, the function $`(w - p) \cdot (w - r) / (w - q)` is nonzero away
from {lean}`a`. -/
private theorem eventually_sub_mul_sub_div_sub_ne_zero (p q r a : ℝ) :
    ∀ᶠ w : ℂ in 𝓝[≠] (a : ℂ), (w - p) * (w - r) / (w - q) ≠ 0 := by
  have hne (s : ℝ) : ∀ᶠ w : ℂ in 𝓝[≠] (a : ℂ), w ≠ s := by
    rcases eq_or_ne a s with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds (by exact_mod_cast h))
  filter_upwards [hne p, hne q, hne r] with w hp hq hr
  exact sub_mul_sub_div_sub_ne_zero hp hq hr

/-- The real part of $`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` tends to $`-\infty`
at each of the zeros {lean}`p` and {lean}`r`, provided that zero is not the pole {lean}`q`. -/
theorem tendsto_log_sub_mul_sub_div_sub_div_pi_comap_re_atBot {p q r : ℝ} {a : ℝ}
    (ha : a = p ∨ a = r) (haq : a ≠ q) :
    Tendsto (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) (𝓝[≠] (a : ℂ))
      (comap re atBot) := by
  refine tendsto_comap_iff.mpr ?_
  have hG := continuousAt_sub_mul_sub_div_sub p r (w := a) (by exact_mod_cast haq)
  have hG0 : ((a : ℂ) - p) * ((a : ℂ) - r) / ((a : ℂ) - q) = 0 := by
    rcases ha with rfl | rfl <;> simp
  have hnorm : Tendsto (fun w : ℂ => ‖(w - p) * (w - r) / (w - q)‖) (𝓝[≠] (a : ℂ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [hG0] using (hG.tendsto.mono_left nhdsWithin_le_nhds).norm,
      (eventually_sub_mul_sub_div_sub_ne_zero p q r a).mono fun w hw => norm_pos_iff.mpr hw⟩
  simpa [comp_def, div_ofReal_re, log_re] using
    (Real.tendsto_log_nhdsGT_zero.comp hnorm).atBot_div_const Real.pi_pos

/-- The real part of $`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` tends to $`+\infty`
at the pole {lean}`q`, provided {lean}`q` is neither of the zeros {lean}`p` and {lean}`r`. -/
theorem tendsto_log_sub_mul_sub_div_sub_div_pi_comap_re_atTop {p q r : ℝ} (hpq : p ≠ q)
    (hqr : q ≠ r) :
    Tendsto (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) (𝓝[≠] (q : ℂ))
      (comap re atTop) := by
  refine tendsto_comap_iff.mpr ?_
  have hnum : Tendsto (fun w : ℂ => ‖(w - p) * (w - r)‖) (𝓝[≠] (q : ℂ))
      (𝓝 ‖((q : ℂ) - p) * ((q : ℂ) - r)‖) :=
    (((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).norm.tendsto
      _).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun w : ℂ => ‖w - q‖) (𝓝[≠] (q : ℂ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((continuous_sub_right (q : ℂ)).norm.tendsto (q : ℂ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun w hw => norm_pos_iff.mpr (sub_ne_zero.mpr hw)⟩
  have hpos : 0 < ‖((q : ℂ) - p) * ((q : ℂ) - r)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hpq.symm))
      (sub_ne_zero.mpr (by exact_mod_cast hqr)))
  have hnorm : Tendsto (fun w : ℂ => ‖(w - p) * (w - r) / (w - q)‖) (𝓝[≠] (q : ℂ)) atTop :=
    (hnum.pos_mul_atTop hpos (tendsto_inv_nhdsGT_zero.comp hden)).congr fun w => by
      rw [comp_apply, norm_div, div_eq_mul_inv]
  simpa [comp_def, div_ofReal_re, log_re] using
    (Real.tendsto_log_atTop.comp hnorm).atTop_div_const Real.pi_pos

/-- The real part of $`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` tends to $`+\infty`
at infinity. -/
theorem tendsto_log_sub_mul_sub_div_sub_div_pi_cobounded_comap_re_atTop (p q r : ℝ) :
    Tendsto (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) (cobounded ℂ)
      (comap re atTop) := by
  refine tendsto_comap_iff.mpr ?_
  set A : ℝ := |p| + |q| + |r|
  have hA : 0 ≤ A := by positivity
  -- far out, `‖G w‖` is at least `(‖w‖ - A) / 2`
  have hlow : ∀ᶠ w : ℂ in cobounded ℂ,
      (‖w‖ - A) / 2 ≤ ‖(w - p) * (w - r) / (w - q)‖ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (3 * A + 1)] with w hw
    have hs (s : ℝ) (hs : |s| ≤ A) : ‖w‖ - A ≤ ‖w - s‖ :=
      (sub_le_sub_left (by simpa using hs) _).trans (norm_sub_norm_le w s)
    have hp := hs p (by simp only [A]; linarith [abs_nonneg q, abs_nonneg r])
    have hr := hs r (by simp only [A]; linarith [abs_nonneg p, abs_nonneg q])
    have hq : ‖w - q‖ ≤ ‖w‖ + A :=
      (norm_sub_le w q).trans (by
        rw [norm_real, Real.norm_eq_abs]
        simp only [A]
        linarith [abs_nonneg p, abs_nonneg r])
    have hq0 : 0 < ‖w - q‖ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ?_)
      have : ‖w‖ ≤ A := by
        rw [h, norm_real, Real.norm_eq_abs]
        simp only [A]
        linarith [abs_nonneg p, abs_nonneg r]
      linarith
    rw [norm_div, norm_mul, le_div_iff₀ hq0]
    nlinarith [mul_le_mul hp hr (by linarith) (norm_nonneg _),
      mul_le_mul_of_nonneg_left hq (show 0 ≤ (‖w‖ - A) / 2 by linarith)]
  have hlin : Tendsto (fun w : ℂ => (‖w‖ - A) / 2) (cobounded ℂ) atTop :=
    (tendsto_atTop_add_const_right _ (-A) tendsto_norm_cobounded_atTop).atTop_div_const two_pos
  have hnorm := tendsto_atTop_mono' _ hlow hlin
  simpa [comp_def, div_ofReal_re, log_re] using
    (Real.tendsto_log_atTop.comp hnorm).atTop_div_const Real.pi_pos

/-! ### The fibres -/

/-- For {lean}`ζ` in the strip, the preimage of {lean}`ζ` in the upper half-plane under
$`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` is the zero set of the quadratic
$`w \cdot w - (p + r + \exp(\pi(\zeta))) \cdot w + (p \cdot r + \exp(\pi(\zeta)) \cdot q)`: both
roots lie in the upper half-plane. -/
private theorem inter_preimage_log_sub_mul_sub_div_sub_div_pi {p q r : ℝ}
    (hq : 0 < (q - p) * (r - q)) {ζ : ℂ} (hζ : ζ ∈ {z : ℂ | z.im ∈ Ioo 0 1}) :
    upperHalfPlaneSet ∩ (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) ⁻¹' {ζ} =
      {w : ℂ | w * w - (p + r + cexp (π * ζ)) * w + (p * r + cexp (π * ζ) * q) = 0} := by
  have hη : 0 < (cexp (π * ζ)).im := by
    simp only [exp_im, re_ofReal_mul, im_ofReal_mul]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hζ.1) (by nlinarith [Real.pi_pos, hζ.2]))
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hw, hΛ⟩
    have hwq := sub_ofReal_ne_zero_of_mem_upperHalfPlaneSet hw q
    have hG0 : (w - p) * (w - r) / (w - q) ≠ 0 := fun h => by
      have := (im_sub_mul_sub_div_sub_pos_iff hq (sub_ne_zero.mp hwq)).mpr hw
      rw [h, zero_im] at this
      exact this.false
    have hl : log ((w - p) * (w - r) / (w - q)) = π * ζ := by
      rw [← hΛ, mul_div_cancel₀ _ hπ]
    have hG : (w - p) * (w - r) / (w - q) = cexp (π * ζ) := by
      rw [← exp_log hG0, hl]
    rw [div_eq_iff hwq] at hG
    linear_combination hG
  · intro hQ
    have hwq : w - q ≠ 0 := fun h => by
      have : ((q : ℂ) - p) * ((q : ℂ) - r) ≠ 0 := by
        have : (q - p) * (q - r) ≠ 0 := by nlinarith
        exact_mod_cast this
      exact this (by rw [sub_eq_zero.mp h] at hQ; linear_combination hQ)
    have hG : (w - p) * (w - r) / (w - q) = cexp (π * ζ) := by
      rw [div_eq_iff hwq]
      linear_combination hQ
    have hw : 0 < w.im := (im_sub_mul_sub_div_sub_pos_iff hq (sub_ne_zero.mp hwq)).mp (hG ▸ hη)
    refine ⟨hw, ?_⟩
    rw [hG, log_exp (by rw [im_ofReal_mul]; nlinarith [Real.pi_pos, hζ.1])
      (by rw [im_ofReal_mul]; nlinarith [Real.pi_pos, hζ.2]), mul_div_cancel_left₀ _ hπ]

/-- A root {lean}`w₁` of the quadratic of {name}`inter_preimage_log_sub_mul_sub_div_sub_div_pi` is a
double root, $`w_1 = (p + r + \exp(\pi(\zeta))) - w_1`, exactly when {lean}`ζ` is the image of the
branch point {lean}`q + √((q - p) * (r - q)) * I`. -/
private theorem eq_sub_iff_eq_log_branch {p q r : ℝ} (hq : 0 < (q - p) * (r - q)) {ζ : ℂ}
    (hζ : ζ ∈ {z : ℂ | z.im ∈ Ioo 0 1}) {w₁ : ℂ}
    (hw₁ : w₁ * w₁ - (p + r + cexp (π * ζ)) * w₁ + (p * r + cexp (π * ζ) * q) = 0) :
    w₁ = (p + r + cexp (π * ζ)) - w₁ ↔ ζ = (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π)
      ((q : ℂ) + (√((q - p) * (r - q)) : ℝ) * I) := by
  have hfib := inter_preimage_log_sub_mul_sub_div_sub_div_pi hq hζ
  set η := cexp (π * ζ)
  set ρ : ℝ := √((q - p) * (r - q))
  have hρ : (ρ : ℂ) * ρ = (q - p) * (r - q) := by
    exact_mod_cast Real.mul_self_sqrt hq.le
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hq
  have hw₁H : w₁ ∈ upperHalfPlaneSet ∩
      (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) ⁻¹' {ζ} := by
    rw [hfib]
    exact hw₁
  constructor
  · intro h
    have hfac : (w₁ - q - ρ * I) * (w₁ - q + ρ * I) = 0 := by
      linear_combination (-1 : ℂ) * hw₁ + (w₁ - q) * h + hρ - (ρ : ℂ) * ρ * I_mul_I
    have hne : w₁ - q + ρ * I ≠ 0 := fun h0 => by
      have := congrArg im h0
      simp only [sub_im, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one,
        sub_zero, zero_im] at this
      linarith [hw₁H.1.out, hρ0]
    have hb : w₁ = q + ρ * I := by
      linear_combination (mul_eq_zero.mp hfac).resolve_right hne
    exact hb ▸ hw₁H.2.symm
  · intro h
    have hbH : (q : ℂ) + ρ * I ∈ upperHalfPlaneSet ∩
        (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) ⁻¹' {ζ} :=
      ⟨by simp [upperHalfPlaneSet, hρ0], by simp [h]⟩
    rw [hfib] at hbH
    have hQ := hbH.out
    -- `σ = 2 b`, so the two roots `w₁` and `σ - w₁` are both `b`
    have hσ : p + r + η = 2 * (q + ρ * I) := by
      refine mul_right_cancel₀ (show (ρ : ℂ) * I ≠ 0 from
        mul_ne_zero (ofReal_ne_zero.mpr hρ0.ne') I_ne_zero) ?_
      linear_combination (-1 : ℂ) * hQ + hρ - (ρ : ℂ) * ρ * I_mul_I
    have hroots : (q + ρ * I - w₁) * (q + ρ * I - (p + r + η - w₁)) = 0 := by
      linear_combination hQ - hw₁
    rcases mul_eq_zero.mp hroots with h' | h'
    · linear_combination -hσ - 2 * h'
    · linear_combination hσ + 2 * h'

/-- *The fibres of the double cover.* Let {lean}`q` lie strictly between {lean}`p` and {lean}`r`,
and let $`\Lambda(w) = \log((w - p) \cdot (w - r) / (w - q)) / \pi`. Every point {lean}`ζ` of the
strip $`0 < \operatorname{Im}(z) < 1` has exactly two preimages under $`\Lambda` in the upper
half-plane, except the image of the branch point {lean}`q + √((q - p) * (r - q)) * I`, which has
exactly one. -/
theorem ncard_inter_preimage_log_sub_mul_sub_div_sub_div_pi {p q r : ℝ}
    (hq : 0 < (q - p) * (r - q)) {ζ : ℂ} (hζ : ζ ∈ {z : ℂ | z.im ∈ Ioo 0 1}) :
    (upperHalfPlaneSet ∩ (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) ⁻¹' {ζ}).ncard =
      if ζ = (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π)
          ((q : ℂ) + (√((q - p) * (r - q)) : ℝ) * I) then 1 else 2 := by
  rw [inter_preimage_log_sub_mul_sub_div_sub_div_pi hq hζ]
  set σ : ℂ := p + r + cexp (π * ζ)
  set P : ℂ := p * r + cexp (π * ζ) * q
  -- a root `w₁`; the other root is `σ - w₁`
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (discrim 1 (-σ) P)
  obtain ⟨w₁, hw₁⟩ := exists_quadratic_eq_zero one_ne_zero ⟨s, hs⟩
  have hroot : {w : ℂ | w * w - σ * w + P = 0} = {w₁, σ - w₁} := by
    ext w
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    rw [← sub_eq_zero (a := w) (b := w₁), ← sub_eq_zero (a := w) (b := σ - w₁), ← mul_eq_zero]
    constructor
    · intro h
      linear_combination h - hw₁
    · intro h
      linear_combination h + hw₁
  have hiff := eq_sub_iff_eq_log_branch hq hζ (w₁ := w₁) (by linear_combination hw₁)
  rw [hroot]
  split_ifs with h
  · rw [← hiff.mpr h, pair_eq_singleton, ncard_singleton]
  · exact ncard_pair fun h' => h (hiff.mp h')

/-! ### The fibres over the boundary lines -/

/-- Over a point {lean}`ζ` of a boundary line of the strip, the fibre of
$`w \mapsto \log ((w - p) \cdot (w - r) / (w - q)) / \pi` in the closed upper half-plane with
{lean}`p`, {lean}`q` and {lean}`r` removed consists of the real roots $`t` of
$`(t - p) \cdot (t - r) = \eta \cdot (t - q)`, where
$`\eta = \exp(\pi \operatorname{Re}(\zeta)) \cos(\pi \operatorname{Im}(\zeta))` is the real number
$`\exp(\pi(\zeta))`: the open upper half-plane is sent into the open strip. -/
private theorem inter_preimage_log_sub_mul_sub_div_sub_div_pi_boundary {p q r : ℝ}
    (hq : 0 < (q - p) * (r - q)) {ζ : ℂ} (hζ : ζ.im = 0 ∨ ζ.im = 1) :
    ({w : ℂ | 0 ≤ w.im} \ {(p : ℂ), (q : ℂ), (r : ℂ)}) ∩
        (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) ⁻¹' {ζ} =
      ((↑) : ℝ → ℂ) '' {t : ℝ | (t - p) * (t - r) =
        Real.exp (π * ζ.re) * Real.cos (π * ζ.im) * (t - q)} := by
  set η : ℝ := Real.exp (π * ζ.re) * Real.cos (π * ζ.im)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hπζ : (π * ζ).im = π * ζ.im := by simp
  have hη : cexp (π * ζ) = η := by
    have hsin : Real.sin (π * ζ.im) = 0 := by rcases hζ with h | h <;> simp [h]
    apply Complex.ext <;> simp only [exp_re, exp_im, re_ofReal_mul, im_ofReal_mul, ofReal_re,
      ofReal_im, hsin, mul_zero, η]
  have hlog : log (η : ℂ) = π * ζ := by
    rw [← hη, log_exp] <;> rw [hπζ] <;> rcases hζ with h | h <;>
      simp only [h, mul_zero, mul_one] <;> linarith [Real.pi_pos]
  have hpq : p ≠ q := fun h => by simp [h] at hq
  have hqr : q ≠ r := fun h => by simp [h] at hq
  have hη0 : η ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (by rcases hζ with h | h <;> simp [h])
  ext w
  simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or,
    mem_preimage, mem_image]
  constructor
  · rintro ⟨⟨hw, hwp, hwq, hwr⟩, hΛ⟩
    -- `w` is real, since the open upper half-plane is sent into the open strip
    have hwim : w.im = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) hw
      have := mapsTo_log_sub_mul_sub_div_sub_div_pi hq (mem_ofPred_eq.mpr hpos)
      simp only [mem_ofPred_eq, hΛ] at this
      rcases hζ with h | h <;> simp [h] at this
    have hwre : (w.re : ℂ) = w := RCLike.re_eq_self_of_im_eq_zero hwim
    have hG : (w - p) * (w - r) / (w - q) = η := by
      rw [← exp_log (sub_mul_sub_div_sub_ne_zero hwp hwq hwr), ← exp_log (ofReal_ne_zero.2 hη0),
        hlog]
      congr 1
      linear_combination (div_eq_iff hπ).1 hΛ
    rw [div_eq_iff (sub_ne_zero.2 hwq), ← hwre] at hG
    exact ⟨w.re, by exact_mod_cast hG, hwre⟩
  · rintro ⟨t, ht, rfl⟩
    have htq : (t : ℂ) ≠ q := fun h => by
      rw [ofReal_inj.1 h] at ht
      exact (mul_ne_zero (sub_ne_zero.2 hpq.symm) (sub_ne_zero.2 hqr)) (by simpa using ht)
    have htp : (t : ℂ) ≠ p := fun h => by
      rw [ofReal_inj.1 h] at ht
      exact (mul_ne_zero hη0 (sub_ne_zero.2 hpq)) (by simpa using ht.symm)
    have htr : (t : ℂ) ≠ r := fun h => by
      rw [ofReal_inj.1 h] at ht
      exact (mul_ne_zero hη0 (sub_ne_zero.2 hqr.symm)) (by simpa using ht.symm)
    refine ⟨⟨by simp, htp, htq, htr⟩, ?_⟩
    rw [div_eq_of_eq_mul (sub_ne_zero.2 htq)
      (show ((t : ℂ) - p) * ((t : ℂ) - r) = (η : ℂ) * ((t : ℂ) - q) by exact_mod_cast ht), hlog,
      mul_div_cancel_left₀ _ hπ]

/-- For $`p < q < r` and $`\eta \ne 0`, the equation $`(t - p) \cdot (t - r) = \eta \cdot (t - q)`
has exactly two real roots $`t_1` and $`t_2`, the interval between {lean}`p` and $`t_1` avoiding
{lean}`q` and {lean}`r` and the interval between {lean}`r` and $`t_2` avoiding {lean}`p` and
{lean}`q`: for $`\eta > 0` they lie in $`(p, q)` and $`(r, \infty)`, for $`\eta < 0` in
$`(-\infty, p)` and $`(q, r)`. -/
private theorem exists_setOf_sub_mul_sub_eq_mul_sub_eq_pair {p q r η : ℝ} (hpq : p < q)
    (hqr : q < r) (hη : η ≠ 0) :
    ∃ t₁ t₂ : ℝ, t₁ ≠ t₂ ∧ q ∉ uIcc p t₁ ∧ r ∉ uIcc p t₁ ∧ p ∉ uIcc r t₂ ∧ q ∉ uIcc r t₂ ∧
      {t : ℝ | (t - p) * (t - r) = η * (t - q)} = {t₁, t₂} := by
  set Q : ℝ → ℝ := fun t => (t - p) * (t - r) - η * (t - q)
  have hQc : ContinuousOn Q univ := by fun_prop
  have hQ (t : ℝ) : Q t = 0 ↔ (t - p) * (t - r) = η * (t - q) := sub_eq_zero
  -- the roots `s` and `t` of the quadratic `Q` satisfy `t = s` or `t = p + r + η - s`
  have hroot {s t : ℝ} (hs : Q s = 0) (ht : Q t = 0) : t = s ∨ t = p + r + η - s := by
    have : (t - s) * (t - (p + r + η - s)) = 0 := by
      simp only [Q] at hs ht
      linear_combination ht - hs
    exact (mul_eq_zero.1 this).imp sub_eq_zero.1 sub_eq_zero.1
  have hpair {t₁ t₂ : ℝ} (h₁ : Q t₁ = 0) (h₂ : Q t₂ = 0) (hne : t₁ ≠ t₂) :
      {t : ℝ | (t - p) * (t - r) = η * (t - q)} = {t₁, t₂} := by
    ext t
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ← hQ]
    refine ⟨fun ht => (hroot h₁ ht).imp_right fun h => ?_, by rintro (rfl | rfl) <;> assumption⟩
    exact h.trans ((hroot h₁ h₂).resolve_left hne.symm).symm
  have hnot {a b c : ℝ} (h : ¬(a ≤ b ∧ b ≤ c) ∧ ¬(c ≤ b ∧ b ≤ a)) : b ∉ uIcc a c := by
    rw [mem_uIcc]
    tauto
  rcases hη.lt_or_gt with hη | hη
  · -- for `η < 0` the roots lie in `(p + η, p)` and `(q, r)`
    obtain ⟨t₁, ⟨-, h₁'⟩, hQ₁⟩ := intermediate_value_Ioo' (show p + η ≤ p by linarith)
      (hQc.mono (subset_univ _)) (show (0 : ℝ) ∈ Ioo (Q p) (Q (p + η)) by
        constructor <;> simp only [Q] <;> nlinarith)
    obtain ⟨t₂, ⟨h₂, h₂'⟩, hQ₂⟩ := intermediate_value_Ioo hqr.le (hQc.mono (subset_univ _))
      (show (0 : ℝ) ∈ Ioo (Q q) (Q r) by constructor <;> simp only [Q] <;> nlinarith)
    exact ⟨t₁, t₂, by linarith, hnot (by constructor <;> intro <;> linarith),
      hnot (by constructor <;> intro <;> linarith), hnot (by constructor <;> intro <;> linarith),
      hnot (by constructor <;> intro <;> linarith), hpair hQ₁ hQ₂ (by linarith)⟩
  · -- for `η > 0` the roots lie in `(p, q)` and `(r, r + η)`
    obtain ⟨t₁, ⟨h₁, h₁'⟩, hQ₁⟩ := intermediate_value_Ioo' hpq.le (hQc.mono (subset_univ _))
      (show (0 : ℝ) ∈ Ioo (Q q) (Q p) by constructor <;> simp only [Q] <;> nlinarith)
    obtain ⟨t₂, ⟨h₂, -⟩, hQ₂⟩ := intermediate_value_Ioo (show r ≤ r + η by linarith)
      (hQc.mono (subset_univ _)) (show (0 : ℝ) ∈ Ioo (Q r) (Q (r + η)) by
        constructor <;> simp only [Q] <;> nlinarith)
    exact ⟨t₁, t₂, by linarith, hnot (by constructor <;> intro <;> linarith),
      hnot (by constructor <;> intro <;> linarith), hnot (by constructor <;> intro <;> linarith),
      hnot (by constructor <;> intro <;> linarith), hpair hQ₁ hQ₂ (by linarith)⟩

/-- *The fibres over the boundary lines.* Let {lean}`q` lie strictly between {lean}`p` and
{lean}`r`, and let $`\Lambda(w) = \log((w - p) \cdot (w - r) / (w - q)) / \pi`. Every point
{lean}`ζ` of one of the two boundary lines of the strip $`0 \le \operatorname{Im}(z) \le 1` has
exactly two preimages under $`\Lambda` in the closed upper half-plane with {lean}`p`, {lean}`q` and
{lean}`r` removed. They are real and distinct; one of them, $`t_1`, lies on the side of {lean}`p`:
the interval between {lean}`p` and $`t_1` contains neither {lean}`q` nor {lean}`r`; the other,
$`t_2`, lies on the side of {lean}`r`: the interval between {lean}`r` and $`t_2` contains neither
{lean}`p` nor {lean}`q`. -/
theorem exists_inter_preimage_log_sub_mul_sub_div_sub_div_pi_eq_pair {p q r : ℝ}
    (hq : 0 < (q - p) * (r - q)) {ζ : ℂ} (hζ : ζ.im = 0 ∨ ζ.im = 1) :
    ∃ t₁ t₂ : ℝ, t₁ ≠ t₂ ∧ q ∉ uIcc p t₁ ∧ r ∉ uIcc p t₁ ∧ p ∉ uIcc r t₂ ∧ q ∉ uIcc r t₂ ∧
      ({w : ℂ | 0 ≤ w.im} \ {(p : ℂ), (q : ℂ), (r : ℂ)}) ∩
          (fun w : ℂ => log ((w - p) * (w - r) / (w - q)) / π) ⁻¹' {ζ} =
        {(t₁ : ℂ), (t₂ : ℂ)} := by
  rw [inter_preimage_log_sub_mul_sub_div_sub_div_pi_boundary hq hζ]
  have hη : Real.exp (π * ζ.re) * Real.cos (π * ζ.im) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (by rcases hζ with h | h <;> simp [h])
  rcases mul_pos_iff.1 hq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨t₁, t₂, hne, h₁, h₂, h₃, h₄, hset⟩ :=
      exists_setOf_sub_mul_sub_eq_mul_sub_eq_pair (p := p) (q := q) (r := r) (by linarith)
        (by linarith) hη
    exact ⟨t₁, t₂, hne, h₁, h₂, h₃, h₄, by rw [hset, image_pair]⟩
  · -- for `r < q < p` exchange the roles of `p` and `r`
    obtain ⟨t₂, t₁, hne, h₁, h₂, h₃, h₄, hset⟩ :=
      exists_setOf_sub_mul_sub_eq_mul_sub_eq_pair (p := r) (q := q) (r := p) (by linarith)
        (by linarith) hη
    refine ⟨t₁, t₂, hne.symm, h₄, h₃, h₂, h₁, ?_⟩
    have hswap : {t : ℝ | (t - p) * (t - r) = Real.exp (π * ζ.re) * Real.cos (π * ζ.im) * (t - q)} =
        {t : ℝ | (t - r) * (t - p) = Real.exp (π * ζ.re) * Real.cos (π * ζ.im) * (t - q)} := by
      ext t
      simp only [mem_ofPred_eq, mul_comm (t - p)]
    rw [hswap, hset, image_pair, pair_comm]

end TauCeti
