/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.IterateContraction
import TauCeti.MeasureTheory.Measure.ResolventTransform.Ward
import scripts.DocRoles

set_option doc.verso true

/-!
# The Pastur equation

Let $`\nu` be a finite measure on $`\mathbb{R}`, $`t \ge 0` and $`z` in the upper half-plane. The
*Pastur equation* asks for $`m` in the upper half-plane with

$`m = \int (x - z - t m)^{-1} \, d\nu(x)`, that is, $`m = m_{\nu}(z + t m)`,

where $`m_{\nu}` is the resolvent transform {name}`MeasureTheory.resolventTransform` of $`\nu`.
When $`\nu` is the limiting spectral law of deterministic Hermitian matrices $`D_n`, the resolvent
transform of the limiting spectral law of the deformed Wigner matrices $`D_n + \sqrt{t} H_n`, that
is, of the free convolution of $`\nu` with the semicircle law of variance $`t`, solves it (Pastur
1972). This file proves that the solution is unique and, for a nonzero finite measure, that it
exists and is the limit of the fixed-point iteration $`m \mapsto m_{\nu}(z + t m)` from any point
of the closed upper half-plane. For $`t = 0` the solution is $`m_{\nu}(z)`, and for
$`\nu = \delta_a` the equation is the quadratic equation $`t m^2 + (z - a) m + 1 = 0` of the
semicircle law of centre $`a` and variance $`t`, whose transform is therefore the unique solution.

Write $`w = z + t m` and $`J(w) = \int |x - w|^{-2} \, d\nu(x)`. By the Ward identity
$`\operatorname{Im} m_{\nu}(w) = \operatorname{Im} w J(w)`
({name}`MeasureTheory.im_resolventTransform_eq_mul_integral_sq_norm_resolvent`), a solution has
$`\operatorname{Im} m = (\operatorname{Im} z + t \operatorname{Im} m) J(w)`, so $`t J(w) < 1` when
$`\operatorname{Im} z > 0`. For two solutions, the resolvent identity gives
$`m_1 - m_2 = t (m_1 - m_2) \int (x - w_1)^{-1} (x - w_2)^{-1} \, d\nu(x)`, and the Cauchy–Schwarz
inequality bounds the integral by $`(J(w_1) J(w_2))^{1/2} < t^{-1}`, so $`m_1 = m_2`.

For existence, the map $`\Phi(m) = m_{\nu}(z + t m)` sends the closed upper half-plane into the
region $`\operatorname{Im} z \, |m|^2 \le \nu(\mathbb{R}) \operatorname{Im} m` of the upper
half-plane, on which $`\operatorname{Im} m \le |m| \le \nu(\mathbb{R}) / \operatorname{Im} z`. The
same two inequalities give
$`|\Phi(m_1) - \Phi(m_2)|^2 \operatorname{Im} m_1 \operatorname{Im} m_2 \le c^2 |m_1 - m_2|^2 \operatorname{Im} \Phi(m_1) \operatorname{Im} \Phi(m_2)`
there, with $`c = t \nu(\mathbb{R}) / ((\operatorname{Im} z)^2 + t \nu(\mathbb{R})) < 1`, so the
iterates converge ({name}`Complex.exists_tendsto_iterate_of_sq_norm_sub_mul_im_le`) and their limit
is a fixed point. Both arguments follow those for Silverstein's equation of sample covariance
matrices in {module -checked}`TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein`.

## Main definitions

* {forward_lean}`TauCeti.Probability.IsPasturSolution ν t z m`: $`m` lies in the upper half-plane
  and solves the Pastur equation $`m = m_{\nu}(z + t m)`.

## Main results

* {forward}`TauCeti.Probability.IsPasturSolution.eq_integral_inv_sub`: the equation in the form
  $`m = \int (x - z - t m)^{-1} \, d\nu(x)`.
* {forward}`TauCeti.Probability.IsPasturSolution.im_eq`: the imaginary part of the equation.
* {forward}`TauCeti.Probability.IsPasturSolution.mul_integral_sq_norm_resolvent_lt_one`: the strict
  bound $`t \int |x - z - t m|^{-2} \, d\nu < 1`.
* {forward}`TauCeti.Probability.IsPasturSolution.norm_le`: every solution has
  $`|m| \le \nu(\mathbb{R}) / \operatorname{Im} z`.
* {forward}`TauCeti.Probability.IsPasturSolution.unique`: there is at most one solution.
* {forward}`TauCeti.Probability.existsUnique_isPasturSolution`: for a nonzero finite measure there
  is exactly one solution.
* {forward}`TauCeti.Probability.IsPasturSolution.tendsto_iterate`: the iterates of
  $`m \mapsto m_{\nu}(z + t m)` converge to the solution from any point of the closed upper
  half-plane.
* {forward}`TauCeti.Probability.isPasturSolution_zero_variance_iff`: for $`t = 0` the solution is
  $`m_{\nu}(z)`.
* {forward}`TauCeti.Probability.isPasturSolution_dirac_iff`: for $`\nu = \delta_a` the equation is
  $`t m^2 + (z - a) m + 1 = 0`.
* {forward}`TauCeti.Probability.isPasturSolution_dirac_iff_eq_resolventTransform_semicircleReal`:
  for $`\nu = \delta_a` the solution is the resolvent transform of
  {forward_lean (ns := TauCeti.Probability.IsPasturSolution)}`semicircleReal a t`.

## References

* L. A. Pastur, _On the spectrum of random matrices_, Theoret. and Math. Phys. 10 (1972), 67–74.
* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press, 2010, §5.4.
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped NNReal Topology

namespace TauCeti.Probability

variable {ν : Measure ℝ} {t : ℝ≥0} {z m m₁ m₂ : ℂ}

/-- {lean}`m` solves the _Pastur equation_ for the measure {lean}`ν`, the variance {lean}`t` and the
spectral parameter {lean}`z`: it lies in the upper half-plane and $`m = m_{\nu}(z + t m)`, that is,
$`m = \int (x - z - t m)^{-1} \, d\nu(x)`. For deterministic Hermitian matrices $`D_n` with limiting
spectral law {lean}`ν`, the resolvent transform of the limiting spectral law of
$`D_n + \sqrt{t} H_n`, with $`H_n` a Wigner matrix, solves it (Pastur 1972). -/
@[mk_iff]
structure IsPasturSolution (ν : Measure ℝ) (t : ℝ≥0) (z m : ℂ) : Prop where
  /-- The solution lies in the upper half-plane. -/
  im_pos : 0 < m.im
  /-- The Pastur equation. -/
  eq_resolventTransform : m = resolventTransform ν (z + t * m)

/-- The imaginary part of {lean}`z + t * m` is $`\operatorname{Im} z + t \operatorname{Im} m`. -/
private lemma im_add_mul (z m : ℂ) (t : ℝ≥0) : (z + t * m).im = z.im + t * m.im := by
  simp

/-- For $`\operatorname{Im} z > 0` and $`\operatorname{Im} m \ge 0`, the point {lean}`z + t * m`
lies in the upper half-plane. -/
private lemma im_add_mul_pos (hz : 0 < z.im) (hm : 0 ≤ m.im) : 0 < (z + t * m).im := by
  rw [im_add_mul]
  positivity

namespace IsPasturSolution

/-- The Pastur equation in integral form: $`m = \int (x - z - t m)^{-1} \, d\nu(x)`. -/
theorem eq_integral_inv_sub (h : IsPasturSolution ν t z m) :
    m = ∫ x, ((x : ℂ) - z - t * m)⁻¹ ∂ν := by
  conv_lhs => rw [h.eq_resolventTransform, resolventTransform_apply]
  simp_rw [Complex.resolvent_real_eq_inv, sub_add_eq_sub_sub]

variable [IsFiniteMeasure ν]

/-- The imaginary part of the Pastur equation:
$`\operatorname{Im} m = (\operatorname{Im} z + t \operatorname{Im} m) \int |x - z - t m|^{-2} \, d\nu(x)`.
-/
theorem im_eq (h : IsPasturSolution ν t z m) :
    m.im = (z.im + t * m.im) * ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν := by
  conv_lhs => rw [h.eq_resolventTransform]
  rw [im_resolventTransform_eq_mul_integral_sq_norm_resolvent, im_add_mul]

/-- At a solution with $`\operatorname{Im} z > 0`, $`t \int |x - z - t m|^{-2} \, d\nu(x) < 1`. -/
theorem mul_integral_sq_norm_resolvent_lt_one (h : IsPasturSolution ν t z m) (hz : 0 < z.im) :
    t * ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν < 1 := by
  have hw : 0 < z.im + t * m.im := by have := h.im_pos; positivity
  set J := ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν
  -- By the imaginary part of the equation, `(t J - 1) (Im z + t Im m) = -Im z < 0`.
  have key : ((t : ℝ) * J - 1) * (z.im + t * m.im) = -z.im := by
    linear_combination -(t : ℝ) * h.im_eq
  by_contra hc
  have := mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) hw.le
  linarith

/-- For $`\operatorname{Im} z > 0`, every solution of the Pastur equation satisfies
$`|m| \le \nu(\mathbb{R}) / \operatorname{Im} z`. -/
theorem norm_le (h : IsPasturSolution ν t z m) (hz : 0 < z.im) :
    ‖m‖ ≤ ν.real Set.univ / z.im := by
  have hw := im_add_mul_pos (t := t) hz h.im_pos.le
  have hle := norm_resolventTransform_le (μ := ν) hw.ne'
  rw [← h.eq_resolventTransform, abs_of_pos hw, inv_mul_eq_div] at hle
  refine hle.trans (div_le_div_of_nonneg_left measureReal_nonneg hz ?_)
  rw [im_add_mul]
  have := h.im_pos
  nlinarith [t.coe_nonneg]

/-- _Uniqueness of the solution of the Pastur equation_: for a finite measure {lean}`ν`, $`t \ge 0`
and {lean}`z` in the upper half-plane, the equation $`m = \int (x - z - t m)^{-1} \, d\nu(x)` has at
most one solution $`m` in the upper half-plane. -/
theorem unique (h₁ : IsPasturSolution ν t z m₁) (h₂ : IsPasturSolution ν t z m₂)
    (hz : 0 < z.im) : m₁ = m₂ := by
  by_contra hne
  have hw₁ := im_add_mul_pos (t := t) hz h₁.im_pos.le
  have hw₂ := im_add_mul_pos (t := t) hz h₂.im_pos.le
  set I := ∫ x, resolvent (z + t * m₁) x * resolvent (z + t * m₂) x ∂ν
  -- Subtracting the two equations gives `1 = t ∫ (x - w₁)⁻¹ (x - w₂)⁻¹ dν(x)`.
  have hone : 1 = (t : ℂ) * I := by
    have h : (m₁ - m₂) * (1 - t * I) = 0 := by
      have e := resolventTransform_sub_resolventTransform (μ := ν) hw₁.ne' hw₂.ne'
      rw [← h₁.eq_resolventTransform, ← h₂.eq_resolventTransform] at e
      linear_combination e
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  -- Bound the right side by the Cauchy–Schwarz inequality.
  have ha₁ := h₁.mul_integral_sq_norm_resolvent_lt_one hz
  have ha₂ := h₂.mul_integral_sq_norm_resolvent_lt_one hz
  have hb₂ : 0 ≤ t * ∫ x, ‖resolvent (z + t * m₂) x‖ ^ 2 ∂ν := by
    have := integral_nonneg (μ := ν) fun x : ℝ ↦ sq_nonneg ‖resolvent (z + t * m₂) x‖
    positivity
  have hsq : (1 : ℝ) ≤ (t * ∫ x, ‖resolvent (z + t * m₁) x‖ ^ 2 ∂ν) *
      (t * ∫ x, ‖resolvent (z + t * m₂) x‖ ^ 2 ∂ν) := by
    have hCS := norm_integral_resolvent_mul_resolvent_sq_le (μ := ν) hw₁.ne' hw₂.ne'
    have hn : ‖(t : ℂ) * I‖ ^ 2 = (t : ℝ) ^ 2 * ‖I‖ ^ 2 := by simp [mul_pow]
    calc (1 : ℝ) = ‖(t : ℂ) * I‖ ^ 2 := by rw [← hone, norm_one, one_pow]
      _ ≤ _ := by rw [hn]; nlinarith [mul_le_mul_of_nonneg_left hCS (sq_nonneg (t : ℝ))]
  nlinarith [mul_nonneg (sub_nonneg.2 ha₁.le) hb₂]

end IsPasturSolution

/-! ### Existence by iteration -/

section Existence

variable [IsFiniteMeasure ν]

/-- For $`\operatorname{Im} z > 0`, the map $`m \mapsto m_{\nu}(z + t m)` sends the closed upper
half-plane into the region $`\operatorname{Im} z \, |m|^2 \le \nu(\mathbb{R}) \operatorname{Im} m`
of the upper half-plane. -/
private lemma mapsTo_region (hν : ν ≠ 0) (hz : 0 < z.im) (hm : 0 ≤ m.im) :
    0 < (resolventTransform ν (z + t * m)).im ∧
      z.im * ‖resolventTransform ν (z + t * m)‖ ^ 2 ≤
        ν.real Set.univ * (resolventTransform ν (z + t * m)).im := by
  have hw := im_add_mul_pos (t := t) hz hm
  refine ⟨im_resolventTransform_pos hν hw, le_trans ?_ (mul_sq_norm_resolventTransform_le_mul_im
    hw.le)⟩
  gcongr
  rw [im_add_mul]
  have : 0 ≤ (t : ℝ) * m.im := by positivity
  linarith

/-- The contraction estimate for $`\Phi(m) = m_{\nu}(z + t m)`: for {lean}`m₁`, {lean}`m₂` in the
closed upper half-plane,
$`|\Phi(m_1) - \Phi(m_2)|^2 \operatorname{Im} m_1 \operatorname{Im} m_2 \le |m_1 - m_2|^2 (t \operatorname{Im} m_1 J_1) (t \operatorname{Im} m_2 J_2)`,
where $`J_i = \int |x - z - t m_i|^{-2} \, d\nu(x)`. -/
private lemma sq_norm_sub_mul_le (hz : 0 < z.im) (hm₁ : 0 ≤ m₁.im) (hm₂ : 0 ≤ m₂.im) :
    ‖resolventTransform ν (z + t * m₁) - resolventTransform ν (z + t * m₂)‖ ^ 2 *
        (m₁.im * m₂.im) ≤
      ‖m₁ - m₂‖ ^ 2 * ((t * (m₁.im * ∫ x, ‖resolvent (z + t * m₁) x‖ ^ 2 ∂ν)) *
        (t * (m₂.im * ∫ x, ‖resolvent (z + t * m₂) x‖ ^ 2 ∂ν))) := by
  have hw₁ := im_add_mul_pos (t := t) hz hm₁
  have hw₂ := im_add_mul_pos (t := t) hz hm₂
  rw [resolventTransform_sub_resolventTransform hw₁.ne' hw₂.ne', add_sub_add_left_eq_sub,
    ← mul_sub, norm_mul, norm_mul, Complex.norm_of_nonneg t.coe_nonneg]
  have hCS := norm_integral_resolvent_mul_resolvent_sq_le (μ := ν) hw₁.ne' hw₂.ne'
  have h0 : 0 ≤ (t : ℝ) ^ 2 * ‖m₁ - m₂‖ ^ 2 * (m₁.im * m₂.im) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hCS h0]

/-- On the region $`\operatorname{Im} z \, |m|^2 \le \nu(\mathbb{R}) \operatorname{Im} m`, the
factor $`t \operatorname{Im} m \, J` of the contraction estimate is at most
$`c \operatorname{Im} \Phi(m)`, where $`c = t B / (\operatorname{Im} z + t B) < 1` and
$`B = \nu(\mathbb{R}) / \operatorname{Im} z`. -/
private lemma mul_im_mul_integral_le (hz : 0 < z.im)
    (hP : z.im * ‖m‖ ^ 2 ≤ ν.real Set.univ * m.im) :
    t * (m.im * ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν) ≤
      t * (ν.real Set.univ / z.im) / (z.im + t * (ν.real Set.univ / z.im)) *
        (resolventTransform ν (z + t * m)).im := by
  have hB : m.im ≤ ν.real Set.univ / z.im :=
    Complex.im_le_div_of_mul_sq_norm_le_mul_im hz measureReal_nonneg hP
  have hJ : 0 ≤ ∫ x, ‖resolvent (z + t * m) x‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hD : 0 ≤ (t : ℝ) * (ν.real Set.univ / z.im) :=
    mul_nonneg t.coe_nonneg (div_nonneg measureReal_nonneg hz.le)
  rw [im_resolventTransform_eq_mul_integral_sq_norm_resolvent, im_add_mul, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  set D := (t : ℝ) * (ν.real Set.univ / z.im)
  have : (t : ℝ) * m.im ≤ D := mul_le_mul_of_nonneg_left hB t.coe_nonneg
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hz.le hJ)
  nlinarith

/-- The iterates of $`m \mapsto m_{\nu}(z + t m)` from a point of the closed upper half-plane
converge to a solution of the Pastur equation. -/
private lemma exists_tendsto_iterate (hν : ν ≠ 0) (hz : 0 < z.im) {m₀ : ℂ} (hm₀ : 0 ≤ m₀.im) :
    ∃ m, IsPasturSolution ν t z m ∧
      Tendsto (fun n ↦ (fun w ↦ resolventTransform ν (z + t * w))^[n] m₀) atTop (𝓝 m) := by
  set Φ : ℂ → ℂ := fun w ↦ resolventTransform ν (z + t * w)
  set M := ν.real Set.univ
  set S : Set ℂ := {w | 0 < w.im ∧ z.im * ‖w‖ ^ 2 ≤ M * w.im}
  have hS : Set.MapsTo Φ S S := fun w hw ↦ mapsTo_region hν hz hw.1.le
  have him (w : ℂ) (hw : w ∈ S) : 0 < w.im ∧ w.im ≤ M / z.im :=
    ⟨hw.1, Complex.im_le_div_of_mul_sq_norm_le_mul_im hz measureReal_nonneg hw.2⟩
  set c := t * (M / z.im) / (z.im + t * (M / z.im))
  have hc₀ : 0 ≤ c := by positivity
  have hc₁ : c < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hf (a : ℂ) (ha : a ∈ S) (b : ℂ) (hb : b ∈ S) :
      ‖Φ a - Φ b‖ ^ 2 * (a.im * b.im) ≤ c ^ 2 * ‖a - b‖ ^ 2 * ((Φ a).im * (Φ b).im) := by
    have hfa := mul_im_mul_integral_le (t := t) hz ha.2
    have hfb := mul_im_mul_integral_le (t := t) hz hb.2
    have h0 : 0 ≤ (t : ℝ) * (b.im * ∫ x, ‖resolvent (z + t * b) x‖ ^ 2 ∂ν) := by
      have := integral_nonneg (μ := ν) fun x : ℝ ↦ sq_nonneg ‖resolvent (z + t * b) x‖
      have := hb.1.le
      positivity
    calc _ ≤ _ := sq_norm_sub_mul_le hz ha.1.le hb.1.le
      _ ≤ ‖a - b‖ ^ 2 * ((c * (Φ a).im) * (c * (Φ b).im)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hfa hfb h0 (mul_nonneg hc₀ (hS ha).1.le))
            (sq_nonneg _)
      _ = _ := by ring
  -- Start the iteration at `Φ m₀ ∈ S`.
  have hstart : Φ m₀ ∈ S := mapsTo_region hν hz hm₀
  obtain ⟨m, hm⟩ := Complex.exists_tendsto_iterate_of_sq_norm_sub_mul_im_le hS him
    (by rwa [abs_of_nonneg hc₀]) hf hstart
  have hlim : Tendsto (fun n ↦ Φ^[n] m₀) atTop (𝓝 m) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simpa only [Function.iterate_succ_apply] using hm
  -- The limit lies in the closed upper half-plane, so `Φ` is continuous there.
  have hmim : 0 ≤ m.im := ge_of_tendsto' ((continuous_im.tendsto m).comp hm)
    fun n ↦ (hS.iterate n hstart).1.le
  have hw := im_add_mul_pos (t := t) hz hmim
  have hcont : ContinuousAt Φ m := by
    have : ContinuousAt (fun w : ℂ ↦ z + t * w) m := by fun_prop
    exact ContinuousAt.comp (g := resolventTransform ν)
      (continuousAt_resolventTransform_of_im_ne_zero hw.ne') this
  have hfix : Φ m = m := by
    refine tendsto_nhds_unique ?_ ((tendsto_add_atTop_iff_nat 1).2 hlim)
    simp_rw [Function.iterate_succ_apply']
    exact hcont.tendsto.comp hlim
  refine ⟨m, ⟨?_, hfix.symm⟩, hlim⟩
  rw [← hfix]
  exact im_resolventTransform_pos hν hw

/-- _Existence of the solution of the Pastur equation_: for a nonzero finite measure {lean}`ν`,
$`t \ge 0` and {lean}`z` in the upper half-plane, the equation
$`m = \int (x - z - t m)^{-1} \, d\nu(x)` has a solution $`m` in the upper half-plane. -/
theorem exists_isPasturSolution (hν : ν ≠ 0) (hz : 0 < z.im) : ∃ m, IsPasturSolution ν t z m :=
  let ⟨m, hm, _⟩ := exists_tendsto_iterate (t := t) hν hz (m₀ := 0) le_rfl
  ⟨m, hm⟩

/-- _Existence and uniqueness for the Pastur equation_: for a nonzero finite measure {lean}`ν`,
$`t \ge 0` and {lean}`z` in the upper half-plane, the equation
$`m = \int (x - z - t m)^{-1} \, d\nu(x)` has exactly one solution in the upper half-plane. -/
theorem existsUnique_isPasturSolution (hν : ν ≠ 0) (hz : 0 < z.im) :
    ∃! m, IsPasturSolution ν t z m :=
  let ⟨m, hm⟩ := exists_isPasturSolution (t := t) hν hz
  ⟨m, hm, fun _ h ↦ h.unique hm hz⟩

/-- From any point of the closed upper half-plane, the iterates of $`m \mapsto m_{\nu}(z + t m)`
converge to the solution of the Pastur equation. -/
theorem IsPasturSolution.tendsto_iterate (h : IsPasturSolution ν t z m) (hz : 0 < z.im)
    {m₀ : ℂ} (hm₀ : 0 ≤ m₀.im) :
    Tendsto (fun n ↦ (fun w ↦ resolventTransform ν (z + t * w))^[n] m₀) atTop (𝓝 m) := by
  have hν : ν ≠ 0 := by
    rintro rfl
    have h₀ := h.eq_resolventTransform
    rw [resolventTransform_zero_measure, Pi.zero_apply] at h₀
    simpa [h₀] using h.im_pos
  obtain ⟨m', hm', hlim⟩ := exists_tendsto_iterate (t := t) hν hz hm₀
  rwa [hm'.unique h hz] at hlim

end Existence

/-! ### Special cases -/

/-- For $`t = 0` the Pastur equation reduces to $`m = m_{\nu}(z)`: for a nonzero finite measure and
{lean}`z` in the upper half-plane, its solution is the resolvent transform of {lean}`ν`. -/
theorem isPasturSolution_zero_variance_iff [IsFiniteMeasure ν] (hν : ν ≠ 0) (hz : 0 < z.im) :
    IsPasturSolution ν 0 z m ↔ m = resolventTransform ν z := by
  simp only [isPasturSolution_iff, NNReal.coe_zero, ofReal_zero, zero_mul, add_zero]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rw [h]
  exact im_resolventTransform_pos hν hz

/-- For $`\nu = \delta_a`, the Pastur equation is the quadratic equation
$`t m^2 + (z - a) m + 1 = 0` of the semicircle law of centre {lean}`a` and variance {lean}`t`. -/
theorem isPasturSolution_dirac_iff (a : ℝ) :
    IsPasturSolution (Measure.dirac a) t z m ↔
      0 < m.im ∧ (t : ℂ) * (m * m) + (z - a) * m + 1 = 0 := by
  simp only [isPasturSolution_iff, resolventTransform_dirac, Complex.resolvent_real_eq_inv]
  refine and_congr_right fun hm ↦ ⟨fun h ↦ ?_, fun h ↦ eq_inv_of_mul_eq_one_left ?_⟩
  · have hd : (a : ℂ) - (z + t * m) ≠ 0 := by
      intro hd
      rw [hd, inv_zero] at h
      simp [h] at hm
    have h' := mul_inv_cancel₀ hd
    rw [← h] at h'
    linear_combination -h'
  · linear_combination -h

/-- For $`\nu = \delta_a` and {lean}`z` in the upper half-plane, the unique solution of the Pastur
equation is the resolvent transform of the semicircle law {lean}`semicircleReal a t`. -/
@[simp]
theorem isPasturSolution_dirac_iff_eq_resolventTransform_semicircleReal (a : ℝ) (hz : 0 < z.im) :
    IsPasturSolution (Measure.dirac a) t z m ↔ m = resolventTransform (semicircleReal a t) z := by
  rw [isPasturSolution_dirac_iff, eq_resolventTransform_semicircleReal_iff hz]

end TauCeti.Probability
