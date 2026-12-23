/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Winding.CrossingValue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The crossing value of the real winding integrand for a twice-differentiable curve

Hungerbühler–Wasem Proposition 2.3 states that the real winding integrand of a plane curve
$`\Lambda = x + i y` about a point it passes through stays _bounded_: at a crossing parameter
$`\tilde{t}` the apparently singular quotient $`(x \dot{y} - y \dot{x}) / (x^2 + y^2)` converges,
with limit $`\tfrac{1}{2} k_{\Lambda}(\tilde{t}) |\dot{\Lambda}(\tilde{t})|`, half the signed
curvature times the speed.

{name (full := TauCeti.Contour.tendsto_realWindingIntegrand_at_crossing)}`Contour.tendsto_realWindingIntegrand_at_crossing`
already delivers that limit from two Peano expansions with abstract coefficients $`L` (velocity) and
$`A` (acceleration). This file discharges those expansions from the differentiability of $`\gamma`
alone, and so states the crossing value in the explicit second-derivative form

$`(\dot{x} \ddot{y} - \dot{y} \ddot{x}) / (2 (\dot{x}^2 + \dot{y}^2))`,
$`\dot{x} + i \dot{y} = \gamma'(t_0)`, $`\ddot{x} + i \ddot{y} = \gamma''(t_0)`.

That explicit expression _is_ $`\tfrac{1}{2} k_{\Lambda}(t_0) |\dot{\Lambda}(t_0)|`; it is stated
this way because Mathlib carries no signed-curvature API for plane curves to cite, so there is no
$`k_{\Lambda}` to name. The regularity is pinned per part: the crossing value needs the second
derivative at $`t_0` (the $`C^2` half of Prop 2.3), whereas the boundedness that the residue theorem
consumes needs only $`C^{1,1}`.

## Main results

* {forward (full := TauCeti.Contour.tendsto_realWindingIntegrand_at_crossing_of_hasDerivAt_deriv)}`Contour.tendsto_realWindingIntegrand_at_crossing_of_hasDerivAt_deriv`
  — the crossing value for a curve that is differentiable near $`t_0` and whose derivative is
  differentiable at $`t_0`, stated with the acceleration $`A` supplied by the statement that
  $`\operatorname{deriv}(\gamma)` has derivative $`A` at $`t_0` ({name}`HasDerivAt`).
* {forward (full := TauCeti.Contour.tendsto_realWindingIntegrand_at_crossing_of_contDiffAt)}`Contour.tendsto_realWindingIntegrand_at_crossing_of_contDiffAt`
  — the same limit under a $`C^2` hypothesis, with the acceleration read off as
  $`\operatorname{deriv}(\operatorname{deriv}(\gamma), t_0)`.
* {forward (full := TauCeti.Contour.tendsto_realWindingIntegrand_circleMap_crossing)}`Contour.tendsto_realWindingIntegrand_circleMap_crossing`
  — the value $`\tfrac{1}{2}` at every point of a circle, the smooth-crossing check
  ($`\tfrac{1}{2} \cdot |r|^{-1} \cdot |r|`) of the formula above.

The second-order chord expansion behind the first result is obtained from Mathlib's mean-value
engine {name}`Convex.isLittleO_pow_succ_real`, the same lemma Mathlib's
{name (scope := "Mathlib.Analysis.Calculus.Taylor")}`taylor_isLittleO` runs on; it is proved here
for the weaker "twice differentiable at $`t_0`" hypothesis rather than assumed from $`C^2`.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Proposition 2.3.
-/

public section

noncomputable section

namespace TauCeti.Contour

open Asymptotics Complex Filter Topology

variable {γ : ℝ → ℂ} {t₀ : ℝ} {A : ℂ}

-- The second-order remainder `γ t - γ t₀ - (t - t₀) · L - (t - t₀)² · A / 2` differentiates to
-- `deriv γ t - L - (t - t₀) · A`. Only differentiability of `γ` at the single point is used: no
-- neighbourhood, no second derivative, and `L`, `A` are arbitrary.
private theorem hasDerivAt_chordRemainder {D L : ℂ} {t : ℝ} (hγt : HasDerivAt γ D t) :
    HasDerivAt (fun s : ℝ ↦ γ s - γ t₀ - ((s - t₀ : ℝ) : ℂ) * L
        - ((s - t₀ : ℝ) : ℂ) ^ 2 * (A / 2))
      (D - L - ((t - t₀ : ℝ) : ℂ) * A) t := by
  have hu : HasDerivAt (fun x : ℝ ↦ ((x - t₀ : ℝ) : ℂ)) 1 t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).ofReal_comp)
  refine (((hγt.sub_const (γ t₀)).sub (hu.mul_const L)).sub
    ((hu.pow 2).mul_const (A / 2))).congr_deriv ?_
  push_cast
  ring

-- A little-o against the real power `(t - t₀) ^ (1 + 1)` is one against the complex-coerced
-- square, since the two comparison functions have equal norms pointwise.
private theorem isLittleO_ofReal_sq_of_isLittleO_pow {F : ℝ → ℂ} {l : Filter ℝ}
    (h : F =o[l] fun t ↦ (t - t₀) ^ (1 + 1)) :
    F =o[l] fun t ↦ ((t - t₀ : ℝ) : ℂ) ^ 2 := by
  have hnorm : ∀ t : ℝ, ‖(t - t₀) ^ (1 + 1)‖ = ‖((t - t₀ : ℝ) : ℂ) ^ 2‖ := fun t ↦ by
    rw [norm_pow, norm_pow, Complex.norm_real]
  rw [← isLittleO_norm_right] at h ⊢
  exact h.congr' EventuallyEq.rfl (Eventually.of_forall hnorm)

-- Divide a second-order estimate by the square: if `G` agrees with `(t - t₀)² · c` to higher
-- order, its quotient by `(t - t₀)²` tends to `c` along the punctured neighbourhood.
private theorem tendsto_div_ofReal_sq_of_isLittleO {G : ℝ → ℂ} {c : ℂ}
    (h : (fun t ↦ G t - ((t - t₀ : ℝ) : ℂ) ^ 2 * c) =o[𝓝 t₀] fun t ↦ ((t - t₀ : ℝ) : ℂ) ^ 2) :
    Tendsto (fun t ↦ G t / ((t - t₀ : ℝ) : ℂ) ^ 2) (𝓝[≠] t₀) (𝓝 c) := by
  have hshift := (h.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {t₀}ᶜ))).add_const c
  rw [zero_add] at hshift
  refine hshift.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hτ : ((t - t₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ht
  field_simp
  ring

/-- The second-order chord expansion at {lean}`t₀`: if {lean}`γ` is differentiable near {lean}`t₀`
and its derivative has derivative {lean}`A` at {lean}`t₀`, then the chord $`\gamma t - \gamma t_0`
differs from its first-order part by $`(t - t_0)^2 \cdot A / 2` to leading order.

The proof feeds the first-order expansion of {lean}`deriv γ` at {lean}`t₀` into Mathlib's mean-value
estimate {name}`Convex.isLittleO_pow_succ_real` on a ball around {lean}`t₀`. -/
private theorem tendsto_chord_secondOrder
    (hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t) (hA : HasDerivAt (deriv γ) A t₀) :
    Tendsto (fun t ↦ (γ t - γ t₀ - ((t - t₀ : ℝ) : ℂ) * deriv γ t₀) / ((t - t₀ : ℝ) : ℂ) ^ 2)
      (𝓝[≠] t₀) (𝓝 (A / 2)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hdiff
  set V : Set ℝ := Metric.ball t₀ δ
  have hVopen : IsOpen V := Metric.isOpen_ball
  have ht₀V : t₀ ∈ V := Metric.mem_ball_self hδ
  set L : ℂ := deriv γ t₀ with hLdef
  -- The second-order remainder and its derivative.
  set F : ℝ → ℂ :=
    fun t ↦ γ t - γ t₀ - ((t - t₀ : ℝ) : ℂ) * L - ((t - t₀ : ℝ) : ℂ) ^ 2 * (A / 2) with hF
  set F' : ℝ → ℂ := fun t ↦ deriv γ t - L - ((t - t₀ : ℝ) : ℂ) * A with hF'
  have hff' : ∀ t ∈ V, HasDerivWithinAt F (F' t) V t := fun t ht => by
    simpa only [hF, hF'] using
      (hasDerivAt_chordRemainder (hball (Metric.mem_ball.1 ht)).hasDerivAt).hasDerivWithinAt
  have hFo : F' =o[𝓝[V] t₀] fun t ↦ (t - t₀) ^ 1 := by
    have hlit := hasDerivAt_iff_isLittleO.1 hA
    refine (hlit.mono nhdsWithin_le_nhds).congr' ?_ (Eventually.of_forall fun t ↦ ?_)
    · filter_upwards with t
      simp [hF', hLdef, Complex.real_smul]
    · simp
  have hmain := (convex_ball t₀ δ).isLittleO_pow_succ_real ht₀V hff' hFo
  have hFt₀ : F t₀ = 0 := by simp [hF]
  rw [hFt₀, hVopen.nhdsWithin_eq ht₀V] at hmain
  simp only [sub_zero] at hmain
  -- Move the comparison to the complex square, then divide by it.
  exact tendsto_div_ofReal_sq_of_isLittleO (isLittleO_ofReal_sq_of_isLittleO_pow hmain)

/-- *Hungerbühler–Wasem Proposition 2.3, crossing value, in second-derivative form.* Let {lean}`γ`
be differentiable near {lean}`t₀`, with {lean}`deriv γ` differentiable at {lean}`t₀` with derivative
{lean}`A`, and let the velocity {lean}`deriv γ t₀` be nonzero (the immersion condition). At the
crossing {lean}`γ t₀ = z₀` the real winding integrand converges,

$`(x \dot{y} - y \dot{x}) / (x^2 + y^2) \to (\dot{x} \ddot{y} - \dot{y} \ddot{x}) / (2 (\dot{x}^2 + \dot{y}^2))`,

with $`x + i y = \gamma - z_0`, $`\dot{x} + i \dot{y} = \operatorname{deriv}(\gamma, t_0)` and
$`\ddot{x} + i \ddot{y} = A`. The limit is $`\tfrac{1}{2} k_{\gamma}(t_0) |\dot{\gamma}(t_0)|`, half
the signed curvature times the speed, written out explicitly because Mathlib has no signed-curvature
API to cite. -/
theorem tendsto_realWindingIntegrand_at_crossing_of_hasDerivAt_deriv {z₀ : ℂ} (hcross : γ t₀ = z₀)
    (hL : deriv γ t₀ ≠ 0) (hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t)
    (hA : HasDerivAt (deriv γ) A t₀) :
    Tendsto (fun t ↦ realWindingIntegrand (γ t - z₀) (deriv γ t)) (𝓝[≠] t₀)
      (𝓝 (((deriv γ t₀).re * A.im - (deriv γ t₀).im * A.re) /
        (2 * ((deriv γ t₀).re ^ 2 + (deriv γ t₀).im ^ 2)))) := by
  have hden : (2 : ℝ) * ((deriv γ t₀).re ^ 2 + (deriv γ t₀).im ^ 2)
      = 2 * Complex.normSq (deriv γ t₀) := by
    rw [Complex.normSq_apply]; ring
  rw [hden]
  refine tendsto_realWindingIntegrand_at_crossing (t := fun t : ℝ ↦ t) hL
    (tendsto_id.mono_left nhdsWithin_le_nhds) hcross ?_ ?_ self_mem_nhdsWithin
  · -- The normalized second-order chord expansion.
    subst hcross
    refine (tendsto_chord_secondOrder hdiff hA).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hτ : ((t - t₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ht
    field_simp
  · -- The first-order velocity expansion is the slope form of `hA`.
    refine (hasDerivAt_iff_tendsto_slope.1 hA).congr fun t ↦ ?_
    rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul,
      Complex.ofReal_sub]

/-- *Hungerbühler–Wasem Proposition 2.3, crossing value, under a $`C^2` hypothesis.* For a curve
that is $`C^2` at the crossing parameter {lean}`t₀` with nonvanishing velocity there, the real
winding integrand about {lean}`z₀ = γ t₀` tends to
$`(\dot{x} \ddot{y} - \dot{y} \ddot{x}) / (2 (\dot{x}^2 + \dot{y}^2))`, where $`\dot{x} + i \dot{y}`
and $`\ddot{x} + i \ddot{y}` are the first and second derivatives of {lean}`γ` at {lean}`t₀`. -/
theorem tendsto_realWindingIntegrand_at_crossing_of_contDiffAt {z₀ : ℂ}
    (hγ : ContDiffAt ℝ 2 γ t₀) (hcross : γ t₀ = z₀) (hL : deriv γ t₀ ≠ 0) :
    Tendsto (fun t ↦ realWindingIntegrand (γ t - z₀) (deriv γ t)) (𝓝[≠] t₀)
      (𝓝 (((deriv γ t₀).re * (deriv (deriv γ) t₀).im
            - (deriv γ t₀).im * (deriv (deriv γ) t₀).re) /
        (2 * ((deriv γ t₀).re ^ 2 + (deriv γ t₀).im ^ 2)))) := by
  obtain ⟨u, hu, hcd⟩ := hγ.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hu
  have hVopen : IsOpen (Metric.ball t₀ δ) := Metric.isOpen_ball
  have ht₀ : t₀ ∈ Metric.ball t₀ δ := Metric.mem_ball_self hδ
  have hcdV : ContDiffOn ℝ 2 γ (Metric.ball t₀ δ) := hcd.mono hsub
  have hdiff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ γ t :=
    eventually_of_mem (hVopen.mem_nhds ht₀) fun t ht ↦
      (hcdV.differentiableOn (by norm_num) t ht).differentiableAt (hVopen.mem_nhds ht)
  have hA : HasDerivAt (deriv γ) (deriv (deriv γ) t₀) t₀ :=
    ((hcdV.deriv_of_isOpen (m := 1) hVopen (by norm_num)).differentiableOn_one t₀
      ht₀).differentiableAt (hVopen.mem_nhds ht₀) |>.hasDerivAt
  exact tendsto_realWindingIntegrand_at_crossing_of_hasDerivAt_deriv hcross hL hdiff hA

/-- *The smooth-crossing check.* At every parameter of a circle of nonzero radius, the real winding
integrand about the point of the circle reached there tends to $`\tfrac{1}{2}`: the circle has
signed curvature {lean}`|r|⁻¹` and {lean}`circleMap c r` has speed $`|r|` (a negative {lean}`r`
traverses the circle of radius $`|r|` counterclockwise too, only from the antipodal parameter), so
$`\tfrac{1}{2} k |\dot{\Lambda}| = \tfrac{1}{2}`. This is the value a smooth crossing (opening angle
$`\pi`) carries, computed from {name}`tendsto_realWindingIntegrand_at_crossing_of_contDiffAt` rather
than assumed. -/
theorem tendsto_realWindingIntegrand_circleMap_crossing {c : ℂ} {r : ℝ} (hr : r ≠ 0) (t₀ : ℝ) :
    Tendsto (fun t ↦ realWindingIntegrand (circleMap c r t - circleMap c r t₀)
        (deriv (circleMap c r) t)) (𝓝[≠] t₀) (𝓝 (1 / 2)) := by
  have hsecond : deriv (deriv (circleMap c r)) t₀ = -circleMap 0 r t₀ :=
    congrFun (deriv_deriv_circleMap c r) t₀
  have key := tendsto_realWindingIntegrand_at_crossing_of_contDiffAt (γ := circleMap c r) (t₀ := t₀)
    (z₀ := circleMap c r t₀) (contDiff_circleMap c r).contDiffAt rfl (deriv_circleMap_ne_zero hr)
  rw [hsecond] at key
  convert key using 2
  -- The velocity is `z * i` and the acceleration is `-z` for `z = circleMap 0 r t₀`, so the
  -- quotient is `‖z‖² / (2‖z‖²) = ½`.
  rw [deriv_circleMap]
  set z : ℂ := circleMap 0 r t₀ with hz
  have hsq : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [hz, norm_circleMap_zero, sq_abs] at h1
    rw [← h1, Complex.normSq_apply]; ring
  have hne : z.re ^ 2 + z.im ^ 2 ≠ 0 := by rw [hsq]; exact pow_ne_zero 2 hr
  have hnum : (z * Complex.I).re * (-z).im - (z * Complex.I).im * (-z).re
      = z.re ^ 2 + z.im ^ 2 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im]
    ring
  have hden : (2 : ℝ) * ((z * Complex.I).re ^ 2 + (z * Complex.I).im ^ 2)
      = 2 * (z.re ^ 2 + z.im ^ 2) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hnum, hden, eq_div_iff (mul_ne_zero two_ne_zero hne)]
  ring

end TauCeti.Contour

end
