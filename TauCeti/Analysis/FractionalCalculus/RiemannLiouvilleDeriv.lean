/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Topology.Instances.RealVectorSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemann–Liouville fractional derivative

The Riemann–Liouville derivative of real order $`\alpha` with base point $`0` is
$`D^{\alpha} f = D^m I^{m - \alpha} f` with $`m = \lfloor\alpha\rfloor_+ + 1`, where $`I^{\mu}` is
the Riemann–Liouville fractional integral {name}`TauCeti.fractionalIntegral` and $`D^m` is the
iterated derivative. The order $`m - \alpha` of the integral is always positive, also when $`\alpha`
is an integer, so that the junk value $`I^0 = 0` never enters. The definition is meant for
$`\alpha \ge 0`; for $`\alpha < 0` it reads $`D^1 I^{1 - \alpha} f`.

## Main definitions

* {forward}`TauCeti.riemannLiouvilleDeriv`: the derivative $`D^{\alpha} f` at a point.

## Main results

* {forward}`TauCeti.riemannLiouvilleDeriv_congr`: at $`x \in (0, T)`, $`D^{\alpha} f` depends only
  on the values of $`f` on $`(0, T)`.
* {forward}`TauCeti.riemannLiouvilleDeriv_const_smul`: $`D^{\alpha}` commutes with scalar
  multiplication.
* {forward}`TauCeti.riemannLiouvilleDeriv_natCast_of_eventually_continuousAt`,
  {forward}`TauCeti.riemannLiouvilleDeriv_natCast`: at integer order $`n` the operator is the
  iterated derivative, wherever $`f` is continuous near the point and integrable from $`0` to it; in
  particular at every $`x > 0` for $`f` continuous on $`[0, \infty)`. No differentiability of $`f`
  is assumed: both sides are the same {name}`iteratedDeriv`, whatever its value is.
* {forward}`TauCeti.riemannLiouvilleDeriv_rpow`: the power rule
  $`D^{\alpha} t^{\beta} = \Gamma(\beta + 1) / \Gamma(\beta + 1 - \alpha) x^{\beta - \alpha}` for
  $`\beta > -1` and $`x > 0`, with $`1 / \Gamma = 0` at the poles of $`\Gamma`.

## References

* K. Diethelm, _The Analysis of Fractional Differential Equations_, Lecture Notes in Mathematics
  2004, Springer, 2010, Definition 2.2 and Lemma 2.11 (p. 27), Example 2.4 (p. 28).
* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics
  and Applications*, Springer, 2014, (E.3.9), p. 335.
* The proof of the power rule is modelled on the one for complex order in B. Braams, lean-SFIT
  ({url}`https://github.com/bjbraams/lean-SFIT`), file SFIT/FractionalIntegral/RiemannLiouville.lean
  (the source's lemma on the Riemann–Liouville derivative of a shifted complex power).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Riemann–Liouville derivative of order {lean}`α` with base point $`0`,
$`D^{\alpha} f = D^m I^{m - \alpha} f` with $`m = \lfloor\alpha\rfloor_+ + 1`. It is meant for
$`\alpha \ge 0` and evaluated at points $`x > 0`. -/
noncomputable def riemannLiouvilleDeriv (α : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  iteratedDeriv (⌊α⌋₊ + 1) (fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) f) x

/-- The defining formula of {name}`TauCeti.riemannLiouvilleDeriv`. -/
theorem riemannLiouvilleDeriv_def (α : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDeriv α f x =
      iteratedDeriv (⌊α⌋₊ + 1) (fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) f) x :=
  (rfl)

/-- At $`x \in (0, T)` the Riemann–Liouville derivative depends only on the values of the function
on $`(0, T)`. -/
theorem riemannLiouvilleDeriv_congr {α T x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo 0 T))
    (hx : x ∈ Ioo 0 T) : riemannLiouvilleDeriv α f x = riemannLiouvilleDeriv α g x := by
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  refine EqOn.iteratedDeriv_of_isOpen (fun y hy ↦ ?_) isOpen_Ioo _ hx
  exact fractionalIntegral_congr hy.1.le (h.mono (Ioc_subset_Ioo_right hy.2))

/-- The Riemann–Liouville derivative commutes with scalar multiplication. -/
theorem riemannLiouvilleDeriv_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] (α : ℝ) (c : 𝕜) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDeriv α (fun t ↦ c • f t) x = c • riemannLiouvilleDeriv α f x := by
  -- `c • ·` is additive and continuous, hence `ℝ`-linear
  have := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  simp only [riemannLiouvilleDeriv_def, funext (fractionalIntegral_smul _ c f),
    iteratedDeriv_fun_const_smul_field]

/-- At integer order {lean}`n` the Riemann–Liouville derivative is the iterated derivative at every
point {lean}`x` near which {lean}`f` is continuous, if {lean}`f` is integrable between $`0` and
{lean}`x`. -/
theorem riemannLiouvilleDeriv_natCast_of_eventually_continuousAt [CompleteSpace E] (n : ℕ)
    {f : ℝ → E} {x : ℝ} (hf : IntervalIntegrable f volume 0 x)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    riemannLiouvilleDeriv n f x = iteratedDeriv n f x := by
  -- by the fundamental theorem of calculus, `I^1 f` has the derivative `f` near `x`
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hc
  have hderiv : deriv (fractionalIntegral 1 f) =ᶠ[𝓝 x] f := by
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hxy : IntervalIntegrable f volume x y :=
      ContinuousOn.intervalIntegrable fun z hz ↦ (hball z
        ((convex_ball x ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hy
          hz)).continuousWithinAt
    rw [funext (fractionalIntegral_one f)]
    exact (intervalIntegral.integral_hasDerivAt_right (hf.trans hxy)
      (ContinuousAt.stronglyMeasurableAtFilter Metric.isOpen_ball hball y hy) (hball y hy)).deriv
  rw [riemannLiouvilleDeriv_def, Nat.floor_natCast, Nat.cast_add_one, add_sub_cancel_left,
    iteratedDeriv_succ', hderiv.iteratedDeriv_eq]

/-- At integer order {lean}`n` the Riemann–Liouville derivative of a function continuous on
$`[0, \infty)` is its iterated derivative at every $`x > 0`. No differentiability is assumed. -/
theorem riemannLiouvilleDeriv_natCast [CompleteSpace E] (n : ℕ) {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv n f x = iteratedDeriv n f x := by
  refine riemannLiouvilleDeriv_natCast_of_eventually_continuousAt n ?_ ?_
  · exact (hf.mono (uIcc_of_le hx.le ▸ Icc_subset_Ici_self)).intervalIntegrable
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hf.continuousAt (Ici_mem_nhds hy)

/-- *Power rule* for the Riemann–Liouville derivative:
$`D^{\alpha} t^{\beta} = \Gamma(\beta + 1) / \Gamma(\beta + 1 - \alpha) x^{\beta - \alpha}` for
$`\beta > -1` and $`x > 0`. The reciprocal Gamma function is $`0` at the poles of $`\Gamma`, so the
derivative vanishes when $`\beta + 1 - \alpha` is a nonpositive integer. -/
theorem riemannLiouvilleDeriv_rpow {α β : ℝ} (hβ : -1 < β) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv α (fun t : ℝ ↦ t ^ β) x =
      Real.Gamma (β + 1) * (Real.Gamma (β + 1 - α))⁻¹ * x ^ (β - α) := by
  set m : ℕ := ⌊α⌋₊ + 1 with hm
  have hμ : 0 < (m : ℝ) - α := by
    rw [hm, Nat.cast_add_one]
    exact sub_pos.2 (Nat.lt_floor_add_one α)
  have hI : EqOn (fractionalIntegral ((m : ℝ) - α) fun t ↦ t ^ β)
      (fun y ↦ Real.Gamma (β + 1) / Real.Gamma (β + (m - α) + 1) * y ^ (β + (m - α))) (Ioi 0) :=
    fun y hy ↦ fractionalIntegral_rpow hμ hβ hy
  -- the falling factorial from the `m` derivatives shifts the reciprocal Gamma function
  have hΓ := Real.inv_Gamma_sub_natCast (β + (m - α) + 1) m
  rw [add_sub_cancel_right, show β + (m - α) + 1 - m = β + 1 - α by ring] at hΓ
  rw [riemannLiouvilleDeriv_def, hI.iteratedDeriv_of_isOpen isOpen_Ioi m hx,
    iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, hΓ,
    show β + (m - α) - m = β - α by ring]
  ring

end TauCeti
