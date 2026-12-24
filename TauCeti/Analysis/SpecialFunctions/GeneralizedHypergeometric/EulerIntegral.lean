/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.SegmentIntegral
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler's integral and the existence of the principal branch of $`{}_pF_{p-1}`

For $`0 < \operatorname{Re} a_0 < \operatorname{Re} b_0`, Euler's integral adds the upper parameter
$`a_0` and the lower parameter $`b_0` to the regularized hypergeometric function (DLMF 16.5.2):

```
𝐅(a₀, 𝐚; b₀, 𝐛; z) = (Γ(a₀) Γ(b₀ − a₀))⁻¹ ∫₀¹ t^{a₀−1} (1 − t)^{b₀−a₀−1} 𝐅(𝐚; 𝐛; z t) dt.
```

On the disk of convergence of the series $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` this follows
by integrating the series term by term against the Beta weight. Since the cut plane
$`\mathbb{C} \setminus [1, \infty)` is star-convex about $`0`, the right side is holomorphic on the
cut plane whenever $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` is, so Euler's integral carries a
principal continuation with $`q` lower parameters to one with $`q + 1`.

Together with the binomial case $`{}_1F_0(a; ; z) = (1 - z)^{-a}` and the two shift relations of
{name}`Complex.IsPrincipalContinuation.shift_bottom` and
{name}`Complex.IsPrincipalContinuation.shift_top`, this shows by induction on $`q` that the series
$`\sum_n \frac{(a_0)_n \cdots (a_q)_n z^n}{\Gamma(b_1 + n) \cdots \Gamma(b_q + n)\, n!}` has a
principal continuation for every choice of complex parameters. At a step of the induction, the shift
relation in the upper parameter $`a_0` brings $`\operatorname{Re} a_0` into $`(0, \infty)`, and the
shift relation in the lower parameter $`b_0`, taken with a second upper parameter $`a_1`, raises
$`\operatorname{Re} b_0` above $`\operatorname{Re} a_0` without moving $`a_0`. So
$`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` is the principal branch for $`p = q + 1`, and Euler's
integral holds for $`\mathbf{F}` on its whole domain.

## Main results

* {forward}`Complex.regularizedHGFun_cons_cons_eq_eulerIntegral`: Euler's integral for Mathlib's
  series inside the disk of convergence of $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)`.
* {forward}`Complex.IsPrincipalContinuation.eulerIntegral`: Euler's integral of a principal
  continuation is a principal continuation.
* {forward}`Complex.exists_isPrincipalContinuation`: for $`p \le q + 1` and all parameters, the
  series has a principal continuation to the cut plane.
* {forward}`Complex.isPrincipalContinuation_regularizedGeneralizedHypergeometric`: for
  $`p \le q + 1`, $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` is the principal continuation.
* {forward}`Complex.regularizedGeneralizedHypergeometric_eventuallyEq`: near each point of the open
  unit disk, $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` is Mathlib's series, for all parameters.
* {forward}`Complex.regularizedGeneralizedHypergeometric_eq_eulerIntegral`: Euler's integral (DLMF
  16.5.2) for $`\mathbf{F}` on its domain, when $`p \le q + 1`.

## References

* G. E. Andrews, R. Askey, R. Roy, _Special Functions_, Cambridge University Press, 1999,
  Theorem 2.2.1.
* M. Duverney, _Hypergeometric Functions_, Theorem 3.18.
* NIST Digital Library of Mathematical Functions, equation 16.5.2.
-/

public section

noncomputable section

open Set

namespace Complex

/-- Inside the disk of convergence of $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)`, *Euler's
integral* adds the upper parameter {lean}`a₀` and the lower parameter {lean}`b₀` when
$`0 < \operatorname{Re} a_0 < \operatorname{Re} b_0`:
$`\mathbf{F}(a_0, \mathbf{a}; b_0, \mathbf{b}; z) = (\Gamma(a_0) \Gamma(b_0 - a_0))^{-1} \int_0^1 t^{a_0-1} (1 - t)^{b_0-a_0-1} \mathbf{F}(\mathbf{a}; \mathbf{b}; z t) \, dt`.
This covers every {lean}`z` when {lean}`a.card ≤ b.card`, and $`\|z\| < 1` when
{lean}`a.card = b.card + 1`. -/
theorem regularizedHGFun_cons_cons_eq_eulerIntegral {a₀ b₀ : ℂ} {a b : Multiset ℂ}
    (h₀ : 0 < a₀.re) (h₁ : a₀.re < b₀.re) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius) :
    regularizedHGFun (a₀ ::ₘ a) (b₀ ::ₘ b) z =
      (Gamma a₀ * Gamma (b₀ - a₀))⁻¹ *
        ∫ t : ℝ in 0..1, (t : ℂ) ^ (a₀ - 1) * (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) *
          regularizedHGFun a b (z * t) := by
  have hd : Summable fun n => ‖regularizedHGFunCoeff a b n‖ * ‖z‖ ^ n := by
    simpa only [norm_mul, norm_pow] using summable_norm_regularizedHGFun_of_mem_eball hz
  have hg (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      HasSum (fun n => regularizedHGFunCoeff a b n * (z * t) ^ n)
        (regularizedHGFun a b (z * t)) := by
    refine hasSum_regularizedHGFun_of_mem_eball
      (Metric.mem_eball.2 (lt_of_le_of_lt ?_ (Metric.mem_eball.1 hz)))
    rw [edist_zero_right, edist_zero_right, eNorm_le_iff_norm_le, norm_mul,
      Complex.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_right (norm_nonneg z) ht.2
  rw [regularizedHGFun_eq_tsum,
    ← (hasSum_inv_Gamma_mul_integral_of_hasSum_mul_pow h₀ h₁ hd hg).tsum_eq]
  simp only [regularizedHGFunCoeff_cons_cons]

/-- *Euler's integral of a principal continuation.* When there is at most one more upper than lower
parameter and $`0 < \operatorname{Re} a_0 < \operatorname{Re} b_0`, if {lean}`f` is a principal
continuation of $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)`, then
$`z \mapsto (\Gamma(a_0) \Gamma(b_0 - a_0))^{-1} \int_0^1 t^{a_0-1} (1 - t)^{b_0-a_0-1} f(z t) \, dt`
is a principal continuation of $`\mathbf{F}(a_0, \mathbf{a}; b_0, \mathbf{b}; \cdot)`. -/
theorem IsPrincipalContinuation.eulerIntegral {a₀ b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) (h₀ : 0 < a₀.re) (h₁ : a₀.re < b₀.re) {f : ℂ → ℂ}
    (hf : IsPrincipalContinuation a b f) :
    IsPrincipalContinuation (a₀ ::ₘ a) (b₀ ::ₘ b) fun z =>
      (Gamma a₀ * Gamma (b₀ - a₀))⁻¹ *
        ∫ t : ℝ in 0..1, (t : ℂ) ^ (a₀ - 1) * (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) * f (z * t) where
  differentiableOn := by
    have hw := betaIntegral_convergent (u := a₀) (v := b₀ - a₀) h₀ (by simpa using h₁)
    refine DifferentiableOn.const_mul ?_ _
    simpa only [smul_eq_mul] using (TauCeti.analyticOnNhd_intervalIntegral_smul_comp_mul_ofReal
      starConvex_zero_setOf_one_sub_mem_slitPlane
      (hf.differentiableOn.analyticOnNhd isOpen_setOf_one_sub_mem_slitPlane) hw).differentiableOn
  eqOn_ball z hz := by
    have hz : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    dsimp only
    have hz' : z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius := by
      rw [Metric.mem_eball, edist_zero_right]
      exact enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one h hz
    rw [regularizedHGFun_cons_cons_eq_eulerIntegral h₀ h₁ hz']
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hzt : ‖z * t‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) ht.2) hz
    simp only [hf.eqOn_ball (mem_ball_zero_iff.2 hzt)]

/-- The induction step in the lower parameter: with principal continuations for all parameters with
{lean}`q` lower parameters, the series $`\mathbf{F}(a_0, a_1, \mathbf{a}; b_0, \mathbf{b}; \cdot)`
with $`q + 1` lower parameters has one when
$`0 < \operatorname{Re} a_0 < \operatorname{Re} b_0 + k`. The shift relation in {lean}`b₀`, taken
with the upper parameter {lean}`a₁`, raises {lean}`b₀` by one in both of its terms, and Euler's
integral applies once $`\operatorname{Re} a_0 < \operatorname{Re} b_0`. -/
private theorem exists_isPrincipalContinuation_of_re_lt_add {q : ℕ}
    (ih : ∀ a b : Multiset ℂ, b.card = q → a.card = q + 1 → ∃ f, IsPrincipalContinuation a b f)
    (k : ℕ) {a₀ a₁ b₀ : ℂ} {a b : Multiset ℂ} (hb : b.card = q) (ha : a.card = q)
    (h₀ : 0 < a₀.re) (hk : a₀.re < b₀.re + k) :
    ∃ f, IsPrincipalContinuation (a₀ ::ₘ a₁ ::ₘ a) (b₀ ::ₘ b) f := by
  induction k generalizing a₁ b₀ with
  | zero =>
    obtain ⟨f, hf⟩ := ih (a₁ ::ₘ a) b hb (by simp [ha])
    exact ⟨_, hf.eulerIntegral (by simp [ha, hb]) h₀ (by simpa using hk)⟩
  | succ k ihk =>
    have hk' : a₀.re < (b₀ + 1).re + k := by
      push_cast at hk; simp only [add_re, one_re]; linarith
    obtain ⟨f, hf⟩ := ihk (a₁ := a₁) hk'
    obtain ⟨g, hg⟩ := ihk (a₁ := a₁ + 1) hk'
    rw [Multiset.cons_swap] at hf hg ⊢
    exact ⟨_, hf.shift_bottom (by simp [ha, hb]) hg⟩

/-- The induction step in the upper parameter: with principal continuations for all parameters with
{lean}`q` lower parameters, the series $`\mathbf{F}(a_0, a_1, \mathbf{a}; b_0, \mathbf{b}; \cdot)`
with $`q + 1` lower parameters has one when $`0 < \operatorname{Re} a_0 + n`. The shift relation in
{lean}`a₀` raises {lean}`a₀` by one in both of its terms, and
{name}`exists_isPrincipalContinuation_of_re_lt_add` applies once $`0 < \operatorname{Re} a_0`. -/
private theorem exists_isPrincipalContinuation_of_re_add_pos {q : ℕ}
    (ih : ∀ a b : Multiset ℂ, b.card = q → a.card = q + 1 → ∃ f, IsPrincipalContinuation a b f)
    (n : ℕ) {a₀ a₁ b₀ : ℂ} {a b : Multiset ℂ} (hb : b.card = q) (ha : a.card = q)
    (h₀ : 0 < a₀.re + n) :
    ∃ f, IsPrincipalContinuation (a₀ ::ₘ a₁ ::ₘ a) (b₀ ::ₘ b) f := by
  induction n generalizing a₀ a₁ b₀ a b with
  | zero =>
    obtain ⟨k, hk⟩ := exists_nat_gt (a₀.re - b₀.re)
    exact exists_isPrincipalContinuation_of_re_lt_add ih k hb ha (by simpa using h₀)
      (by linarith)
  | succ n ihn =>
    have h₀' : 0 < (a₀ + 1).re + n := by
      push_cast at h₀; simp only [add_re, one_re]; linarith
    obtain ⟨f, hf⟩ := ihn (a₁ := a₁) (b₀ := b₀) hb ha h₀'
    obtain ⟨g, hg⟩ := ihn (a₁ := a₁ + 1) (b₀ := b₀ + 1) (a := a.map (· + 1))
      (b := b.map (· + 1)) (by simp [hb]) (by simp [ha]) h₀'
    exact ⟨_, hf.shift_top (by simp [ha, hb]) (by rw [Multiset.map_cons]; exact hg)⟩

/-- *Existence of the principal branch.* When there is at most one more upper than lower parameter,
the regularized hypergeometric series $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` has a principal
continuation to the cut plane $`\mathbb{C} \setminus [1, \infty)`, for every choice of complex
parameters. By {name}`Complex.IsPrincipalContinuation.eqOn` it is unique there. For
{lean}`a.card ≤ b.card` it is Mathlib's entire series itself; the content is the case
{lean}`a.card = b.card + 1`. -/
theorem exists_isPrincipalContinuation {a b : Multiset ℂ} (h : a.card ≤ b.card + 1) :
    ∃ f, IsPrincipalContinuation a b f := by
  rcases h.lt_or_eq with h | h
  · exact ⟨_, isPrincipalContinuation_regularizedHGFun_of_card_le (Nat.lt_succ_iff.mp h)⟩
  suffices ∀ q : ℕ, ∀ a b : Multiset ℂ, b.card = q → a.card = q + 1 →
      ∃ f, IsPrincipalContinuation a b f from this _ a b rfl h
  intro q
  induction q with
  | zero =>
    intro a b hb ha
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 ha
    rw [Multiset.card_eq_zero.1 hb]
    exact ⟨_, isPrincipalContinuation_singleton_zero x⟩
  | succ q ih =>
    intro a b hb ha
    obtain ⟨b₀, b', rfl, hb'⟩ := Multiset.card_eq_succ_iff.1 hb
    obtain ⟨a₀, a', rfl, ha'⟩ := Multiset.card_eq_succ_iff.1 ha
    obtain ⟨a₁, a'', rfl, ha''⟩ := Multiset.card_eq_succ_iff.1 ha'
    obtain ⟨n, hn⟩ := exists_nat_gt (-a₀.re)
    exact exists_isPrincipalContinuation_of_re_add_pos ih n hb' ha'' (by linarith)

/-- When there is at most one more upper than lower parameter,
$`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` is the principal continuation of the series: it is
holomorphic on the cut plane and equals Mathlib's series on the unit disk. -/
theorem isPrincipalContinuation_regularizedGeneralizedHypergeometric {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) :
    IsPrincipalContinuation a b (regularizedGeneralizedHypergeometric a b) := by
  rcases h.lt_or_eq with h | h
  · have h' : a.card ≤ b.card := Nat.lt_succ_iff.mp h
    rw [funext (regularizedGeneralizedHypergeometric_of_card_ne h.ne)]
    exact isPrincipalContinuation_regularizedHGFun_of_card_le h'
  · exact (exists_isPrincipalContinuation h.le).choose_spec.regularizedGeneralizedHypergeometric h

open Filter Topology in
/-- Near a point of the open unit disk, $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` is Mathlib's
series, for all parameters (off the case {lean}`a.card = b.card + 1` the two functions are equal by
definition). -/
theorem regularizedGeneralizedHypergeometric_eventuallyEq {a b : Multiset ℂ} {z : ℂ}
    (hz : ‖z‖ < 1) : regularizedGeneralizedHypergeometric a b =ᶠ[𝓝 z] regularizedHGFun a b := by
  by_cases h : a.card = b.card + 1
  · exact eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
      (isPrincipalContinuation_regularizedGeneralizedHypergeometric h.le).eqOn_ball
  · rw [funext (regularizedGeneralizedHypergeometric_of_card_ne h)]

/-- *Euler's integral* (DLMF 16.5.2) in regularized form: when there is at most one more upper than
lower parameter and $`0 < \operatorname{Re} a_0 < \operatorname{Re} b_0`,
$`\mathbf{F}(a_0, \mathbf{a}; b_0, \mathbf{b}; z) = (\Gamma(a_0) \Gamma(b_0 - a_0))^{-1} \int_0^1 t^{a_0-1} (1 - t)^{b_0-a_0-1} \mathbf{F}(\mathbf{a}; \mathbf{b}; z t) \, dt`
on the domain of $`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)`: every {lean}`z` when
{lean}`a.card ≤ b.card`, and the cut plane {lean}`1 - z ∈ slitPlane` when
{lean}`a.card = b.card + 1`. -/
theorem regularizedGeneralizedHypergeometric_eq_eulerIntegral {a₀ b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) (h₀ : 0 < a₀.re) (h₁ : a₀.re < b₀.re) {z : ℂ}
    (hz : a.card = b.card + 1 → 1 - z ∈ slitPlane) :
    regularizedGeneralizedHypergeometric (a₀ ::ₘ a) (b₀ ::ₘ b) z =
      (Gamma a₀ * Gamma (b₀ - a₀))⁻¹ *
        ∫ t : ℝ in 0..1, (t : ℂ) ^ (a₀ - 1) * (1 - (t : ℂ)) ^ (b₀ - a₀ - 1) *
          regularizedGeneralizedHypergeometric a b (z * t) := by
  rcases h.lt_or_eq with h | h
  · have h' : a.card ≤ b.card := Nat.lt_succ_iff.mp h
    have hne : (a₀ ::ₘ a).card ≠ (b₀ ::ₘ b).card + 1 := by simp; omega
    simp only [regularizedGeneralizedHypergeometric_of_card_ne hne,
      regularizedGeneralizedHypergeometric_of_card_ne h.ne]
    exact regularizedHGFun_cons_cons_eq_eulerIntegral h₀ h₁
      (by simp [radius_regularizedHGFunSeries_eq_top h'])
  · have hF := isPrincipalContinuation_regularizedGeneralizedHypergeometric h.le
    exact (hF.eulerIntegral h.le h₀ h₁).eqOn_regularizedGeneralizedHypergeometric (by simp [h])
      (hz h)

end Complex
