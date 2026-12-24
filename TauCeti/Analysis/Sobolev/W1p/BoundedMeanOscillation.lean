/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.MeasureTheory.Integral.JohnNirenberg
import scripts.DocRoles

set_option doc.verso true

/-!
# The borderline Sobolev embedding $`W^{1,n} \subseteq \mathrm{BMO}`

Let $`u \in W^{1,p}(\Omega)` on an open subset $`\Omega` of a real inner product space of dimension
$`n`, with an additive Haar measure $`\mu`, and let $`\omega = \mu(B(0, 1))`. On every ball
$`B = B(x, r) \subseteq \Omega`, the mean oscillation of $`u` is controlled by the $`L^p` norm of
its gradient on that ball:

$`⨍_B |u - u_B| \le 2^{n + 1} r \mu(B)^{-1/p} \|\nabla u\|_{L^p(B)}`.

Since $`\mu(B) = \omega r^n`, the factor $`r \mu(B)^{-1/p}` is $`\omega^{-1/p} r^{1 - n/p}`. In the
borderline case $`p = n` the power of $`r` disappears and the bound is scale invariant,

$`⨍_B |u - u_B| \le 2^{n + 1} \omega^{-1/n} \|\nabla u\|_{L^n(B)}`,

so $`u` has *bounded mean oscillation* on $`\Omega`, with BMO seminorm at most
$`2^{n + 1} \omega^{-1/n} \|\nabla u\|_{L^n(\Omega)}`. This is the substitute for the embedding of
$`W^{1,n}` in $`L^{\infty}`, which fails for $`n \ge 2`. Unlike Trudinger's inequality
({name (scope := "TauCeti.Analysis.Sobolev.Trudinger")}`TauCeti.W1p.setLIntegral_exp_abs_value_div_rpow_le`),
it needs no boundary condition on $`u`.

On the whole space this is the embedding
$`W^{1,n}(\mathbb{R}^n) \subseteq \mathrm{BMO}(\mathbb{R}^n)` for the BMO seminorm
{name}`TauCeti.bmoSeminorm`, the supremum of the mean oscillations over all balls:

$`\|u\|_{\mathrm{BMO}} \le 2^{n + 1} \omega^{-1/n} \|\nabla u\|_{L^n}`

({forward}`TauCeti.W1p.bmoSeminorm_value_le`). Above the dimension Morrey's embedding makes $`u`
bounded, so $`W^{1,p}(\mathbb{R}^n) \subseteq \mathrm{BMO}(\mathbb{R}^n)` for every $`p \ge n`
({forward}`TauCeti.W1p.memBMO_value`). For $`u \in W^{1,n}_0(\Omega)` on an arbitrary open set
$`\Omega`, the extension of $`u` by zero lies in $`W^{1,n}(\mathbb{R}^n)` with the same gradient
norm, so the function equal to $`u` on $`\Omega` and to $`0` off $`\Omega` has bounded mean
oscillation on the whole space, with the same bound in terms of $`\|\nabla u\|_{L^n(\Omega)}`
({forward}`TauCeti.W1p0.bmoSeminorm_indicator_value_le`), and again for every $`p \ge n`
({forward}`TauCeti.W1p0.memBMO_indicator_value`). No boundedness or regularity of $`\Omega` is
needed.

By the John–Nirenberg inequality, functions of bounded mean oscillation are exponentially
integrable. In $`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` this gives a local
form of exponential integrability for every $`u \in W^{1,n}(\Omega)`: there are constants $`A > 0`
and $`C`, depending only on $`n`, such that if $`B(x_0, R) \subseteq \Omega` and
$`\sigma \omega^{-1/n} \|\nabla u\|_{L^n(B(x_0, R))} \le A`, then on $`B' = B(x_0, R / (2\sqrt{n}))`

$`\int_{B'} \exp (\sigma |u - u_{B'}|) \le C |B'|`.

The mean oscillation bound is the Poincaré–Wirtinger inequality in $`L^1` on the ball
({name}`TauCeti.W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset`), followed by Hölder's
inequality on the ball to pass from $`\|\nabla u\|_{L^1(B)}` to $`\|\nabla u\|_{L^p(B)}`.

## Main declarations

* {forward}`TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le_mul_measure_rpow`: the mean
  oscillation of $`u \in W^{1,p}(\Omega)` on a ball, for every exponent $`p`.
* {forward}`TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le`: the scale-invariant bound
  for $`p = n`, which places $`W^{1,n}(\Omega)` in $`\mathrm{BMO}(\Omega)`.
* {forward}`TauCeti.two_pow_mul_measure_ball_rpow_ne_top`: the constant $`2^{n + 1} \omega^{-1/n}`
  of that bound is finite.
* {forward}`TauCeti.W1p.bmoSeminorm_value_le`: the embedding
  $`W^{1,n}(\mathbb{R}^n) \subseteq \mathrm{BMO}(\mathbb{R}^n)` with its constant.
* {forward}`TauCeti.W1p.memBMO_value`: $`W^{1,p}(\mathbb{R}^n) \subseteq \mathrm{BMO}(\mathbb{R}^n)`
  for $`p \ge n`.
* {forward}`TauCeti.W1p0.bmoSeminorm_indicator_value_le`: the embedding of $`W^{1,n}_0(\Omega)`,
  extended by zero, in $`\mathrm{BMO}(\mathbb{R}^n)`, with its constant.
* {forward}`TauCeti.W1p0.memBMO_indicator_value`: the same membership for $`W^{1,p}_0(\Omega)`,
  $`p \ge n`.
* {forward}`TauCeti.W1p.exists_setLIntegral_exp_mul_abs_value_sub_setAverage_ball_le`: local
  exponential integrability of $`W^{1,n}` functions in $`\mathbb{R}^n`.

## References

* F. John and L. Nirenberg, _On functions of bounded mean oscillation_, Comm. Pure Appl. Math.
  *14* (1961), 415–426.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_, Section
  7.8, Theorem 7.21 (exponential integrability of $`W^{1,1}` functions whose gradient satisfies
  $`\int_{B_r} |Du| \le K r^{n - 1}`, which $`W^{1,n}` functions do by Hölder's inequality).
-/

public section

noncomputable section

open Metric Set MeasureTheory Module TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

section General

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The mean oscillation of a Sobolev function on a ball.* If $`u \in W^{1,p}(\Omega)` and
$`B = B(x, r) \subseteq \Omega`, then

$`⨍_B |u - u_B| \le 2^{n + 1} r \mu(B)^{-1/p} \|\nabla u\|_{L^p(B)}`,

where for $`p = \infty` the factor $`\mu(B)^{-1/p}` is $`1`. For $`p = n` the right side does not
depend on {lean}`r`; see {forward}`TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le`. -/
theorem W1p.setLAverage_enorm_value_sub_setAverage_ball_le_mul_measure_rpow {x : E} {r : ℝ}
    (hball : ball x r ⊆ (Omega : Set E)) (u : W1p mu Omega p) :
    ⨍⁻ y in ball x r, ‖W1p.value u y - ⨍ z in ball x r, W1p.value u z ∂mu‖ₑ ∂mu ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) * mu (ball x r) ^ (-p.toReal⁻¹) *
        eLpNorm (W1p.gradient u) p (mu.restrict (ball x r)) := by
  rcases le_or_gt r 0 with hr | hr
  · -- The ball is empty.
    simp [ball_eq_empty.2 hr]
  set B := ball x r
  set m := ⨍ z in B, W1p.value u z ∂mu
  have hB0 : mu B ≠ 0 := (measure_ball_pos mu x hr).ne'
  have hBtop : mu B ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (mu.restrict B) := isFiniteMeasure_restrict.2 hBtop
  have hle : mu.restrict B ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  have hint : IntegrableOn (fun y ↦ W1p.value u y - m) B mu :=
    (((Lp.memLp (W1p.value u)).mono_measure hle).integrable Fact.out).sub (integrable_const m)
  have hgint : IntegrableOn (W1p.gradient u) B mu :=
    ((Lp.memLp (W1p.gradient u)).mono_measure hle).integrable Fact.out
  -- Poincaré–Wirtinger in `L¹`, written in `ℝ≥0∞`.
  have hPW : ∫⁻ y in B, ‖W1p.value u y - m‖ₑ ∂mu ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) * eLpNorm (W1p.gradient u) 1 (mu.restrict B) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint,
      eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable _).mono_measure hle),
      ← ofReal_integral_norm_eq_lintegral_eNorm hgint, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [Real.norm_eq_abs] using
      W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset hball u
  -- Hölder's inequality on the ball.
  have hH : eLpNorm (W1p.gradient u) 1 (mu.restrict B) ≤
      eLpNorm (W1p.gradient u) p (mu.restrict B) * mu B ^ (1 - p.toReal⁻¹) := by
    simpa [Measure.restrict_apply_univ] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
        ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure hle)
  have hpow : mu B ^ (1 - p.toReal⁻¹) / mu B = mu B ^ (-p.toReal⁻¹) := by
    rw [div_eq_mul_inv, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hB0 hBtop]
    ring_nf
  calc ⨍⁻ y in B, ‖W1p.value u y - m‖ₑ ∂mu
      = (∫⁻ y in B, ‖W1p.value u y - m‖ₑ ∂mu) / mu B := setLAverage_eq ..
    _ ≤ ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) *
          (eLpNorm (W1p.gradient u) p (mu.restrict B) * mu B ^ (1 - p.toReal⁻¹)) / mu B := by
        gcongr
        exact hPW.trans (by gcongr)
    _ = ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r) * mu B ^ (-p.toReal⁻¹) *
          eLpNorm (W1p.gradient u) p (mu.restrict B) := by
        rw [mul_div_assoc, mul_div_assoc, hpow]
        ring

omit [BorelSpace E] in
/-- The constant $`2^{n + 1} \omega^{-1/n}`, where $`\omega = \mu(B(0, 1))`, of the scale-invariant
mean oscillation bound {forward}`TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le` is
finite. -/
theorem two_pow_mul_measure_ball_rpow_ne_top :
    2 ^ (finrank ℝ E + 1) * mu (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) ≠ ∞ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_ne_zero
    (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne)

/-- *$`W^{1,n}(\Omega)` has bounded mean oscillation.* If $`u \in W^{1,n}(\Omega)`, where $`n` is
the dimension, then on every ball $`B \subseteq \Omega`

$`⨍_B |u - u_B| \le 2^{n + 1} \omega^{-1/n} \|\nabla u\|_{L^n(B)}`, where $`\omega = \mu(B(0, 1))`.

The bound does not depend on the radius of $`B`. Since
$`\|\nabla u\|_{L^n(B)} \le \|\nabla u\|_{L^n(\Omega)}`, the mean oscillation of {lean}`u` on balls
in $`\Omega` is bounded uniformly: $`u \in \mathrm{BMO}(\Omega)`, with BMO seminorm at most
$`2^{n + 1} \omega^{-1/n} \|\nabla u\|_{L^n(\Omega)}`. -/
theorem W1p.setLAverage_enorm_value_sub_setAverage_ball_le (hp : p = finrank ℝ E) {x : E}
    {r : ℝ} (hball : ball x r ⊆ (Omega : Set E)) (u : W1p mu Omega p) :
    ⨍⁻ y in ball x r, ‖W1p.value u y - ⨍ z in ball x r, W1p.value u z ∂mu‖ₑ ∂mu ≤
      2 ^ (finrank ℝ E + 1) * mu (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
        eLpNorm (W1p.gradient u) p (mu.restrict (ball x r)) := by
  rcases le_or_gt r 0 with hr | hr
  · -- The ball is empty.
    simp [ball_eq_empty.2 hr]
  set n := finrank ℝ E
  have hn : n ≠ 0 := by
    rintro h
    have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    simp [hp, h] at h1
  have hpn : p.toReal = n := by rw [hp, ENNReal.toReal_natCast]
  have htop : mu (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  -- The radius cancels: `r (rⁿ)^(-1/n) = 1`.
  have hrad : ENNReal.ofReal r * ENNReal.ofReal (r ^ n) ^ (-(n : ℝ)⁻¹) = 1 := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul hr.le,
      Real.rpow_neg (by positivity), Real.pow_rpow_inv_natCast hr.le hn,
      mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  -- The measure of the ball scales out: `r μ(B(x, r))^(-1/n) = ω^(-1/n)`.
  have hscale : ENNReal.ofReal (2 ^ (n + 1) * r) * mu (ball x r) ^ (-p.toReal⁻¹) =
      2 ^ (n + 1) * mu (ball (0 : E) 1) ^ (-(n : ℝ)⁻¹) := by
    rw [Measure.addHaar_ball_of_pos mu x hr, hpn,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top htop, ENNReal.ofReal_mul (by positivity)]
    calc _ = ENNReal.ofReal (2 ^ (n + 1)) *
          (ENNReal.ofReal r * ENNReal.ofReal (r ^ n) ^ (-(n : ℝ)⁻¹)) *
          mu (ball (0 : E) 1) ^ (-(n : ℝ)⁻¹) := by ring
      _ = 2 ^ (n + 1) * mu (ball (0 : E) 1) ^ (-(n : ℝ)⁻¹) := by
        rw [hrad, mul_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [← hscale]
  exact W1p.setLAverage_enorm_value_sub_setAverage_ball_le_mul_measure_rpow hball u

/-- *The embedding $`W^{1,n}(\mathbb{R}^n) \subseteq \mathrm{BMO}(\mathbb{R}^n)`.* If
$`u \in W^{1,n}` on the whole space, where $`n` is the dimension, then the BMO seminorm of {lean}`u`
is bounded by the $`L^n` norm of its gradient:

$`\|u\|_{\mathrm{BMO}} \le 2^{n + 1} \omega^{-1/n} \|\nabla u\|_{L^n}`, where
$`\omega = \mu(B(0, 1))`. -/
theorem W1p.bmoSeminorm_value_le (hp : p = finrank ℝ E) (u : W1p mu (⊤ : Opens E) p) :
    bmoSeminorm (W1p.value u : E → ℝ) mu ≤
      2 ^ (finrank ℝ E + 1) * mu (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
        eLpNorm (W1p.gradient u) p mu := by
  refine bmoSeminorm_le fun x r ↦ (W1p.setLAverage_enorm_value_sub_setAverage_ball_le hp
    (by rw [Opens.coe_top]; exact subset_univ (ball x r)) u).trans ?_
  gcongr
  exact Measure.restrict_le_self

/-- *$`W^{1,p}(\mathbb{R}^n)` has bounded mean oscillation for $`p \ge n`.* If $`u \in W^{1,p}` on
the whole space and {lean}`p` is at least the dimension $`n`, then {lean}`u` lies in
$`\mathrm{BMO}(\mathbb{R}^n)`. For $`p = n` the BMO seminorm is bounded by $`\|\nabla u\|_{L^n}`
({name}`TauCeti.W1p.bmoSeminorm_value_le`); for $`p > n` Morrey's embedding makes {lean}`u`
essentially bounded. Below the dimension the conclusion fails: a power $`|x|^{-a}` with
$`0 < a < n / p - 1`, times a smooth cutoff equal to $`1` near the origin, lies in $`W^{1,p}` but
its mean oscillation on $`B(0, r)` grows like $`r^{-a}`. -/
theorem W1p.memBMO_value (hp : (finrank ℝ E : ℝ≥0∞) ≤ p) (u : W1p mu (⊤ : Opens E) p) :
    MemBMO (W1p.value u : E → ℝ) mu := by
  have hmem := W1p.memLp_value u
  rcases hp.eq_or_lt with hpn | hpn
  · -- `p = n`: the scale-invariant bound by the gradient.
    have hgrad := (W1p.memLp_gradient u).eLpNorm_ne_top
    refine memBMO_iff.2 ⟨hmem.locallyIntegrable Fact.out,
      (W1p.bmoSeminorm_value_le hpn.symm u).trans_lt ?_⟩
    exact ENNReal.mul_lt_top two_pow_mul_measure_ball_rpow_ne_top.lt_top hgrad.lt_top
  rcases eq_or_ne p ∞ with rfl | hptop
  · -- `p = ∞`: `u` is essentially bounded.
    exact hmem.memBMO
  · -- `n < p < ∞`: Morrey's continuous representative is bounded.
    lift p to ℝ≥0 using hptop
    have hpn' : (finrank ℝ E : ℝ≥0) < p := by exact_mod_cast hpn
    exact (W1p.memLp_top_morreyRepresentative hpn' u).memBMO.congr_ae
      (W1p.value_ae_eq_morreyRepresentative u hpn').symm

/-- *The embedding of $`W^{1,n}_0(\Omega)` in $`\mathrm{BMO}(\mathbb{R}^n)`.* Let $`\Omega` be an
open set and $`u \in W^{1,n}_0(\Omega)`, where $`n` is the dimension. The function equal to
{lean}`u` on $`\Omega` and to $`0` off $`\Omega` has BMO seminorm on the whole space at most

$`2^{n + 1} \omega^{-1/n} \|\nabla u\|_{L^n(\Omega)}`, where $`\omega = \mu(B(0, 1))`. -/
theorem W1p0.bmoSeminorm_indicator_value_le (hp : p = finrank ℝ E) (u : W1p0 mu Omega p) :
    bmoSeminorm ((Omega : Set E).indicator (W1p.value (u : W1p mu Omega p))) mu ≤
      2 ^ (finrank ℝ E + 1) * mu (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
        eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) := by
  -- The zero extension of `u` to the whole space, whose value and gradient are the zero
  -- extensions of those of `u`.
  set v : W1p mu (⊤ : Opens E) p :=
    ((W1p0.extendByZeroL le_top u : W1p0 mu ⊤ p) : W1p mu ⊤ p)
  have hgrad : eLpNorm (W1p.gradient v) p mu =
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) := by
    rw [eLpNorm_congr_ae (W1p0.gradient_extendByZeroL_top_ae u),
      eLpNorm_indicator_eq_eLpNorm_restrict Omega.isOpen.measurableSet.nullMeasurableSet]
  rw [← bmoSeminorm_congr_ae (W1p0.value_extendByZeroL_top_ae u), ← hgrad]
  exact W1p.bmoSeminorm_value_le hp v

/-- *$`W^{1,p}_0(\Omega)` extended by zero has bounded mean oscillation for $`p \ge n`.* Let
$`\Omega` be an open set and $`u \in W^{1,p}_0(\Omega)`, where {lean}`p` is at least the dimension
$`n`. The function equal to {lean}`u` on $`\Omega` and to $`0` off $`\Omega` lies in
$`\mathrm{BMO}(\mathbb{R}^n)`. -/
theorem W1p0.memBMO_indicator_value (hp : (finrank ℝ E : ℝ≥0∞) ≤ p) (u : W1p0 mu Omega p) :
    MemBMO ((Omega : Set E).indicator (W1p.value (u : W1p mu Omega p))) mu :=
  (W1p.memBMO_value hp ((W1p0.extendByZeroL le_top u : W1p0 mu ⊤ p) : W1p mu ⊤ p)).congr_ae
    (W1p0.value_extendByZeroL_top_ae u)

end General

section Euclidean

variable {ι : Type*} [Fintype ι]

/-- *Local exponential integrability of $`W^{1,n}` functions.* There are constants $`A > 0` and
$`C`, depending only on the dimension $`n`, such that the following holds for every additive Haar
measure $`\mu` on $`\mathbb{R}^n` = {lean}`EuclideanSpace ℝ ι`, with $`\omega = \mu(B(0, 1))`. Let
$`u \in W^{1,n}(\Omega)` and $`B(x_0, R) \subseteq \Omega`. If
$`\sigma \omega^{-1/n} \|\nabla u\|_{L^n(B(x_0, R))} \le A`, then on $`B' = B(x_0, R / (2\sqrt{n}))`

$`\int_{B'} \exp (\sigma |u - u_{B'}|) \le C |B'|`.

No boundary condition is imposed on $`u`. The hypothesis is invariant under rescaling $`\mu`. -/
theorem W1p.exists_setLIntegral_exp_mul_abs_value_sub_setAverage_ball_le :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ≥0, ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)], p = Fintype.card ι →
      ∀ (u : W1p mu Omega p) {x₀ : EuclideanSpace ℝ ι} {R σ : ℝ},
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      σ * (mu.real (ball 0 1) ^ (-(Fintype.card ι : ℝ)⁻¹) *
        (eLpNorm (W1p.gradient u) p (mu.restrict (ball x₀ R))).toReal) ≤ A →
      ∫⁻ x in ball x₀ (R / (2 * √(Fintype.card ι))),
          ENNReal.ofReal (Real.exp (σ * |W1p.value u x -
            ⨍ y in ball x₀ (R / (2 * √(Fintype.card ι))), W1p.value u y ∂mu|)) ∂mu ≤
        C * mu (ball x₀ (R / (2 * √(Fintype.card ι)))) := by
  obtain ⟨A, hA, C, hJN⟩ := exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le (ι := ι)
  set n := Fintype.card ι
  refine ⟨A / 2 ^ (n + 1), by positivity, C, fun {mu} _ Omega p _ hp u x₀ R σ hball hσ => ?_⟩
  have hpn : p = finrank ℝ (EuclideanSpace ℝ ι) := by rw [hp, finrank_euclideanSpace]
  -- The BMO constant of `u` on `B(x₀, R)`.
  set N := eLpNorm (W1p.gradient u) p (mu.restrict (ball x₀ R))
  set K : ℝ≥0∞ := 2 ^ (n + 1) * mu (ball (0 : EuclideanSpace ℝ ι) 1) ^ (-(n : ℝ)⁻¹) * N
  have hN : N ≠ ∞ := ((eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)).trans_lt
    (Lp.eLpNorm_lt_top (W1p.gradient u))).ne
  have hK : K ≠ ∞ := by
    have hC := two_pow_mul_measure_ball_rpow_ne_top (mu := mu)
    rw [finrank_euclideanSpace] at hC
    exact ENNReal.mul_ne_top hC hN
  have hint : IntegrableOn (W1p.value u) (ball x₀ R) mu := by
    have : IsFiniteMeasure (mu.restrict (ball x₀ R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hball le_rfl)).integrable
      Fact.out
  -- `u` has mean oscillation at most `K` on every ball inside `B(x₀, R)`.
  have hosc : ∀ y s, ball y s ⊆ ball x₀ R →
      ⨍⁻ x in ball y s, ‖W1p.value u x - ⨍ z in ball y s, W1p.value u z ∂mu‖ₑ ∂mu ≤
        K.toNNReal := by
    intro y s hys
    rw [ENNReal.coe_toNNReal hK]
    refine (W1p.setLAverage_enorm_value_sub_setAverage_ball_le hpn (hys.trans hball) u).trans ?_
    rw [finrank_euclideanSpace]
    simp only [K]
    gcongr
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hys le_rfl)
  have hσK : σ * (K.toNNReal : ℝ) ≤ A := by
    have hKreal : (K.toNNReal : ℝ) = 2 ^ (n + 1) * (mu.real (ball 0 1) ^ (-(n : ℝ)⁻¹) *
        N.toReal) := by
      simp only [ENNReal.coe_toNNReal_eq_toReal, K, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, ENNReal.toReal_rpow, measureReal_def, mul_assoc]
    rw [hKreal, mul_left_comm]
    calc 2 ^ (n + 1) * (σ * (mu.real (ball 0 1) ^ (-(n : ℝ)⁻¹) * N.toReal))
        ≤ 2 ^ (n + 1) * (A / 2 ^ (n + 1)) := by gcongr
      _ = A := mul_div_cancel₀ A (by positivity)
  simpa only [Real.norm_eq_abs] using hJN hint hosc hσK

end Euclidean

end TauCeti
