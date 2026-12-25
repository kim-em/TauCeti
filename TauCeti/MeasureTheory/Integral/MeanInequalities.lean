/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Variants of Hölder's inequality

For $`1 \le p \le q` and $`1/p + 1/r = 1 + 1/q`, and functions
$`k g : \beta \to \mathbb{R}\ge0\infty`,

$`\int^{-} k g \le \left(\int^{-} k^r g^p\right)^{1/q} \left(\int^{-} k^r\right)^{1 - 1/p} \left(\int^{-} g^p\right)^{1/p - 1/q}`.

This is the pointwise step in the proof of Young's inequality for integral kernels,
{name (scope := "TauCeti.MeasureTheory.Integral.SchurTest")}`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`:
integrating it in the remaining variable and applying Tonelli's theorem gives the $`L^p \to L^q`
bound for the integral operator.

The statement is in $`\mathbb{R}\ge0\infty`, so it needs no integrability hypotheses.

For conjugate exponents $`p'` and $`p` and $`(\gamma - 1) p' = q`, Hölder's inequality also bounds
$`\int^{-} w^{\gamma - 1} \|g\|_e` by $`\left(\int^{-} w^q\right)^{1/p'} \|g\|_{L^p}`. This is the
step of Maz'ya's truncation method that bounds the gradient of a power $`w^{\gamma}` of a truncation
through the $`L^p` norm of the gradient of the original function.

The file also records the weighted Young inequality for a pairing,
$`\int w \langle G, \eta\rangle \le (\delta / 2) \int w \|\eta\|^2 + (2 \delta)^{-1} \int w \|G\|^2`
for a nonnegative weight $`w` and $`\delta > 0`, which absorbs a pairing into a coercive term in
energy estimates. Absorbing it into a weighted coercivity estimate
$`\delta \int w \|\eta\|^2 \le \int w \langle G, \eta\rangle` bounds $`\int w \|\eta\|^2` by
$`\delta^{-2} \int w \|G\|^2`.

On a finite measure space, a weight $`0 \le \theta \le K` and a function with $`\|g\| \in L^{2q}`
satisfy

$`\int \theta^2 \|g\|^2 \le \left(K^{2q' - 1} \int \theta\right)^{1/q'} \left(\int \|g\|^{2q}\right)^{1/q}`

for Hölder conjugate exponents $`q, q'`, and the same with every exponent $`\gamma \ge 1` in place
of $`2`, so the weighted integral is small when the mean of $`\theta` is small. This is how the mean
oscillation of the coefficients enters regularity estimates for divergence-form equations. Combined
with a volume ratio $`|t| = \delta^N |s|`, it turns a decay estimate for integrals over
$`t \subseteq s` with such a weighted error into the same estimate for averages.

For a product of $`k` functions, the norm of its integral is at most the average of their $`k`th
absolute moments. This form of the arithmetic-geometric mean inequality gives uniform bounds on
expected products without any independence assumption.

## Main declarations

* {forward}`TauCeti.lintegral_mul_le_of_inv_add_inv_eq`: the three-exponent Hölder inequality.
* {forward}`TauCeti.lintegral_mul_le_rpow_mul_eLpNorm`: uniform $`1 < p \le \infty` Hölder bound
  $`\int^{-} k g \le \left(\int^{-} k^{(1 - 1/p)^{-1}}\right)^{1 - 1/p} \cdot \|g\|_p`.
* {forward}`TauCeti.lintegral_rpow_sub_one_mul_le`: Hölder's inequality
  $`\int^{-} h^{P - 1} \varphi \le \|h\|_P^{P - 1} \|\varphi\|_P` for $`P \ge 1`.
* {forward}`TauCeti.integral_rpow_mul_rpow_le`: Hölder's inequality
  $`\int f^p g^q \le \left(\int f\right)^p \left(\int g\right)^q` for nonnegative integrable real
  functions and exponents with $`p + q = 1`.
* {forward}`TauCeti.lintegral_rpow_le_rpow_mul_rpow`: log-convexity of moments,
  $`\int^{-} f^{(1 - t) r + t s} \le \left(\int^{-} f^r\right)^{1 - t} \left(\int^{-} f^s\right)^t`
  for $`r, s \ge 0` and $`0 \le t \le 1`.
* {forward}`TauCeti.lintegral_ofReal_exp_mul_add_mul_le`: log-convexity of exponential moments,
  $`\int^{-} \exp(a f + b g) \le \left(\int^{-} \exp f\right)^a \left(\int^{-} \exp g\right)^b` for
  $`a, b \ge 0` with $`a + b = 1`.
* {forward}`TauCeti.lintegral_rpow_mul_rpow_rpow_le`: Hölder's inequality for a geometric mean in
  $`L^r`, $`\|\Psi^{1 / q} \Phi^{1 - 1 / q}\|_r \le \|\Psi\|_r^{1 / q} \|\Phi\|_r^{1 - 1 / q}` for
  $`1 \le q` and $`0 < r`.
* {forward}`TauCeti.lintegral_ofReal_rpow_mul_eNorm_le`: Hölder's inequality for
  $`w^{\gamma - 1} \|g\|_e`.
* {forward}`TauCeti.lintegral_mul_sq_le_weighted`: Cauchy–Schwarz with reciprocal weights.
* {forward}`TauCeti.integral_mul_inner_le`: the weighted Young inequality for a pairing.
* {forward}`TauCeti.integral_mul_norm_sq_le_of_mul_le_integral_mul_inner` and
  {forward}`TauCeti.integral_mul_norm_sq_le_of_mul_le_integral_mul_inner_of_le`: weighted coercivity
  $`\delta \int w \|\eta\|^2 \le \int w \langle G, \eta\rangle` bounds $`\int w \|\eta\|^2` by
  $`\delta^{-2} \int w \|G\|^2`, also after changing to a comparable weight
  ({forward}`TauCeti.integral_mul_norm_sq_le_mul_of_le`).
* {forward}`TauCeti.integral_rpow_mul_norm_rpow_le_of_ae_le`: Hölder's inequality with a bounded
  weight, at every exponent $`\gamma \ge 1`; {forward}`TauCeti.integral_sq_mul_norm_sq_le_of_ae_le`
  is the case $`\gamma = 2`, and {forward}`TauCeti.setAverage_rpow_mul_norm_rpow_le_of_ae_le` the
  form for averages.
* {forward}`TauCeti.setAverage_le_of_setIntegral_le_add_sq_mul_norm_sq`: the averaged form of a
  decay estimate whose error is controlled by Hölder's inequality with a bounded weight.
* {forward}`MeasureTheory.norm_integral_prod_le_inv_card_mul_sum_integral_norm_pow`:
  the absolute-moment bound for an integral of a finite product.
* {forward}`MeasureTheory.sq_lintegral_le`: lower-integral Cauchy–Schwarz inequality; if $`f` and
  $`g` are a.e. measurable and $`h(x)^2 \le f(x) \cdot g(x)` almost everywhere with respect to
  $`\mu`, then
  $`\left(\int^{-} h(x) \, d\mu\right)^2 \le \left(\int^{-} f(x) \, d\mu\right) \cdot \left(\int^{-} g(x) \, d\mu\right)`.
* {forward}`MeasureTheory.MemLp.sq_integral_eq_measureReal_univ_mul_integral_sq_iff`: for a finite
  measure $`\mu` and a real function $`f` in $`L^2(\mu)`, equality
  $`\left(\int f\right)^2 = \mu(\operatorname{univ}) \int f^2` in the Cauchy–Schwarz inequality
  against the constant function $`1` holds exactly when $`f` is a.e. equal to its average.

## References

* G. B. Folland, _Real Analysis: Modern Techniques and Their Applications_, 2nd ed.,
  proof of Proposition 6.36.
* G. H. Hardy, J. E. Littlewood and G. Pólya, _Inequalities_, 2nd ed., Cambridge University
  Press, 1952, Theorem 197, for the log-convexity of moments.
* {forward}`MeasureTheory.sq_lintegral_le` is adapted from the source's lower-integral
  Cauchy–Schwarz lemma in
  [grh/src/Lib/General/Measure/IdempotentKernel.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/IdempotentKernel.lean)
  of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
  PBC), weakened to an a.e. bound.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Weighted Cauchy–Schwarz for extended nonnegative functions. The weight must be positive
and finite only where the product is nonzero, almost everywhere. -/
theorem lintegral_mul_sq_le_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g w : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hw : AEMeasurable w μ) (hw' : ∀ᵐ x ∂μ, f x * g x ≠ 0 → w x ≠ 0 ∧ w x ≠ ∞) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤
      (∫⁻ x, f x ^ 2 * w x ∂μ) * (∫⁻ x, g x ^ 2 / w x ∂μ) := by
  have h := ENNReal.lintegral_mul_norm_pow_le (p := ((2 : ℕ) : ℝ)⁻¹) (q := ((2 : ℕ) : ℝ)⁻¹)
    ((hf.pow_const (2 : ℕ)).mul hw) ((hg.pow_const (2 : ℕ)).div hw)
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (fun x ↦ (f x ^ 2 * w x) ^ ((2 : ℕ) : ℝ)⁻¹ * (g x ^ 2 / w x) ^ ((2 : ℕ) : ℝ)⁻¹)
      =ᵐ[μ] fun x ↦ f x * g x := by
    filter_upwards [hw'] with x hx
    by_cases hfg : f x * g x = 0
    · rcases mul_eq_zero.mp hfg with h | h <;> simp [h, div_eq_mul_inv]
    · obtain ⟨h₀, htop⟩ := hx hfg
      have hprod : f x ^ 2 * w x * (g x ^ 2 / w x) = (f x * g x) ^ 2 := by
        calc f x ^ 2 * w x * (g x ^ 2 / w x) = (f x ^ 2 * g x ^ 2) * (w x * (w x)⁻¹) := by
              simp only [div_eq_mul_inv]
              ac_rfl
          _ = (f x * g x) ^ 2 := by simp only [ENNReal.mul_inv_cancel h₀ htop, mul_one, mul_pow]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hprod]
      exact ENNReal.pow_rpow_inv_natCast two_ne_zero _
  simp only [Pi.mul_apply, Pi.div_apply] at h
  rw [lintegral_congr_ae heq] at h
  simpa only [mul_pow, ENNReal.rpow_inv_natCast_pow two_ne_zero] using pow_le_pow_left h 2

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- *Hölder's inequality for Young's exponents.* Let $`1 \le p \le q` and let {lean}`r` be the
exponent with $`1/p + 1/r = 1 + 1/q`. Then
$`\int^{-} k g \le \left(\int^{-} k^r g^p\right)^{1/q} \left(\int^{-} k^r\right)^{1 - 1/p} \left(\int^{-} g^p\right)^{1/p - 1/q}`.
-/
theorem lintegral_mul_le_of_inv_add_inv_eq {k g : β → ℝ≥0∞} (hk : AEMeasurable k ν)
    (hg : AEMeasurable g ν) {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    ∫⁻ y, k y * g y ∂ν ≤ (∫⁻ y, k y ^ r * g y ^ p ∂ν) ^ q⁻¹ * (∫⁻ y, k y ^ r ∂ν) ^ (1 - p⁻¹) *
      (∫⁻ y, g y ^ p ∂ν) ^ (p⁻¹ - q⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have ha : 0 ≤ q⁻¹ := by positivity
  have hb : 0 ≤ 1 - p⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp)
  have hc : 0 ≤ p⁻¹ - q⁻¹ := sub_nonneg.2 (inv_anti₀ hp0 hpq)
  have hr0 : 0 < r := inv_pos.1 (by linarith [inv_pos.2 hq0])
  have hr' : q⁻¹ + (1 - p⁻¹) = r⁻¹ := by linarith
  have hkr : r * (q⁻¹ + (1 - p⁻¹)) = 1 := by rw [hr', mul_inv_cancel₀ hr0.ne']
  have hgp : p * (q⁻¹ + (p⁻¹ - q⁻¹)) = 1 := by rw [add_sub_cancel, mul_inv_cancel₀ hp0.ne']
  -- Hölder's inequality with the three exponents `1/q`, `1 - 1/p` and `1/p - 1/q`, which add up
  -- to `1`, applied to the factorization
  -- `k g = (k ^ r g ^ p) ^ (1/q) (k ^ r) ^ (1 - 1/p) (g ^ p) ^ (1/p - 1/q)`.
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := ν) Finset.univ
    (f := ![fun y => k y ^ r * g y ^ p, fun y => k y ^ r, fun y => g y ^ p])
    (p := ![q⁻¹, 1 - p⁻¹, p⁻¹ - q⁻¹])
    (fun i _ => by
      fin_cases i
      · exact (hk.pow_const r).mul (hg.pow_const p)
      · exact hk.pow_const r
      · exact hg.pow_const p)
    (by simp [Fin.sum_univ_three]; ring)
    (fun i _ => by fin_cases i <;> [exact ha; exact hb; exact hc])
  simp only [Fin.prod_univ_three, Matrix.cons_val] at h
  refine le_trans (lintegral_mono fun y => le_of_eq ?_) h
  -- The pointwise factorization: expand the powers, split the exponents of `k y` and `g y`
  -- with `hkr` and `hgp`, and regroup.
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  calc k y * g y = k y ^ (r * (q⁻¹ + (1 - p⁻¹))) * g y ^ (p * (q⁻¹ + (p⁻¹ - q⁻¹))) := by
        rw [hkr, hgp, ENNReal.rpow_one, ENNReal.rpow_one]
    _ = _ := by
        rw [mul_add, mul_add,
          ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr0.le ha) (mul_nonneg hr0.le hb),
          ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp0.le ha) (mul_nonneg hp0.le hc)]
        ring

/-- *Hölder's inequality against an {name}`eLpNorm` factor.* For $`1 < p \le \infty` (with
$`1/\infty` read as $`0`),
$`\int^{-} k(y) g(y) \, d\nu \le \left(\int^{-} k(y)^{(1 - 1/p)^{-1}} \, d\nu\right)^{1 - 1/p} \cdot \|g\|_p`.
-/
theorem lintegral_mul_le_rpow_mul_eLpNorm {k g : β → ℝ≥0∞} (hk : AEMeasurable k ν)
    {p : ℝ≥0∞} (hp : 1 < p) :
    ∫⁻ y, k y * g y ∂ν ≤
      (∫⁻ y, k y ^ (1 - p.toReal⁻¹)⁻¹ ∂ν) ^ (1 - p.toReal⁻¹) * eLpNorm g p ν := by
  have : ENNReal.HolderTriple (1 - p⁻¹)⁻¹ p 1 :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp.le).symm
  have hp_inv_lt : p⁻¹ < 1 := ENNReal.inv_lt_one.2 hp
  have hsub_pos : 0 < 1 - p⁻¹ := tsub_pos_of_lt hp_inv_lt
  have hq0 : (1 - p⁻¹)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hq_top : (1 - p⁻¹)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hsub_pos.ne'
  have htoReal : ((1 - p⁻¹)⁻¹).toReal = (1 - p.toReal⁻¹)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp_inv_lt.le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv]
  calc ∫⁻ y, k y * g y ∂ν
      ≤ eLpNorm (k * g) 1 ν := by
        simpa only [Pi.mul_apply, eNorm_eq_self] using
          lintegral_eNorm_le_eLpNorm_one (f := k * g) (μ := ν)
    _ ≤ eLpNorm k (1 - p⁻¹)⁻¹ ν * eLpNorm g p ν :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
    _ = (∫⁻ y, k y ^ (1 - p.toReal⁻¹)⁻¹ ∂ν) ^ (1 - p.toReal⁻¹) * eLpNorm g p ν := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hk.aestronglyMeasurable, htoReal,
          one_div, inv_inv]
        simp only [eNorm_eq_self]

/-- *Hölder's inequality for a power of an $`L^P` function.* For $`P \ge 1`,
$`\int^{-} h^{P - 1} \varphi \le \|h\|_P^{P - 1} \|\varphi\|_P`; for $`P > 1` this is
{name}`ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow` in {name}`eLpNorm` form. -/
theorem lintegral_rpow_sub_one_mul_le {h φ : β → ℝ≥0∞} (hh : AEMeasurable h ν)
    (hφ : AEMeasurable φ ν) {P : ℝ} (hP : 1 ≤ P) :
    ∫⁻ y, h y ^ (P - 1) * φ y ∂ν ≤
      eLpNorm h (ENNReal.ofReal P) ν ^ (P - 1) * eLpNorm φ (ENNReal.ofReal P) ν := by
  have hP0 : 0 < P := by linarith
  have hp0 : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.2 hP0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hφ.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hP0.le, eNorm_eq_self]
  rcases hP.eq_or_lt with rfl | hP1
  · simp
  have hconj : P.HolderConjugate (P / (P - 1)) := Real.HolderConjugate.conjExponent hP1
  simp_rw [mul_comm (h _ ^ (P - 1))]
  refine (ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hconj hφ hh).trans_eq ?_
  rw [mul_comm, ← ENNReal.rpow_mul]
  congr 2
  field_simp

/-- *Hölder's inequality with weights summing to one.* For nonnegative integrable real functions
{lean}`f` and {lean}`g` and exponents $`p, q \ge 0` with $`p + q = 1`,
$`\int f^p g^q \le \left(\int f\right)^p \left(\int g\right)^q`. This is the real form of
{name}`ENNReal.lintegral_mul_norm_pow_le`. -/
theorem integral_rpow_mul_rpow_le {f g : β → ℝ} (hf0 : 0 ≤ᵐ[ν] f) (hg0 : 0 ≤ᵐ[ν] g)
    (hf : Integrable f ν) (hg : Integrable g ν) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    ∫ x, f x ^ p * g x ^ q ∂ν ≤ (∫ x, f x ∂ν) ^ p * (∫ x, g x ∂ν) ^ q := by
  have hfi := integral_nonneg_of_ae hf0
  have hgi := integral_nonneg_of_ae hg0
  have hrhs := mul_nonneg (Real.rpow_nonneg hfi p) (Real.rpow_nonneg hgi q)
  by_cases hi : Integrable (fun x ↦ f x ^ p * g x ^ q) ν
  swap
  · rwa [integral_undef hi]
  have hpos : 0 ≤ᵐ[ν] fun x ↦ f x ^ p * g x ^ q := by
    filter_upwards [hf0, hg0] with x hfx hgx
    exact mul_nonneg (Real.rpow_nonneg hfx p) (Real.rpow_nonneg hgx q)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs, ofReal_integral_eq_lintegral_ofReal hi hpos,
    ENNReal.ofReal_mul (Real.rpow_nonneg hfi p), ← ENNReal.ofReal_rpow_of_nonneg hfi hp,
    ← ENNReal.ofReal_rpow_of_nonneg hgi hq, ofReal_integral_eq_lintegral_ofReal hf hf0,
    ofReal_integral_eq_lintegral_ofReal hg hg0]
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (ENNReal.lintegral_mul_norm_pow_le
    hf.aemeasurable.ennreal_ofReal hg.aemeasurable.ennreal_ofReal hp hq hpq)
  filter_upwards [hf0, hg0] with x hfx hgx
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hfx p), ENNReal.ofReal_rpow_of_nonneg hfx hp,
    ENNReal.ofReal_rpow_of_nonneg hgx hq]

/-- *Log-convexity of moments.* For an a.e.-measurable $`f : \beta \to \mathbb{R}\ge0\infty`,
nonnegative exponents {lean}`r` and {lean}`s`, and $`0 \le t \le 1`,
$`\int^{-} f^{(1 - t) r + t s} \le \left(\int^{-} f^r\right)^{1 - t} \left(\int^{-} f^s\right)^t`.
No finiteness hypothesis is needed in $`\mathbb{R}\ge0\infty`. -/
theorem lintegral_rpow_le_rpow_mul_rpow {f : β → ℝ≥0∞} (hf : AEMeasurable f ν) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∫⁻ x, f x ^ ((1 - t) * r + t * s) ∂ν ≤
      (∫⁻ x, f x ^ r ∂ν) ^ (1 - t) * (∫⁻ x, f x ^ s ∂ν) ^ t := by
  have ht₁' : 0 ≤ 1 - t := sub_nonneg.2 ht₁
  calc ∫⁻ x, f x ^ ((1 - t) * r + t * s) ∂ν = ∫⁻ x, (f x ^ r) ^ (1 - t) * (f x ^ s) ^ t ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _
          (mul_nonneg hr ht₁') (mul_nonneg hs ht₀), mul_comm r, mul_comm s]
    _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le (hf.pow_const r) (hf.pow_const s) ht₁' ht₀
          (sub_add_cancel 1 t)

/-- *Log-convexity of exponential moments.* For a.e.-measurable real functions {lean}`f` and
{lean}`g` and weights $`a, b \ge 0` with $`a + b = 1`,
$`\int^{-} \exp(a f + b g) \le \left(\int^{-} \exp f\right)^a \left(\int^{-} \exp g\right)^b`. This
is Hölder's inequality for $`\exp f` and $`\exp g`; no finiteness hypothesis is needed in
$`\mathbb{R}\ge0\infty`. -/
theorem lintegral_ofReal_exp_mul_add_mul_le {f g : β → ℝ} (hf : AEMeasurable f ν)
    (hg : AEMeasurable g ν) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * f x + b * g x)) ∂ν ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν) ^ a *
        (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂ν) ^ b := by
  refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_) (ENNReal.lintegral_mul_norm_pow_le
    hf.exp.ennreal_ofReal hg.exp.ennreal_ofReal ha hb hab)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm a, mul_comm b]

/-- *Hölder's inequality for a geometric mean in $`L^r`.* For $`1 \le q` and $`0 < r`, the geometric
mean $`\Psi^{1 / q} \Phi^{1 - 1 / q}` of two a.e. measurable functions satisfies
$`\|\Psi^{1 / q} \Phi^{1 - 1 / q}\|_r \le \|\Psi\|_r^{1 / q} \|\Phi\|_r^{1 - 1 / q}`, written with
integrals. This is {name}`ENNReal.lintegral_mul_norm_pow_le` for $`\Psi^r` and $`\Phi^r` with the
weights $`1 / q` and $`1 - 1 / q`. -/
theorem lintegral_rpow_mul_rpow_rpow_le {Ψ Φ : β → ℝ≥0∞} (hΨ : AEMeasurable Ψ ν)
    (hΦ : AEMeasurable Φ ν) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    (∫⁻ x, (Ψ x ^ q⁻¹ * Φ x ^ ((q - 1) / q)) ^ r ∂ν) ^ r⁻¹ ≤
      (∫⁻ x, Ψ x ^ r ∂ν) ^ (q * r)⁻¹ * (∫⁻ x, Φ x ^ r ∂ν) ^ ((q - 1) / (q * r)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  calc _ ≤ ((∫⁻ x, Ψ x ^ r ∂ν) ^ q⁻¹ * (∫⁻ x, Φ x ^ r ∂ν) ^ ((q - 1) / q)) ^ r⁻¹ := by
        gcongr
        refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_)
          (ENNReal.lintegral_mul_norm_pow_le (hΨ.pow_const r) (hΦ.pow_const r)
            (inv_nonneg.2 hq0.le) (div_nonneg (by linarith) hq0.le) (by field_simp; ring))
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, mul_comm r]
    _ = _ := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

/-- *Hölder's inequality for a power times a norm.* If {lean}`p'` and {lean}`p` are conjugate
exponents and $`(\gamma - 1) p' = q`, then
$`\int^{-} w^{\gamma - 1} \|g\|_e \le \left(\int^{-} w^q\right)^{1/p'} \|g\|_{L^p}`. -/
theorem lintegral_ofReal_rpow_mul_eNorm_le {F : Type*} [NormedAddCommGroup F] {w : β → ℝ}
    {g : β → F} (hw : AEMeasurable w ν) (hg : AEStronglyMeasurable g ν) {p : ℝ≥0∞} {γ p' q : ℝ}
    (hconj : p'.HolderConjugate p.toReal) (hγp' : (γ - 1) * p' = q) :
    ∫⁻ x, ENNReal.ofReal (w x) ^ (γ - 1) * ‖g x‖ₑ ∂ν ≤
      (∫⁻ x, ENNReal.ofReal (w x) ^ q ∂ν) ^ p'⁻¹ * eLpNorm g p ν := by
  have hp : 0 < p.toReal := zero_lt_one.trans hconj.symm.lt
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (f := fun x => ENNReal.ofReal (w x) ^ (γ - 1)) (g := fun x => ‖g x‖ₑ)
    ((ENNReal.measurable_ofReal.comp_aemeasurable hw).pow_const _) hg.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.toReal_pos_iff.1 hp).1.ne'
    (ENNReal.toReal_pos_iff.1 hp).2.ne hg]
  refine h.trans_eq ?_
  simp_rw [← ENNReal.rpow_mul, hγp', one_div]

/-- *Weighted Young inequality for a pairing.* For a nonnegative weight {lean}`w` and $`\delta > 0`,

$`\int w \langle G, \eta\rangle \le (\delta / 2) \int w \|\eta\|^2 + (2 \delta)^{-1} \int w \|G\|^2`,

provided the two integrals on the right exist. -/
theorem integral_mul_inner_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {w : β → ℝ} {G η : β → F} (hw : ∀ z, 0 ≤ w z)
    (hη : Integrable (fun z ↦ w z * ‖η z‖ ^ 2) ν) (hG : Integrable (fun z ↦ w z * ‖G z‖ ^ 2) ν)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, w z * ⟪G z, η z⟫_ℝ ∂ν ≤
      δ / 2 * (∫ z, w z * ‖η z‖ ^ 2 ∂ν) + 1 / (2 * δ) * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
  have i₁ := hη.const_mul (δ / 2)
  have i₂ := hG.const_mul (1 / (2 * δ))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  by_cases hi : Integrable (fun z ↦ w z * ⟪G z, η z⟫_ℝ) ν
  · refine integral_mono hi (i₁.add i₂) fun z ↦ ?_
    have h := real_inner_le_norm (G z) (η z)
    have hq : ‖G z‖ * ‖η z‖ ≤ δ / 2 * ‖η z‖ ^ 2 + 1 / (2 * δ) * ‖G z‖ ^ 2 := by
      have e : δ / 2 * ‖η z‖ ^ 2 + 1 / (2 * δ) * ‖G z‖ ^ 2 =
          (δ ^ 2 * ‖η z‖ ^ 2 + ‖G z‖ ^ 2) / (2 * δ) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (δ * ‖η z‖ - ‖G z‖)]
    have := mul_le_mul_of_nonneg_left (h.trans hq) (hw z)
    linarith
  · rw [integral_undef hi]
    exact integral_nonneg fun z ↦ by
      have := hw z
      positivity

/-- *Comparing weighted $`L^2` integrals.* A pointwise comparison $`w \le E W` of the nonnegative
weight {lean}`w` with {lean}`W` integrates against $`\|g\|^2`:
$`\int w \|g\|^2 \le E \int W \|g\|^2`, provided the integral on the right exists. -/
theorem integral_mul_norm_sq_le_mul_of_le {F : Type*} [NormedAddCommGroup F] {w W : β → ℝ}
    {g : β → F} {E : ℝ} (hw : ∀ z, 0 ≤ w z) (hwW : ∀ z, w z ≤ E * W z)
    (hW : Integrable (fun z ↦ W z * ‖g z‖ ^ 2) ν) :
    ∫ z, w z * ‖g z‖ ^ 2 ∂ν ≤ E * ∫ z, W z * ‖g z‖ ^ 2 ∂ν := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ mul_nonneg (hw z) (sq_nonneg _))
    (hW.const_mul E) (ae_of_all _ fun z ↦ ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hwW z) (sq_nonneg ‖g z‖)

/-- *Coercivity bounds a weighted norm.* For a nonnegative weight {lean}`w` and $`\delta > 0`, the
weighted coercivity $`\delta \int w \|\eta\|^2 \le \int w \langle G, \eta\rangle` gives
$`\int w \|\eta\|^2 \le \delta^{-2} \int w \|G\|^2`, provided the integrals of $`w \|\eta\|^2` and
$`w \|G\|^2` exist. -/
theorem integral_mul_norm_sq_le_of_mul_le_integral_mul_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {w : β → ℝ} {G η : β → F} (hw : ∀ z, 0 ≤ w z)
    (hη : Integrable (fun z ↦ w z * ‖η z‖ ^ 2) ν) (hG : Integrable (fun z ↦ w z * ‖G z‖ ^ 2) ν)
    {δ : ℝ} (hδ : 0 < δ) (h : δ * (∫ z, w z * ‖η z‖ ^ 2 ∂ν) ≤ ∫ z, w z * ⟪G z, η z⟫_ℝ ∂ν) :
    ∫ z, w z * ‖η z‖ ^ 2 ∂ν ≤ 1 / δ ^ 2 * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
  have hP := integral_mul_inner_le hw hη hG hδ
  -- `δ I ≤ δ I / 2 + J / (2 δ)`, so `δ² I ≤ J`.
  have h₁ : δ / 2 * ∫ z, w z * ‖η z‖ ^ 2 ∂ν ≤ 1 / (2 * δ) * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
    linarith [h.trans hP]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  calc (∫ z, w z * ‖η z‖ ^ 2 ∂ν) * δ ^ 2 = 2 * δ * (δ / 2 * ∫ z, w z * ‖η z‖ ^ 2 ∂ν) := by ring
    _ ≤ 2 * δ * (1 / (2 * δ) * ∫ z, w z * ‖G z‖ ^ 2 ∂ν) := by gcongr
    _ = ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by field_simp

/-- *Coercivity with a comparable weight.* If the nonnegative weights satisfy $`w \le E W` and
$`W \le E w`, then the weighted coercivity
$`\delta \int W \|\eta\|^2 \le \int W \langle G, \eta\rangle` with $`\delta > 0` gives
$`\int w \|\eta\|^2 \le E^2 / \delta^2 \int w \|G\|^2`. This transfers an estimate proved with a
convenient weight {lean}`W`, such as a smoothing of {lean}`w`, to the weight {lean}`w`. -/
theorem integral_mul_norm_sq_le_of_mul_le_integral_mul_inner_of_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {w W : β → ℝ} {G η : β → F} {δ E : ℝ}
    (hδ : 0 < δ) (hE : 0 ≤ E) (hw : ∀ z, 0 ≤ w z) (hW : ∀ z, 0 ≤ W z)
    (hwW : ∀ z, w z ≤ E * W z) (hWw : ∀ z, W z ≤ E * w z)
    (hWη : Integrable (fun z ↦ W z * ‖η z‖ ^ 2) ν) (hWG : Integrable (fun z ↦ W z * ‖G z‖ ^ 2) ν)
    (hwG : Integrable (fun z ↦ w z * ‖G z‖ ^ 2) ν)
    (h : δ * (∫ z, W z * ‖η z‖ ^ 2 ∂ν) ≤ ∫ z, W z * ⟪G z, η z⟫_ℝ ∂ν) :
    ∫ z, w z * ‖η z‖ ^ 2 ∂ν ≤ E * E / δ ^ 2 * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
  calc ∫ z, w z * ‖η z‖ ^ 2 ∂ν ≤ E * ∫ z, W z * ‖η z‖ ^ 2 ∂ν :=
        integral_mul_norm_sq_le_mul_of_le hw hwW hWη
    _ ≤ E * (1 / δ ^ 2 * (E * ∫ z, w z * ‖G z‖ ^ 2 ∂ν)) := by
      gcongr
      exact (integral_mul_norm_sq_le_of_mul_le_integral_mul_inner hW hWη hWG hδ h).trans
        (by gcongr; exact integral_mul_norm_sq_le_mul_of_le hW hWw hwG)
    _ = E * E / δ ^ 2 * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by ring

/-- *Hölder's inequality with a bounded weight, at exponent {lean}`γ`.* On a finite measure space,
let {lean}`θ` be a measurable weight with $`0 \le \theta \le K` almost everywhere, let
$`\gamma \ge 1`, and let $`\|g\| \in L^{\gamma q}` for a pair of Hölder conjugate exponents
$`q, q'`. Then
$`\int \theta^\gamma \|g\|^\gamma \le \left(K^{\gamma q' - 1} \int \theta\right)^{1/q'} \left(\int \|g\|^{\gamma q}\right)^{1/q}`.
-/
theorem integral_rpow_mul_norm_rpow_le_of_ae_le {E : Type*} [NormedAddCommGroup E]
    [IsFiniteMeasure ν] {θ : β → ℝ} {g : β → E} {K γ q q' : ℝ} (hγ : 1 ≤ γ)
    (hq : q.HolderConjugate q') (hθm : AEStronglyMeasurable θ ν)
    (hθ : ∀ᵐ x ∂ν, 0 ≤ θ x ∧ θ x ≤ K) (hg : MemLp g (ENNReal.ofReal (γ * q)) ν) :
    ∫ x, θ x ^ γ * ‖g x‖ ^ γ ∂ν ≤
      (K ^ (γ * q' - 1) * ∫ x, θ x ∂ν) ^ q'⁻¹ * (∫ x, ‖g x‖ ^ (γ * q) ∂ν) ^ q⁻¹ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hθi : Integrable θ ν := Integrable.of_bound hθm K (hθ.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  -- Hölder's inequality with exponents `q'` and `q`.
  have hgγ : MemLp (fun x => ‖g x‖ ^ γ) (ENNReal.ofReal q) ν := by
    have h := hg.norm_rpow_div (q := ENNReal.ofReal γ) (Or.inr (by simpa using hγ0))
      ENNReal.ofReal_ne_top
    rwa [← ENNReal.ofReal_div_of_pos hγ0, ENNReal.toReal_ofReal hγ0.le,
      show γ * q / γ = q by field_simp] at h
  have hθγ : MemLp (fun x => θ x ^ γ) (ENNReal.ofReal q') ν :=
    MemLp.of_bound (hθm.aemeasurable.pow_const γ).aestronglyMeasurable (K ^ γ)
      (hθ.mono fun x hx => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
        exact Real.rpow_le_rpow hx.1 hx.2 hγ0.le)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hq.symm
    (hθ.mono fun x hx => Real.rpow_nonneg hx.1 γ)
    (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg (g x)) γ) hθγ hgγ
  -- Since `0 ≤ θ ≤ K`, `(θ^γ)^q' = θ^(γq' - 1) θ ≤ K^(γq' - 1) θ`.
  have hθq : ∫ x, (θ x ^ γ) ^ q' ∂ν ≤ K ^ (γ * q' - 1) * ∫ x, θ x ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (hθ.mono fun x hx => Real.rpow_nonneg
      (Real.rpow_nonneg hx.1 γ) q') (hθi.const_mul _) (hθ.mono fun x hx => ?_)
    have h1 : 0 < γ * q' - 1 := by nlinarith [hq.symm.lt]
    calc (θ x ^ γ) ^ q' = θ x ^ (γ * q' - 1) * θ x := by
          rw [← Real.rpow_mul hx.1, ← Real.rpow_add_one' hx.1 (by linarith), sub_add_cancel]
      _ ≤ K ^ (γ * q' - 1) * θ x :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 hx.2 h1.le) hx.1
  have hgq : ∫ x, (‖g x‖ ^ γ) ^ q ∂ν = ∫ x, ‖g x‖ ^ (γ * q) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x => (Real.rpow_mul (norm_nonneg _) γ q).symm)
  refine hHolder.trans ?_
  rw [hgq, one_div, one_div]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg_of_ae
    (hθ.mono fun x hx => Real.rpow_nonneg (Real.rpow_nonneg hx.1 γ) q')) hθq hq.symm.inv_nonneg)
    (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)

/-- *Hölder's inequality with a bounded weight, for averages.* Let {lean}`θ` be a measurable weight
with $`0 \le \theta \le K` almost everywhere on a set {lean}`s`, let $`\gamma \ge 1`, and let
$`\|g\| \in L^{\gamma q}(s)` for a pair of Hölder conjugate exponents $`q, q'`. Then
$`⨍_s \theta^\gamma \|g\|^\gamma \le \left(K^{\gamma q' - 1} ⨍_s \theta\right)^{1/q'} \left(⨍_s \|g\|^{\gamma q}\right)^{1/q}`:
the normalization $`|s|^{-1} = |s|^{-1/q'} |s|^{-1/q}` splits between the two factors. -/
theorem setAverage_rpow_mul_norm_rpow_le_of_ae_le {E : Type*} [NormedAddCommGroup E] {s : Set β}
    {θ : β → ℝ} {g : β → E} {K γ q q' : ℝ} (hγ : 1 ≤ γ)
    (hq : q.HolderConjugate q') (hθm : AEStronglyMeasurable θ (ν.restrict s))
    (hθ : ∀ᵐ x ∂ν.restrict s, 0 ≤ θ x ∧ θ x ≤ K)
    (hg : MemLp g (ENNReal.ofReal (γ * q)) (ν.restrict s)) :
    ⨍ x in s, θ x ^ γ * ‖g x‖ ^ γ ∂ν ≤
      (K ^ (γ * q' - 1) * ⨍ x in s, θ x ∂ν) ^ q'⁻¹ * (⨍ x in s, ‖g x‖ ^ (γ * q) ∂ν) ^ q⁻¹ := by
  -- On a set of infinite measure every average vanishes.
  rcases eq_or_ne (ν s) ∞ with hs | hs
  · simp only [setAverage_eq, measureReal_def, hs, ENNReal.toReal_top, inv_zero, zero_smul]
    rw [mul_zero, Real.zero_rpow (inv_ne_zero hq.symm.pos.ne'), zero_mul]
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hs
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_left_comm (K ^ (γ * q' - 1)), Real.mul_rpow_mul_mul_rpow_of_add_eq_one
      (inv_nonneg.2 measureReal_nonneg) hq.symm.inv_add_inv_eq_one]
  exact mul_le_mul_of_nonneg_left (integral_rpow_mul_norm_rpow_le_of_ae_le hγ hq hθm hθ hg)
    (inv_nonneg.2 measureReal_nonneg)

/-- *Hölder's inequality with a bounded weight.* On a finite measure space, let {lean}`θ` be a
measurable weight with $`0 \le \theta \le K` almost everywhere, and let $`\|g\| \in L^{2q}` for a
pair of Hölder conjugate exponents $`q, q'`. Then
$`\int \theta^2 \|g\|^2 \le \left(K^{2q' - 1} \int \theta\right)^{1/q'} \left(\int \|g\|^{2q}\right)^{1/q}`.
This is the case $`\gamma = 2` of {name}`TauCeti.integral_rpow_mul_norm_rpow_le_of_ae_le`. -/
theorem integral_sq_mul_norm_sq_le_of_ae_le {E : Type*} [NormedAddCommGroup E]
    [IsFiniteMeasure ν] {θ : β → ℝ} {g : β → E} {K q q' : ℝ} (hq : q.HolderConjugate q')
    (hθm : AEStronglyMeasurable θ ν) (hθ : ∀ᵐ x ∂ν, 0 ≤ θ x ∧ θ x ≤ K)
    (hg : MemLp g (ENNReal.ofReal (2 * q)) ν) :
    ∫ x, θ x ^ 2 * ‖g x‖ ^ 2 ∂ν ≤
      (K ^ (2 * q' - 1) * ∫ x, θ x ∂ν) ^ q'⁻¹ * (∫ x, ‖g x‖ ^ (2 * q) ∂ν) ^ q⁻¹ := by
  simpa only [Real.rpow_two] using
    integral_rpow_mul_norm_rpow_le_of_ae_le one_le_two hq hθm hθ hg

/-- *Averaged form of a decay estimate with a Hölder-controlled error.* Let $`|t| = \delta^N |s|`
with $`\delta > 0` and $`0 < |s| < \infty`, let {lean}`θ` be measurable on {lean}`s` with
$`0 \le \theta \le K` there, and let $`\|g\| \in L^{2q}(s)` for a pair of Hölder conjugate exponents
$`q, q'`. If

$`\int_t f \le C_1 \delta^{N + 2} \int_s F + C_2 \left(M \int_s \theta^2 \|g\|^2 + \int_s G\right)`

with $`C_2, M \ge 0`, then

$`⨍_t f \le C_1 \delta^2 ⨍_s F + C_2 \delta^{-N} \left(M \left(K^{2q' - 1} ⨍_s \theta\right)^{1/q'} \left(⨍_s \|g\|^{2q}\right)^{1/q} + ⨍_s G\right)`.

This passes a Campanato-type decay estimate with a coefficient error to averages, which are
invariant under dilations. -/
theorem setAverage_le_of_setIntegral_le_add_sq_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    {s t : Set β} {f F G θ : β → ℝ} {g : β → E} {C₁ C₂ K M δ q q' : ℝ} {N : ℕ}
    (hs : 0 < ν.real s) (hδ : 0 < δ) (ht : ν.real t = δ ^ N * ν.real s) (hC₂ : 0 ≤ C₂)
    (hM : 0 ≤ M) (hq : q.HolderConjugate q') (hθm : AEStronglyMeasurable θ (ν.restrict s))
    (hθ : ∀ᵐ x ∂ν.restrict s, 0 ≤ θ x ∧ θ x ≤ K)
    (hg : MemLp g (ENNReal.ofReal (2 * q)) (ν.restrict s))
    (h : ∫ x in t, f x ∂ν ≤ C₁ * δ ^ (N + 2) * ∫ x in s, F x ∂ν +
      C₂ * (M * ∫ x in s, θ x ^ 2 * ‖g x‖ ^ 2 ∂ν + ∫ x in s, G x ∂ν)) :
    ⨍ x in t, f x ∂ν ≤ C₁ * δ ^ 2 * ⨍ x in s, F x ∂ν +
      C₂ * δ⁻¹ ^ N * (M * ((K ^ (2 * q' - 1) * ⨍ x in s, θ x ∂ν) ^ q'⁻¹ *
        (⨍ x in s, ‖g x‖ ^ (2 * q) ∂ν) ^ q⁻¹) + ⨍ x in s, G x ∂ν) := by
  have : IsFiniteMeasure (ν.restrict s) :=
    isFiniteMeasure_restrict.2 fun h => by simp [Measure.real, h] at hs
  have hΘ := integral_sq_mul_norm_sq_le_of_ae_le hq hθm hθ hg
  simp only [setAverage_eq, smul_eq_mul, ht]
  set V := ν.real s
  set Iθ := ∫ x in s, θ x ∂ν
  set Ig := ∫ x in s, ‖g x‖ ^ (2 * q) ∂ν
  have hsplit : (K ^ (2 * q' - 1) * (V⁻¹ * Iθ)) ^ q'⁻¹ * (V⁻¹ * Ig) ^ q⁻¹ =
      V⁻¹ * ((K ^ (2 * q' - 1) * Iθ) ^ q'⁻¹ * Ig ^ q⁻¹) := by
    rw [mul_left_comm (K ^ (2 * q' - 1)) V⁻¹ Iθ]
    exact Real.mul_rpow_mul_mul_rpow_of_add_eq_one (inv_nonneg.2 hs.le)
      hq.symm.inv_add_inv_eq_one
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hΘ hM) le_rfl) hC₂))) (by positivity)).trans_eq ?_
  have hV0 : V ≠ 0 := hs.ne'
  rw [inv_pow]
  field_simp
  ring
end TauCeti

namespace MeasureTheory

open scoped ENNReal

/-- For a nonempty finite set {lean}`s` of cardinality $`k`, the norm of the integral of the product
over {lean}`s` is bounded by the average of the $`k`th absolute moments. No independence or
finiteness of the underlying measure is needed. -/
theorem norm_integral_prod_le_inv_card_mul_sum_integral_norm_pow {Ω ι 𝕜 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedCommRing 𝕜] [NormedSpace ℝ 𝕜]
    (f : ι → Ω → 𝕜) {s : Finset ι} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, Integrable (fun x ↦ ‖f i x‖ ^ s.card) μ) :
    ‖∫ x, ∏ i ∈ s, f i x ∂μ‖ ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ∫ x, ‖f i x‖ ^ s.card ∂μ := by
  classical
  have hk : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hpoint (x : Ω) : ‖∏ i ∈ s, f i x‖ ≤
      ∑ i ∈ s, (s.card : ℝ)⁻¹ * ‖f i x‖ ^ s.card := by
    refine (Finset.norm_prod_le' s hs (fun i ↦ f i x)).trans ?_
    have h := Real.geom_mean_le_arith_mean_weighted s
      (fun _ : ι ↦ (s.card : ℝ)⁻¹)
      (fun i ↦ ‖f i x‖ ^ s.card)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (by simp [hk]) (fun _ _ ↦ by positivity)
    convert h using 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hk,
      Real.rpow_one]
  have hbound := norm_integral_le_of_norm_le
    (integrable_finsetSum _ fun i hi ↦ (hf i hi).const_mul (s.card : ℝ)⁻¹)
    (Filter.Eventually.of_forall hpoint)
  simpa only [integral_finsetSum _ fun i hi ↦ (hf i hi).const_mul _, integral_const_mul,
    Finset.mul_sum] using hbound

/-- *Cauchy–Schwarz inequality for lower Lebesgue integrals.* If {lean}`f` and {lean}`g` are a.e.
measurable and $`h(x)^2 \le f(x) \cdot g(x)` almost everywhere with respect to {lean}`μ`, then
{lean}`(∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ)`. -/
theorem sq_lintegral_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f g h : Z → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (h_sq : ∀ᵐ x ∂μ, h x ^ 2 ≤ f x * g x) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) := by
  rw [ENNReal.sq_le_mul_iff]
  calc ∫⁻ x, h x ∂μ
      ≤ ∫⁻ x, f x ^ (2 : ℝ)⁻¹ * g x ^ (2 : ℝ)⁻¹ ∂μ :=
        lintegral_mono_ae (h_sq.mono fun _ hx ↦ ENNReal.sq_le_mul_iff.mp hx)
    _ ≤ (∫⁻ x, f x ∂μ) ^ (2 : ℝ)⁻¹ * (∫⁻ x, g x ∂μ) ^ (2 : ℝ)⁻¹ :=
        ENNReal.lintegral_mul_norm_pow_le hf hg (by positivity) (by positivity) (by norm_num)

/-- *The equality case of the Cauchy–Schwarz inequality against a constant.* For a finite measure
{lean}`μ` and a real function {lean}`f` in $`L^2(\mu)`,
$`\left(\int f\right)^2 = \mu(\operatorname{univ}) \int f^2` if and only if {lean}`f` is almost
everywhere equal to its average {lean}`⨍ x, f x ∂μ`. -/
theorem MemLp.sq_integral_eq_measureReal_univ_mul_integral_sq_iff {Z : Type*}
    [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] {f : Z → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 = μ.real Set.univ * ∫ x, f x ^ 2 ∂μ ↔ f =ᵐ[μ] fun _ ↦ ⨍ x, f x ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [Filter.EventuallyEq]
  have hM : μ.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  constructor
  · intro heq
    -- Equality in Jensen's inequality for the strictly convex function `x ↦ x ^ 2`.
    refine ((Even.strictConvexOn_pow even_two two_ne_zero).ae_eq_const_or_map_average_lt
      (continuous_pow 2).continuousOn isClosed_univ (by simp) (hf.integrable one_le_two)
      hf.integrable_sq).resolve_right (Eq.not_gt ?_)
    simp only [average_eq, smul_eq_mul, mul_pow, heq]
    field_simp
  · intro h
    have hsq : ∫ x, f x ^ 2 ∂μ = μ.real Set.univ * (⨍ x, f x ∂μ) ^ 2 := by
      rw [integral_congr_ae (h.mono fun x hx ↦ congrArg (· ^ 2) hx), integral_const, smul_eq_mul]
    rw [hsq, average_eq, smul_eq_mul]
    field_simp

end MeasureTheory
