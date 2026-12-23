/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplace's method by change of variables

Let $`p : \mathbb{R} \to \mathbb{R}` and let $`q` take values in a real normed space, and consider
the Laplace integral $`I(x) = \int_a^{\infty} e^{-x p(t)} q(t) dt` as $`x \to +\infty`. Suppose that
$`p` is continuous on $`[a, b]` with derivative $`p' > 0` on $`(a, b)`, so that $`v = p(t) - p(a)`
is an increasing change of variables from $`(a, b)` onto $`(0, p(b) - p(a))`, and that
$`p(t) \ge p(a) + \eta` for $`t \ge b`, with $`\eta > 0`. Write the amplitude in the new variable as
$`f`, that is $`q(t) = p'(t) f(p(t) - p(a))` on $`(a, b)`; equivalently $`f(v) = q(t) \frac{dt}{dv}`
(DLMF 2.3.14). Then

$`e^{x p(a)} \int_a^b e^{-x p(t)} q(t) dt = \int_0^{p(b) - p(a)} e^{-x v} f(v) dv`,

a Laplace transform to which Watson's lemma applies, while
$`e^{x p(a)} \int_b^{\infty} e^{-x p(t)} q(t) dt` is $`O(e^{-\eta x})` once
$`t \mapsto e^{-x_0 p(t)} q(t)` is integrable. Consequently, for complex $`q`, if
$`f(v) \sim \sum c_s v^{\alpha_s - 1}` as $`v \to 0+` with $`\operatorname{Re} \alpha_s > 0`, then

$`e^{x p(a)} I(x) \sim \sum \Gamma(\alpha_s) c_s x^{-\alpha_s}`   as $`x \to +\infty`.

This is the reduction of Laplace's method to Watson's lemma in DLMF §2.3(iii). In the classical
setting $`p(t) - p(a) \sim \sum p_s (t - a)^{s+\mu}` and
$`q(t) \sim \sum q_s (t - a)^{s+\lambda-1}`, DLMF 2.3.16 gives the transformed amplitude $`f` such
an expansion, with $`\alpha_s = (s + \lambda)/\mu` and the coefficients
{name (scope := "TauCeti.Analysis.Asymptotics.LaplaceMethod.Coefficients")}`Asymptotics.laplaceCoeff`;
that expansion of $`f` is not proved in this file.

## Main results

* {forward}`Asymptotics.exp_mul_smul_setIntegral_Ioo_eq`: the change of variables $`v = p(t) - p(a)`
  on $`(a, b)`, and {forward}`Asymptotics.integrableOn_Ioo_iff_of_eq_deriv_smul`, its integrability
  form.
* {forward}`Asymptotics.isBigO_exp_mul_smul_setIntegral_Ici`: the integral over $`[b, \infty)`,
  where $`p` stays above $`p(a) + \eta`, is exponentially small after multiplication by
  $`e^{x p(a)}`.
* {forward}`Asymptotics.hasAsymptoticExpansion_laplace_method_of_eq_deriv_smul`: Laplace's method
  for a phase whose transformed amplitude $`f` has a Watson expansion at $`0+`.

## References

* \[DLMF\] _NIST Digital Library of Mathematical Functions_, §2.3(iii),
  {url}`https://dlmf.nist.gov/2.3#iii`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Asymptotics

variable {p p' : ℝ → ℝ} {a b : ℝ}

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q f : ℝ → E}

/-- The substitution $`v = p(t) - p(a)` of Laplace's method: if {lean}`p` is continuous on $`[a, b]`
with positive derivative on $`(a, b)`, then $`t \mapsto p(t) - p(a)` maps $`(a, b)` injectively onto
$`(0, p(b) - p(a))`. -/
private lemma image_sub_Ioo_and_injOn (hab : a < b) (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t) :
    (fun t => p t - p a) '' Ioo a b = Ioo 0 (p b - p a) ∧
      InjOn (fun t => p t - p a) (Ioo a b) := by
  have hmono := TauCeti.strictMonoOn_Icc_of_hasDerivAt_pos hpc hpd hpos
  refine ⟨?_, fun _ hs _ ht h =>
    hmono.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (sub_left_inj.mp h)⟩
  have himage : (fun t => p t - p a) '' Ioo a b = (fun v => v - p a) '' (p '' Ioo a b) :=
    (image_image (fun v => v - p a) p (Ioo a b)).symm
  rw [himage, hpc.image_Ioo_of_strictMonoOn hab.le hmono, image_sub_const_Ioo, sub_self]

/-- Integrability is preserved by the change of variables of Laplace's method. If {lean}`p` is
continuous on $`[a, b]` with derivative $`p' > 0` on $`(a, b)`, and $`q(t) = p'(t) f(p(t) - p(a))`
on $`(a, b)`, then {lean}`f` is integrable on $`(0, p(b) - p(a))` exactly when {lean}`q` is
integrable on $`(a, b)`. -/
theorem integrableOn_Ioo_iff_of_eq_deriv_smul (hab : a < b) (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t)
    (hqf : ∀ t ∈ Ioo a b, q t = p' t • f (p t - p a)) :
    IntegrableOn f (Ioo 0 (p b - p a)) ↔ IntegrableOn q (Ioo a b) := by
  obtain ⟨himage, hinj⟩ := image_sub_Ioo_and_injOn hab hpc hpd hpos
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht => ((hpd t ht).sub_const (p a)).hasDerivWithinAt) hinj]
  exact integrableOn_congr_fun (fun t ht => by rw [abs_of_pos (hpos t ht), hqf t ht])
    measurableSet_Ioo

/-- *The change of variables of Laplace's method* (DLMF 2.3.14). If {lean}`p` is continuous on
$`[a, b]` with derivative $`p' > 0` on $`(a, b)`, and $`q(t) = p'(t) f(p(t) - p(a))` on $`(a, b)`,
then for every {lean}`x`,
$`e^{x p(a)} \int_a^b e^{-x p(t)} q(t) dt = \int_0^{p(b) - p(a)} e^{-x v} f(v) dv`. -/
theorem exp_mul_smul_setIntegral_Ioo_eq (hab : a < b) (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t)
    (hqf : ∀ t ∈ Ioo a b, q t = p' t • f (p t - p a)) (x : ℝ) :
    Real.exp (x * p a) • ∫ t in Ioo a b, Real.exp (-x * p t) • q t =
      ∫ v in Ioo 0 (p b - p a), Real.exp (-x * v) • f v := by
  obtain ⟨himage, hinj⟩ := image_sub_Ioo_and_injOn hab hpc hpd hpos
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht => ((hpd t ht).sub_const (p a)).hasDerivWithinAt) hinj, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [abs_of_pos (hpos t ht), hqf t ht, smul_smul]
  rw [mul_comm (p' t), ← mul_assoc, ← Real.exp_add,
    show x * p a + -x * p t = -x * (p t - p a) by ring]

/-- If $`t \mapsto e^{-x_0 p(t)} q(t)` is integrable on $`(a, \infty)` and {lean}`p` is continuous
on $`[a, b]`, then $`t \mapsto e^{-x p(t)} q(t)` is integrable on $`[a, b]` for every {lean}`x`. -/
private lemma integrableOn_Icc_exp_neg_mul_smul (hpc : ContinuousOn p (Icc a b)) {x₀ : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ioi a)) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Icc a b) := by
  have h : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Icc a b) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 (hint.mono_set Ioc_subset_Ioi_self)
  have hc : ContinuousOn (fun t => Real.exp ((x₀ - x) * p t)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hpc)
  refine (h.continuousOn_smul hc isCompact_Icc).congr_fun (fun t _ => ?_) measurableSet_Icc
  simp only [smul_smul, ← Real.exp_add]
  rw [show (x₀ - x) * p t + -x₀ * p t = -x * p t by ring]

/-- *The tail of Laplace's method is exponentially small.* If $`p(t) \ge p(a) + \eta` for $`t \ge b`
and $`t \mapsto e^{-x_0 p(t)} q(t)` is integrable on $`[b, \infty)`, then
$`e^{x p(a)} \int_b^{\infty} e^{-x p(t)} q(t) dt = O(e^{-\eta x})` as $`x \to +\infty`. -/
theorem isBigO_exp_mul_smul_setIntegral_Ici {η x₀ : ℝ} (hpη : ∀ t ∈ Ici b, p a + η ≤ p t)
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ici b)) :
    (fun x => Real.exp (x * p a) • ∫ t in Ici b, Real.exp (-x * p t) • q t) =O[atTop]
      fun x => Real.exp (-η * x) := by
  set C := Real.exp (x₀ * (p a + η)) * ∫ t in Ici b, ‖Real.exp (-x₀ * p t) • q t‖
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  have hle : ∀ t ∈ Ici b, ‖Real.exp (x * p a) • (Real.exp (-x * p t) • q t)‖ ≤
      Real.exp (x₀ * (p a + η)) * Real.exp (-η * x) * ‖Real.exp (-x₀ * p t) • q t‖ := by
    intro t ht
    have hexp : Real.exp (x * p a) * Real.exp (-x * p t) ≤
        Real.exp (x₀ * (p a + η)) * Real.exp (-η * x) * Real.exp (-x₀ * p t) := by
      simp only [← Real.exp_add, Real.exp_le_exp]
      nlinarith [hpη t ht]
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  calc ‖Real.exp (x * p a) • ∫ t in Ici b, Real.exp (-x * p t) • q t‖
      = ‖∫ t in Ici b, Real.exp (x * p a) • (Real.exp (-x * p t) • q t)‖ := by
        rw [integral_smul]
    _ ≤ ∫ t in Ici b, Real.exp (x₀ * (p a + η)) * Real.exp (-η * x) *
          ‖Real.exp (-x₀ * p t) • q t‖ :=
        norm_integral_le_of_norm_le (hint.norm.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ici hle)
    _ = C * ‖Real.exp (-η * x)‖ := by
        rw [integral_const_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        ring

/-- If $`p(t) \ge p(a) + \eta` for $`t \ge b`, {lean}`p` is almost everywhere measurable on
$`[b, \infty)` and $`t \mapsto e^{-x_0 p(t)} q(t)` is integrable there, then so is
$`t \mapsto e^{-x p(t)} q(t)` for $`x \ge x_0`. -/
private lemma integrableOn_Ici_exp_neg_mul_smul {η x₀ x : ℝ} (hpη : ∀ t ∈ Ici b, p a + η ≤ p t)
    (hpm : AEMeasurable p (volume.restrict (Ici b)))
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ici b)) (hx : x₀ ≤ x) :
    IntegrableOn (fun t => Real.exp (-x * p t) • q t) (Ici b) := by
  have hm : AEStronglyMeasurable (fun t => Real.exp (-((x - x₀) * p t)))
      (volume.restrict (Ici b)) :=
    (Real.measurable_exp.comp_aemeasurable (hpm.const_mul _).neg).aestronglyMeasurable
  have hbd : ∀ᵐ t ∂volume.restrict (Ici b),
      ‖Real.exp (-((x - x₀) * p t))‖ ≤ Real.exp (-((x - x₀) * (p a + η))) :=
    ae_restrict_of_forall_mem measurableSet_Ici fun t ht => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (hpη t ht) (sub_nonneg.2 hx)
  refine IntegrableOn.congr_fun (hint.bdd_smul _ hm hbd) (fun t _ => ?_) measurableSet_Ici
  simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
  rw [show -((x - x₀) * p t) + -x₀ * p t = -x * p t by ring]

end ChangeOfVariables

/-- *Laplace's method, reduced to Watson's lemma* (DLMF §2.3(iii)). Let $`a < b` and $`\eta > 0`.
Let $`p : \mathbb{R} \to \mathbb{R}` be continuous on $`[a, b]` with derivative $`p' > 0` on
$`(a, b)`, almost everywhere measurable on $`[b, \infty)` with $`p(t) \ge p(a) + \eta` there, and
let $`q : \mathbb{R} \to \mathbb{C}` have $`t \mapsto e^{-x_0 p(t)} q(t)` integrable on
$`(a, \infty)` for some {lean}`x₀`. Let {lean}`f` be the amplitude in the variable
$`v = p(t) - p(a)`, that is $`q(t) = p'(t) f(p(t) - p(a))` on $`(a, b)`, and suppose that
$`f(v) - \sum_{s<N} c_s v^{\alpha_s - 1} = O(v^{\operatorname{Re} \alpha_N - 1})` as $`v \to 0+` for
every {lean}`N`, where $`\operatorname{Re} \alpha_s > 0`. Then

$`e^{x p(a)} \int_a^{\infty} e^{-x p(t)} q(t) dt \sim \sum \Gamma(\alpha_s) c_s x^{-\alpha_s}` as
$`x \to +\infty`,

in the sense of {name}`HasAsymptoticExpansion`: for every {lean}`N` the remainder after {lean}`N`
terms is $`O(x^{-\alpha_N})`. -/
theorem hasAsymptoticExpansion_laplace_method_of_eq_deriv_smul {q f : ℝ → ℂ} {α c : ℕ → ℂ}
    {η x₀ : ℝ}
    (hα : ∀ s, 0 < (α s).re) (hab : a < b) (hpc : ContinuousOn p (Icc a b))
    (hpd : ∀ t ∈ Ioo a b, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < p' t)
    (hqf : ∀ t ∈ Ioo a b, q t = p' t • f (p t - p a)) (hη : 0 < η)
    (hpη : ∀ t ∈ Ici b, p a + η ≤ p t) (hpm : AEMeasurable p (volume.restrict (Ici b)))
    (hint : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ioi a))
    (hf : ∀ N, (fun v : ℝ => f v - ∑ s ∈ Finset.range N, c s * (v : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun v => v ^ ((α N).re - 1)) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s))
      (fun s => Complex.Gamma (α s) * c s)
      fun x => Real.exp (x * p a) • ∫ t in Ioi a, Real.exp (-x * p t) • q t := by
  have hd : 0 < p b - p a := sub_pos.2 (TauCeti.lt_of_hasDerivAt_pos hab hpc hpd hpos)
  have hintb : IntegrableOn (fun t => Real.exp (-x₀ * p t) • q t) (Ici b) :=
    hint.mono_set (Ici_subset_Ioi.2 hab)
  -- The transformed amplitude is integrable on `(0, p(b) - p(a))`.
  have hfi : IntegrableOn f (Ioo 0 (p b - p a)) :=
    (integrableOn_Ioo_iff_of_eq_deriv_smul hab hpc hpd hpos hqf).2 <| by
      simpa using (integrableOn_Icc_exp_neg_mul_smul hpc hint 0).mono_set Ioo_subset_Icc_self
  -- Watson's lemma for the transformed amplitude, extended by zero beyond `p(b) - p(a)`.
  have hW := hasAsymptoticExpansion_laplace (σ := 0) (q := (Ioo 0 (p b - p a)).indicator f) hα
    (by simpa using ((integrable_indicator_iff measurableSet_Ioo).2 hfi).integrableOn)
    fun N => (hf N).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hd] with v hv
      rw [indicator_of_mem hv]) EventuallyEq.rfl
  -- The tail over `[b, ∞)` has the zero expansion.
  have hT : HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s)) 0
      fun x => Real.exp (x * p a) • ∫ t in Ici b, Real.exp (-x * p t) • q t := by
    refine hasAsymptoticExpansion_zero_iff.2 fun N =>
      (isBigO_exp_mul_smul_setIntegral_Ici hpη hintb).trans <|
        (isLittleO_exp_neg_mul_rpow_atTop hη (-(α N).re)).isBigO.trans <| IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
      one_mul, Complex.neg_re]
  -- On `(0, ∞)` the integrand of Watson's lemma is that of the transformed integral, extended
  -- by zero.
  have hind (x : ℝ) : (fun v : ℝ => Complex.exp (-(x * v)) * (Ioo 0 (p b - p a)).indicator f v) =
      (Ioo 0 (p b - p a)).indicator fun v => Real.exp (-x * v) • f v := by
    ext v
    by_cases hv : v ∈ Ioo 0 (p b - p a)
    · simp [indicator_of_mem hv, Complex.real_smul, Complex.ofReal_exp]
    · simp [indicator_of_notMem hv]
  refine ((hW.add hT).congr_coeff fun s => by simp).congr' ?_
  filter_upwards [eventually_ge_atTop x₀] with x hx
  rw [Pi.add_apply, hind, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.2 Ioo_subset_Ioi_self, ← Ioo_union_Ici_eq_Ioi hab,
    setIntegral_union ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self) measurableSet_Ici
      ((integrableOn_Icc_exp_neg_mul_smul hpc hint x).mono_set Ioo_subset_Icc_self)
      (integrableOn_Ici_exp_neg_mul_smul hpη hpm hintb hx),
    smul_add, exp_mul_smul_setIntegral_Ioo_eq hab hpc hpd hpos hqf]

end Asymptotics
