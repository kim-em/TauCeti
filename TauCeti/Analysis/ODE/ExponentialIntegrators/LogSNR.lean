/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.ODE.ExponentialIntegrators.PropagatorFamily
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Log signal-to-noise time

The variance-preserving Gaussian noising $`x_t = \alpha x_0 + \sigma z` with
$`\alpha^2 + \sigma^2 = 1` is parametrized here by the logarithm $`t = \log (\alpha / \sigma)` of
its signal-to-noise ratio. In this time the signal and noise levels are

$`\operatorname{lsnrSignal}(t) = (1 + e^{-2t})^{-1/2}` and
$`\operatorname{lsnrNoise}(t) = (1 + e^{2t})^{-1/2}`,

written $`\alpha` and $`\sigma`; their squares are the logistic sigmoids {name}`Real.sigmoid` of
$`2t` and {name}`Real.sigmoid` of $`-2t`. The probability-flow equation of the noising, in
noise-prediction form, is the semilinear equation
$`x' = \sigma(t)^2 x - \sigma(t) \varepsilon(t, x)`, whose linear part has the scalar evolution
family $`\operatorname{lsnrFamily}(t, s) = (\alpha(t) / \alpha(s)) \cdot 1`. This file proves:

* {forward}`TauCeti.ExponentialIntegrators.lsnrSignal_sq_add_lsnrNoise_sq`:
  $`\alpha^2 + \sigma^2 = 1`;
* {forward}`TauCeti.ExponentialIntegrators.lsnrSignal_div_lsnrNoise`: $`\alpha / \sigma = e^t`;
* {forward}`TauCeti.ExponentialIntegrators.hasDerivAt_lsnrSignal` and
  {forward}`TauCeti.ExponentialIntegrators.hasDerivAt_lsnrNoise`: $`\alpha' = \sigma^2 \alpha` and
  $`\sigma' = -\alpha^2 \sigma`;
* {forward}`TauCeti.ExponentialIntegrators.lsnrSignal_div_lsnrSignal`:
  $`\alpha(t) / \alpha(s) = \exp\left(\int_s^t \sigma^2\right)`, so that
  {forward (full := TauCeti.ExponentialIntegrators.lsnrFamily)}`lsnrFamily` is the propagator of the
  coefficient $`\sigma^2 \cdot 1`
  ({forward}`TauCeti.ExponentialIntegrators.propagator_lsnrNoise_sq_smul_one`);
* {forward}`TauCeti.ExponentialIntegrators.isEvolutionFamily_lsnrFamily` and
  {forward}`TauCeti.ExponentialIntegrators.hasGrowthBound_lsnrFamily`:
  {forward (full := TauCeti.ExponentialIntegrators.lsnrFamily)}`lsnrFamily` is an evolution family
  with growth bound $`(1, 1)`;
* {forward}`TauCeti.ExponentialIntegrators.isMildSolutionOn_lsnrFamily`: a solution of
  $`x' = \sigma^2 x - \sigma \varepsilon(t, x)` is a mild solution for
  {forward (full := TauCeti.ExponentialIntegrators.lsnrFamily)}`lsnrFamily`, the weight $`-\sigma`
  and the nonlinearity $`\varepsilon`.

## References

* C. Lu, Y. Zhou, F. Bao, J. Chen, C. Li and J. Zhu, *DPM-Solver: a fast ODE solver for
  diffusion probabilistic model sampling in around 10 steps*, NeurIPS 2022, arXiv:2206.00927,
  Section 2.2, equation (2.7), and Section 3.1, equations (3.1)–(3.4) and Proposition 3.1.
-/

public section

open Set MeasureTheory intervalIntegral Real

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signal level $`\alpha(t) = (1 + e^{-2t})^{-1/2}` of the variance-preserving noising at log
signal-to-noise ratio {lean}`t`, defined as {lean}`√(Real.sigmoid (2 * t))`. -/
def lsnrSignal (t : ℝ) : ℝ := √(sigmoid (2 * t))

/-- The noise level $`\sigma(t) = (1 + e^{2t})^{-1/2}` of the variance-preserving noising at log
signal-to-noise ratio {lean}`t`, defined as $`\alpha(-t)`. -/
def lsnrNoise (t : ℝ) : ℝ := lsnrSignal (-t)

theorem lsnrSignal_def (t : ℝ) : lsnrSignal t = √(sigmoid (2 * t)) := (rfl)

theorem lsnrNoise_def (t : ℝ) : lsnrNoise t = lsnrSignal (-t) := (rfl)

/-- The signal level in the form $`(1 + e^{-2t})^{-1/2}`. -/
theorem lsnrSignal_eq_inv_sqrt (t : ℝ) : lsnrSignal t = (√(1 + exp (-(2 * t))))⁻¹ := by
  rw [lsnrSignal_def, sigmoid_def, sqrt_inv]

/-- The noise level in the form $`(1 + e^{2t})^{-1/2}`. -/
theorem lsnrNoise_eq_inv_sqrt (t : ℝ) : lsnrNoise t = (√(1 + exp (2 * t)))⁻¹ := by
  rw [lsnrNoise_def, lsnrSignal_eq_inv_sqrt, mul_neg, neg_neg]

theorem lsnrSignal_pos (t : ℝ) : 0 < lsnrSignal t :=
  sqrt_pos.2 (sigmoid_pos _)

theorem lsnrNoise_pos (t : ℝ) : 0 < lsnrNoise t :=
  lsnrSignal_pos _

theorem lsnrSignal_le_one (t : ℝ) : lsnrSignal t ≤ 1 :=
  sqrt_le_one.2 (sigmoid_le_one _)

theorem lsnrNoise_le_one (t : ℝ) : lsnrNoise t ≤ 1 :=
  lsnrSignal_le_one _

@[simp]
theorem lsnrSignal_neg (t : ℝ) : lsnrSignal (-t) = lsnrNoise t := (rfl)

@[simp]
theorem lsnrNoise_neg (t : ℝ) : lsnrNoise (-t) = lsnrSignal t := by
  rw [lsnrNoise_def, neg_neg]

theorem lsnrSignal_sq (t : ℝ) : lsnrSignal t ^ 2 = sigmoid (2 * t) :=
  sq_sqrt (sigmoid_nonneg _)

theorem lsnrNoise_sq (t : ℝ) : lsnrNoise t ^ 2 = sigmoid (-(2 * t)) := by
  rw [lsnrNoise_def, lsnrSignal_sq, mul_neg]

/-- The noising is variance preserving: $`\alpha^2 + \sigma^2 = 1`. -/
@[simp]
theorem lsnrSignal_sq_add_lsnrNoise_sq (t : ℝ) : lsnrSignal t ^ 2 + lsnrNoise t ^ 2 = 1 := by
  rw [lsnrSignal_sq, lsnrNoise_sq, sigmoid_neg, add_sub_cancel]

/-- $`\sigma(t) = \alpha(t) e^{-t}`. -/
theorem lsnrSignal_mul_exp_neg (t : ℝ) : lsnrSignal t * exp (-t) = lsnrNoise t := by
  have h : exp (-t) = √(exp (-(2 * t))) := by
    rw [← sqrt_sq (exp_pos (-t)).le, ← exp_natCast_mul]
    ring_nf
  rw [h, lsnrSignal_def, ← sqrt_mul (sigmoid_nonneg _), sigmoid_mul_rexp_neg, ← lsnrNoise_sq,
    sqrt_sq (lsnrNoise_pos t).le]

/-- The signal-to-noise ratio $`\alpha / \sigma` is $`e^t`. -/
theorem lsnrSignal_div_lsnrNoise (t : ℝ) : lsnrSignal t / lsnrNoise t = exp t := by
  rw [← lsnrSignal_mul_exp_neg, div_mul_cancel_left₀ (lsnrSignal_pos t).ne', exp_neg, inv_inv]

theorem continuous_lsnrSignal : Continuous lsnrSignal :=
  (continuous_sigmoid.comp (continuous_const.mul continuous_id)).sqrt

theorem continuous_lsnrNoise : Continuous lsnrNoise :=
  continuous_lsnrSignal.comp continuous_neg

/-- The signal level satisfies $`\alpha' = \sigma^2 \alpha`. -/
theorem hasDerivAt_lsnrSignal (t : ℝ) :
    HasDerivAt lsnrSignal (lsnrNoise t ^ 2 * lsnrSignal t) t := by
  have h : HasDerivAt (fun y ↦ sigmoid (2 * y))
      (sigmoid (2 * t) * (1 - sigmoid (2 * t)) * (2 * 1)) t :=
    (hasDerivAt_sigmoid (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  convert h.sqrt (sigmoid_pos _).ne' using 1
  · exact funext lsnrSignal_def
  · rw [lsnrNoise_sq, sigmoid_neg, lsnrSignal_def]
    field_simp [(sqrt_pos.2 (sigmoid_pos (2 * t))).ne']
    rw [sq_sqrt (sigmoid_nonneg _), mul_comm]

/-- The noise level satisfies $`\sigma' = -\alpha^2 \sigma`. -/
theorem hasDerivAt_lsnrNoise (t : ℝ) :
    HasDerivAt lsnrNoise (-(lsnrSignal t ^ 2 * lsnrNoise t)) t := by
  have h := (hasDerivAt_lsnrSignal (-t)).comp t (hasDerivAt_neg t)
  rw [lsnrSignal_neg, lsnrNoise_neg, mul_neg_one] at h
  exact h.congr_of_eventuallyEq (.of_forall lsnrNoise_def)

/-- The ratio of signal levels is the exponential of the integral of $`\sigma^2`:
$`\alpha(t) / \alpha(s) = \exp\left(\int_s^t \sigma^2\right)`. -/
theorem lsnrSignal_div_lsnrSignal (s t : ℝ) :
    lsnrSignal t / lsnrSignal s = exp (∫ r in s..t, lsnrNoise r ^ 2) := by
  have hlog (r : ℝ) : HasDerivAt (fun u ↦ log (lsnrSignal u)) (lsnrNoise r ^ 2) r := by
    simpa [(lsnrSignal_pos r).ne'] using (hasDerivAt_lsnrSignal r).log (lsnrSignal_pos r).ne'
  rw [integral_eq_sub_of_hasDerivAt (fun r _ ↦ hlog r)
    ((continuous_lsnrNoise.pow 2).intervalIntegrable s t), exp_sub,
    exp_log (lsnrSignal_pos t), exp_log (lsnrSignal_pos s)]

/-! ### The evolution family -/

/-- The scalar evolution family $`U t s = (\alpha(t) / \alpha(s)) \cdot 1` of the linear part
$`\sigma(t)^2 x` of the probability-flow equation in log signal-to-noise time. -/
def lsnrFamily (t s : ℝ) : E →L[ℝ] E := (lsnrSignal t / lsnrSignal s) • 1

theorem lsnrFamily_def (t s : ℝ) :
    (lsnrFamily t s : E →L[ℝ] E) = (lsnrSignal t / lsnrSignal s) • 1 := (rfl)

@[simp]
theorem lsnrFamily_apply (t s : ℝ) (v : E) :
    lsnrFamily t s v = (lsnrSignal t / lsnrSignal s) • v := by
  simp [lsnrFamily_def]

/-- {name}`lsnrFamily` is the scalar family $`\exp\left(\int_s^t \sigma^2\right) \cdot 1`. -/
theorem lsnrFamily_eq_exp_integral_smul_one (t s : ℝ) :
    (lsnrFamily t s : E →L[ℝ] E) = exp (∫ r in s..t, lsnrNoise r ^ 2) • 1 := by
  rw [lsnrFamily_def, lsnrSignal_div_lsnrSignal]

/-- On a Banach space, {name}`lsnrFamily` is the propagator of the coefficient
$`\sigma(t)^2 \cdot 1`. -/
theorem propagator_lsnrNoise_sq_smul_one [CompleteSpace E] (t s : ℝ) :
    propagator (fun r ↦ lsnrNoise r ^ 2 • (1 : E →L[ℝ] E)) t s = lsnrFamily t s := by
  simpa [lsnrFamily_eq_exp_integral_smul_one] using
    ((continuous_lsnrNoise.pow 2).continuousOn (s := uIcc s t)).propagator_ofReal_smul_one
      (𝕜 := ℝ) (E := E)

theorem isEvolutionFamily_lsnrFamily : IsEvolutionFamily (lsnrFamily (E := E)) :=
  (continuous_lsnrNoise.pow 2).locallyIntegrable.isEvolutionFamily_exp_integral_smul_one.congr
    fun s t _ ↦ lsnrFamily_eq_exp_integral_smul_one t s

/-- {name}`lsnrFamily` has the growth bound $`(1, 1)`: $`\alpha(t) / \alpha(s) \le e^{t - s}` for
$`s \le t`. -/
theorem hasGrowthBound_lsnrFamily : HasGrowthBound (lsnrFamily (E := E)) 1 1 :=
  ((continuous_lsnrNoise.pow 2).locallyIntegrable.hasGrowthBound_exp_integral_smul_one
    (.of_forall fun r ↦ pow_le_one₀ (lsnrNoise_pos r).le (lsnrNoise_le_one r))).congr
    fun s t _ ↦ lsnrFamily_eq_exp_integral_smul_one t s

/-- *Solutions are mild solutions.* On a Banach space, a solution of
$`x' = \sigma(t)^2 x - \sigma(t) \varepsilon(t, x)` on $`[a, c]` (with one-sided derivatives at the
endpoints) along which {lean}`fun r ↦ ε r (x r)` is integrable on $`[a, c]` is a mild solution there
for {name}`lsnrFamily`, the weight $`-\sigma` and the nonlinearity {lean}`ε`. -/
theorem isMildSolutionOn_lsnrFamily [CompleteSpace E] {ε : ℝ → E → E} {x : ℝ → E} {a c : ℝ}
    (hε : IntegrableOn (fun r ↦ ε r (x r)) (Icc a c))
    (hx : ∀ r ∈ Icc a c, HasDerivWithinAt x
      (lsnrNoise r ^ 2 • x r - lsnrNoise r • ε r (x r)) (Icc a c) r) :
    IsMildSolutionOn lsnrFamily (fun r ↦ -lsnrNoise r) ε x a c := by
  have hf : IntegrableOn (fun r ↦ -lsnrNoise r • ε r (x r)) (Icc a c) :=
    hε.continuousOn_smul continuous_lsnrNoise.neg.continuousOn isCompact_Icc
  have hp : Continuous fun r ↦ lsnrNoise r ^ 2 := continuous_lsnrNoise.pow 2
  refine (hp.continuousOn.isMildSolutionOn_exp_integral_smul_one hf fun r hr ↦ ?_).congr
    fun s t _ _ _ ↦ lsnrFamily_eq_exp_integral_smul_one t s
  simpa only [neg_smul, ← sub_eq_add_neg] using hx r hr

end TauCeti.ExponentialIntegrators
