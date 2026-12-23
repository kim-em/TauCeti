/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.ExponentialEuler
public import TauCeti.Analysis.ODE.ExponentialIntegrators.LogSNR
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# DDIM as the exponential Euler method

In the logarithm $`t` of the signal-to-noise ratio, with signal and noise levels
{forward_lean (ns := TauCeti.ExponentialIntegrators)}`α = lsnrSignal` and
{forward_lean (ns := TauCeti.ExponentialIntegrators)}`σ = lsnrNoise`, the probability-flow equation
of the variance-preserving Gaussian noising in noise-prediction form is the semilinear equation

$`x' = \sigma(t)^2 x - \sigma(t) \varepsilon(t, x)`

for a noise predictor $`\varepsilon`. The deterministic DDIM sampler moves from time $`s` to time
$`t` by

$`\operatorname{ddimStep}(\varepsilon, s, t, x) = (\alpha(t) / \alpha(s)) \cdot (x - \sigma(s) \cdot \varepsilon(s, x)) + \sigma(t) \cdot \varepsilon(s, x)`:

it predicts the clean sample $`(x - \sigma(s) \varepsilon(s, x)) / \alpha(s)` and noises it again to
level $`t` with the same predicted noise. This file proves that this update is one step of the
exponential Euler method for the evolution family {name}`TauCeti.ExponentialIntegrators.lsnrFamily`,
the weight $`-\sigma` and the nonlinearity $`\varepsilon`, and deduces a first-order error bound for
DDIM whose constants do not depend on the predictor beyond its Lipschitz constants:

* {forward}`TauCeti.ExponentialIntegrators.ddimStep_eq_smul_sub_smul`: the DPM-Solver-1 form
  $`\operatorname{ddimStep}(\varepsilon, s, t, x) = (\alpha(t) / \alpha(s)) \cdot x - (\sigma(t) (e^{t - s} - 1)) \cdot \varepsilon(s, x)`;
* {forward}`TauCeti.ExponentialIntegrators.ddimStep_eq_expEulerStep`:
  $`\operatorname{ddimStep}(\varepsilon, t, t + h, x) = \operatorname{expEulerStep}(\operatorname{lsnrFamily}, -\sigma, \varepsilon, t, x, h)`,
  so the DDIM iterates {forward (full := TauCeti.ExponentialIntegrators.ddimSeq)}`ddimSeq` are the
  iterates of the exponential Euler method
  ({forward}`TauCeti.ExponentialIntegrators.ddimSeq_eq_oneStepSeq`);
* {forward}`TauCeti.ExponentialIntegrators.norm_sub_ddimSeq_le`: if $`\varepsilon(t, \cdot)` is
  $`L`-Lipschitz and $`t \mapsto \varepsilon(t, x(t))` is $`M_2`-Lipschitz along a solution $`x`,
  the DDIM error at the $`n`-th node $`t_n` of a mesh from $`t_0` with steps at most
  $`\mathit{hmax}` is at most
  $`e^{(1 + L)(t_n - t_0)} (\|x(t_0) - x_0\| + M_2 \, \mathit{hmax} \, (t_n - t_0) / 2)`.

## References

* J. Song, C. Meng and S. Ermon, _Denoising diffusion implicit models_, ICLR 2021,
  arXiv:2010.02502, equation (12) with $`\sigma_t = 0`.
* C. Lu, Y. Zhou, F. Bao, J. Chen, C. Li and J. Zhu, *DPM-Solver: a fast ODE solver for
  diffusion probabilistic model sampling in around 10 steps*, NeurIPS 2022, arXiv:2206.00927,
  equation (3.7), Theorem 3.2 and Section 4.1, equation (4.1).
-/

public section

open Set MeasureTheory intervalIntegral Real
open scoped NNReal

noncomputable section

namespace TauCeti.ExponentialIntegrators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The deterministic DDIM update from log signal-to-noise time {lean}`s` to time {lean}`t` with
noise predictor {lean}`ε`:
$`(\alpha(t) / \alpha(s)) \cdot (x - \sigma(s) \cdot \varepsilon(s, x)) + \sigma(t) \cdot \varepsilon(s, x)`.
-/
def ddimStep (ε : ℝ → E → E) (s t : ℝ) (x : E) : E :=
  (lsnrSignal t / lsnrSignal s) • (x - lsnrNoise s • ε s x) + lsnrNoise t • ε s x

theorem ddimStep_def (ε : ℝ → E → E) (s t : ℝ) (x : E) :
    ddimStep ε s t x =
      (lsnrSignal t / lsnrSignal s) • (x - lsnrNoise s • ε s x) + lsnrNoise t • ε s x :=
  (rfl)

/-- A DDIM step of length zero leaves the state unchanged. -/
@[simp]
theorem ddimStep_self (ε : ℝ → E → E) (t : ℝ) (x : E) : ddimStep ε t t x = x := by
  simp [ddimStep_def, div_self (lsnrSignal_pos t).ne']

/-- *The DPM-Solver-1 form of the DDIM step:*
$`\operatorname{ddimStep}(\varepsilon, s, t, x) = (\alpha(t) / \alpha(s)) \cdot x - (\sigma(t) (e^{t - s} - 1)) \cdot \varepsilon(s, x)`.
-/
theorem ddimStep_eq_smul_sub_smul (ε : ℝ → E → E) (s t : ℝ) (x : E) :
    ddimStep ε s t x =
      (lsnrSignal t / lsnrSignal s) • x - (lsnrNoise t * (exp (t - s) - 1)) • ε s x := by
  rw [ddimStep_def, ← lsnrSignal_mul_exp_neg s, ← lsnrSignal_mul_exp_neg t]
  match_scalars
  · ring
  · field_simp [(lsnrSignal_pos s).ne']
    rw [exp_sub, exp_neg, exp_neg]
    field_simp [(exp_pos s).ne', (exp_pos t).ne']
    ring

/-- *DDIM is exponential Euler.* On a Banach space, the DDIM step from {lean}`t` to $`t + h` is the
exponential Euler step of length {lean}`h` for the evolution family {name}`lsnrFamily`, the weight
$`-\sigma` and the nonlinearity {lean}`ε`. -/
theorem ddimStep_eq_expEulerStep [CompleteSpace E] (ε : ℝ → E → E) (t h : ℝ) (x : E) :
    ddimStep ε t (t + h) x = expEulerStep lsnrFamily (fun r ↦ -lsnrNoise r) ε t x h := by
  -- The weighted integrand is `-α(t + h) e^(-r) • ε(t, x)`.
  have hint : ∫ r in t..t + h, -lsnrNoise r • lsnrFamily (t + h) r (ε t x) =
      (-(lsnrSignal (t + h) * (exp (-t) - exp (-(t + h))))) • ε t x := by
    have heq (r : ℝ) : -lsnrNoise r • lsnrFamily (t + h) r (ε t x) =
        (-lsnrSignal (t + h) * exp (-r)) • ε t x := by
      rw [lsnrFamily_apply, smul_smul, ← lsnrSignal_mul_exp_neg r]
      congr 1
      field_simp [(lsnrSignal_pos r).ne']
    simp_rw [heq, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      integral_comp_neg fun r ↦ exp r, integral_exp, neg_mul]
  rw [expEulerStep_def, hint, lsnrFamily_apply, ddimStep_eq_smul_sub_smul, sub_eq_add_neg,
    ← neg_smul, add_sub_cancel_left, ← lsnrSignal_mul_exp_neg (t + h)]
  congr 3
  rw [exp_neg, exp_neg, exp_add]
  field_simp [(exp_pos t).ne', (exp_pos h).ne']

/-- The DDIM iterates on the mesh with first node {lean}`t₀` and steps {lean}`h`, started at
{lean}`x₀`: $`Y 0 = x_0` and $`Y(n + 1) = \operatorname{ddimStep}(\varepsilon, t_n, t_{n+1}, Y(n))`,
where $`t_n = \operatorname{meshNode}(t_0, h, n)`. -/
def ddimSeq (ε : ℝ → E → E) (t₀ : ℝ) (h : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => ddimStep ε (meshNode t₀ h n) (meshNode t₀ h (n + 1)) (ddimSeq ε t₀ h x₀ n)

@[simp]
theorem ddimSeq_zero (ε : ℝ → E → E) (t₀ : ℝ) (h : ℕ → ℝ) (x₀ : E) :
    ddimSeq ε t₀ h x₀ 0 = x₀ := (rfl)

@[simp]
theorem ddimSeq_succ (ε : ℝ → E → E) (t₀ : ℝ) (h : ℕ → ℝ) (x₀ : E) (n : ℕ) :
    ddimSeq ε t₀ h x₀ (n + 1) =
      ddimStep ε (meshNode t₀ h n) (meshNode t₀ h (n + 1)) (ddimSeq ε t₀ h x₀ n) :=
  (rfl)

/-- On a Banach space, the DDIM iterates are the iterates of the exponential Euler method for
{name}`lsnrFamily`, the weight $`-\sigma` and the nonlinearity {lean}`ε`. -/
theorem ddimSeq_eq_oneStepSeq [CompleteSpace E] (ε : ℝ → E → E) (t₀ : ℝ) (h : ℕ → ℝ)
    (x₀ : E) :
    ddimSeq ε t₀ h x₀ =
      oneStepSeq (expEulerIncrement lsnrFamily (fun r ↦ -lsnrNoise r) ε) t₀ h x₀ := by
  funext n
  induction n with
  | zero => rw [ddimSeq_zero, oneStepSeq_zero]
  | succ n ih =>
    rw [ddimSeq_succ, isEvolutionFamily_lsnrFamily.oneStepSeq_expEulerIncrement_succ, ← ih,
      meshNode_succ, ddimStep_eq_expEulerStep]

/-- *The error of DDIM.* On a Banach space, let $`\varepsilon r` be {lean}`L`-Lipschitz for
$`r \in [a, c]`, and let {lean}`x` solve $`x' = \sigma(t)^2 x - \sigma(t) \varepsilon(t, x)` on
$`[a, c]` (with one-sided derivatives at the endpoints), with {lean}`fun r ↦ ε r (x r)`
{lean}`M₂`-Lipschitz on $`[a, c]`. On every mesh with first node {lean}`a`, steps
$`0 \le h(k) \le \mathit{hmax}` for $`k < N` and last node $`t_N \le c`, the DDIM iterates started
at {lean}`x₀` satisfy, for $`n \le N`,
$`\|x(t_n) - \operatorname{ddimSeq}(\varepsilon, a, h, x_0, n)\| \le \exp((1 + L)(t_n - a)) (\|x(a) - x_0\| + M_2 \, \mathit{hmax} \, (t_n - a) / 2)`.
-/
theorem norm_sub_ddimSeq_le [CompleteSpace E] {ε : ℝ → E → E} {x : ℝ → E} {a c hmax : ℝ}
    {L M₂ : ℝ≥0} (hε : ∀ r ∈ Icc a c, LipschitzWith L (ε r))
    (hx : ∀ r ∈ Icc a c, HasDerivWithinAt x
      (lsnrNoise r ^ 2 • x r - lsnrNoise r • ε r (x r)) (Icc a c) r)
    (hg : LipschitzOnWith M₂ (fun r ↦ ε r (x r)) (Icc a c))
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hN : meshNode a h N ≤ c)
    (x₀ : E) {n : ℕ} (hn : n ≤ N) :
    ‖x (meshNode a h n) - ddimSeq ε a h x₀ n‖ ≤
      exp ((1 + L) * (meshNode a h n - a)) *
        (‖x a - x₀‖ + M₂ * hmax * (meshNode a h n - a) / 2) := by
  have hmild := isMildSolutionOn_lsnrFamily hg.continuousOn.integrableOn_Icc hx
  have hB (r : ℝ) (_ : r ∈ Icc a c) : |-lsnrNoise r| ≤ 1 := by
    rw [abs_neg, abs_of_pos (lsnrNoise_pos r)]
    exact lsnrNoise_le_one r
  have key := hmild.norm_sub_oneStepSeq_expEulerIncrement_le isEvolutionFamily_lsnrFamily
    hasGrowthBound_lsnrFamily zero_le_one (continuous_lsnrNoise.neg.intervalIntegrable a c) hB
    hε hg hh hN x₀ hn
  rw [ddimSeq_eq_oneStepSeq]
  simpa only [one_mul, mul_one] using key

end TauCeti.ExponentialIntegrators
