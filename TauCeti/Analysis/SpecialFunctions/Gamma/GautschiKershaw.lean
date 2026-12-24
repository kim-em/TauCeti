/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
import TauCeti.Analysis.SpecialFunctions.Log.LogarithmicMean
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv
import TauCeti.Topology.Order.Monotone.Step
import scripts.DocRoles

set_option doc.verso true

/-!
# Gautschi's and Kershaw's inequalities

For $`0 < s < 1` the ratio $`\Gamma(x + 1)/\Gamma(x + s)` satisfies Gautschi's inequality (DLMF
5.6.4)

$`x^{1-s} < \Gamma(x + 1)/\Gamma(x + s) < (x + 1)^{1-s}`, for $`x \ge 0`,

and, for $`0 \le s \le 1`, Kershaw's inequality (DLMF 5.6.5, due to Kershaw)

$`\exp((1 - s) \psi(x + \sqrt{s})) \le \Gamma(x + 1)/\Gamma(x + s) \le \exp((1 - s) \psi(x + (s + 1)/2))`,
for $`x > 0`.

Elezović, Giordano and Pečarić later studied optimal bounds and sharpened the lower bound.

Gautschi's inequality is the strict form of Wendel's inequalities, from the strict bound
$`\Gamma(y + a)/\Gamma(y) < y^a` ({name}`Real.Gamma_add_div_Gamma_lt_rpow`). Following Kershaw's
step-and-limit argument, the step $`y \mapsto y + 1` changes
$`\log (\Gamma(y + 1)/\Gamma(y + s)) - (1 - s) \psi(y + c)` by
$`\log ((y + 1)/(y + s)) - (1 - s)/(y + c)`, whose sign is fixed for $`c = \sqrt{s}` and
$`c = (s + 1)/2` by the comparison of the logarithmic mean of $`y + s` and $`y + 1` with their
geometric and arithmetic means. Since the difference tends to $`0` as $`y \to \infty`, nonpositive
steps imply a nonnegative difference, and nonnegative steps imply a nonpositive difference.

## Main results

* {forward}`Real.gautschi`: Gautschi's inequality.
* {forward}`Real.tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma`: for all real $`s` and
  $`c`, $`\log (\Gamma(x + 1)/\Gamma(x + s)) - (1 - s) \psi(x + c) \to 0` as $`x \to \infty`.
* {forward}`Real.kershaw`: Kershaw's inequality.

The proofs are adapted from the source's lemma bounding the Gamma ratio, its lemma on the limit of
the log of the Gamma ratio minus the digamma function, its lemma that a function decreasing under
unit steps and tending to zero is nonnegative, and its lemma bounding the Gamma ratio by the
digamma function in the file DLMF/Gamma/Inequalities.lean of B. Braams' lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`, Apache-2.0).

## References

* NIST _Digital Library of Mathematical Functions_, 5.6.4–5.6.5, {url}`https://dlmf.nist.gov/5.6`.
* W. Gautschi, *Some elementary inequalities relating to the gamma and incomplete gamma
  function*, J. Math. Phys. 38 (1959), 77–81.
* D. Kershaw, _Some extensions of W. Gautschi's inequalities for the gamma function_,
  Math. Comp. 41 (1983), 607–611.
* N. Elezović, C. Giordano, J. Pečarić, _The best bounds in Gautschi's inequality_, Math.
  Inequal. Appl. 3 (2000), 239–252.
-/

public section

open Filter Topology Asymptotics

namespace Real

/-- *Gautschi's inequality* (DLMF 5.6.4): for $`x \ge 0` and $`0 < s < 1`,
$`x^{1-s} < \Gamma(x + 1)/\Gamma(x + s) < (x + 1)^{1-s}`. -/
theorem gautschi {x s : ℝ} (hx : 0 ≤ x) (hs₀ : 0 < s) (hs₁ : s < 1) :
    x ^ (1 - s) < Gamma (x + 1) / Gamma (x + s) ∧
      Gamma (x + 1) / Gamma (x + s) < (x + 1) ^ (1 - s) := by
  have hxs : 0 < x + s := by linarith
  constructor
  · rcases hx.eq_or_lt with rfl | hx
    · rw [zero_rpow (by linarith), zero_add, zero_add, Gamma_one]
      exact one_div_pos.2 (Gamma_pos_of_pos hs₀)
    have h := (div_lt_iff₀ (Gamma_pos_of_pos hx)).1 (Gamma_add_div_Gamma_lt_rpow hx hs₀ hs₁)
    rw [lt_div_iff₀ (Gamma_pos_of_pos hxs), Gamma_add_one hx.ne']
    calc x ^ (1 - s) * Gamma (x + s) < x ^ (1 - s) * (x ^ s * Gamma x) :=
          mul_lt_mul_of_pos_left h (rpow_pos_of_pos hx _)
      _ = x * Gamma x := by rw [← mul_assoc, ← rpow_add hx, sub_add_cancel, rpow_one]
  · have h := Gamma_add_div_Gamma_lt_rpow hxs (sub_pos.2 hs₁) (by linarith : 1 - s < 1)
    rw [add_add_sub_cancel] at h
    exact h.trans (rpow_lt_rpow hxs.le (by linarith) (sub_pos.2 hs₁))

/-- For all real {lean}`s` and {lean}`c`,
$`\log (\Gamma(x + 1)/\Gamma(x + s)) - (1 - s) \psi(x + c) \to 0` as $`x \to \infty`: the ratio is
asymptotic to $`x^{1-s}`, and $`\psi(x + c) - \log x \to 0`. -/
theorem tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma (s c : ℝ) :
    Tendsto (fun x : ℝ => log (Gamma (x + 1) / Gamma (x + s)) - (1 - s) * digamma (x + c))
      atTop (𝓝 0) := by
  -- `log (Γ(x + 1)/Γ(x + s)) − (1 − s) log x → 0`
  have hΓ : Tendsto (fun x : ℝ => log (Gamma (x + 1) / Gamma (x + s)) - (1 - s) * log x)
      atTop (𝓝 0) := by
    have h := (isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono fun x hx =>
      (rpow_pos_of_pos hx (1 - s)).ne')).1 (isEquivalent_Gamma_add_one_div_Gamma_add s)
    have hl := (continuousAt_log one_ne_zero).tendsto.comp h
    rw [log_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-s))] with x hx
    have hx0 : 0 < x := (le_max_left _ _).trans_lt hx
    have hxs : 0 < x + s := by linarith [le_max_right 0 (-s)]
    have hr : Gamma (x + 1) / Gamma (x + s) ≠ 0 :=
      (div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos hxs)).ne'
    simp only [Function.comp_apply, Pi.div_apply]
    rw [log_div hr (rpow_pos_of_pos hx0 _).ne', log_rpow hx0]
  have h := hΓ.sub ((tendsto_digamma_add_sub_log_atTop c).const_mul (1 - s))
  rw [mul_zero, sub_zero] at h
  refine h.congr fun x => ?_
  ring

/-- The step $`y \mapsto y + 1` multiplies $`\Gamma(y + 1)/\Gamma(y + s)` by $`(y + 1)/(y + s)`, so
it adds {lean}`log ((y + 1)/(y + s))` to its logarithm, for $`y + 1 > 0` and $`y + s > 0`. -/
private lemma log_Gamma_add_one_div_Gamma_add_step {y s : ℝ} (hy : 0 < y + 1) (hys : 0 < y + s) :
    log (Gamma (y + 1 + 1) / Gamma (y + 1 + s)) =
      log (Gamma (y + 1) / Gamma (y + s)) + log ((y + 1) / (y + s)) := by
  have hΓ := Gamma_pos_of_pos hys
  have hΓ1 := Gamma_pos_of_pos hy
  rw [← log_mul (div_pos hΓ1 hΓ).ne' (div_pos (by linarith) hys).ne', add_right_comm y 1 s,
    Gamma_add_one hy.ne', Gamma_add_one hys.ne']
  congr 1
  field_simp

/-- *Kershaw's inequality* (DLMF 5.6.5): for $`x > 0` and $`0 \le s \le 1`,
$`\exp((1 - s) \psi(x + \sqrt{s})) \le \Gamma(x + 1)/\Gamma(x + s) \le \exp((1 - s) \psi(x + (s + 1)/2))`.
-/
theorem kershaw {x s : ℝ} (hx : 0 < x) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    exp ((1 - s) * digamma (x + √s)) ≤ Gamma (x + 1) / Gamma (x + s) ∧
      Gamma (x + 1) / Gamma (x + s) ≤ exp ((1 - s) * digamma (x + (s + 1) / 2)) := by
  have hR : 0 < Gamma (x + 1) / Gamma (x + s) :=
    div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))
  -- `ψ(y + 1 + c) = ψ(y + c) + 1/(y + c)` for `y + c > 0`
  have hψ {y c : ℝ} (h : 0 < y + c) : digamma (y + 1 + c) = digamma (y + c) + 1 / (y + c) := by
    rw [add_right_comm, digamma_apply_add_one fun m hm => by
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]]
  have hsq := sqrt_nonneg s
  constructor
  · rw [← le_log_iff_exp_le hR, ← sub_nonneg]
    refine TauCeti.le_of_add_one_le_of_tendsto (f := fun y =>
      log (Gamma (y + 1) / Gamma (y + s)) - (1 - s) * digamma (y + √s)) (fun y hxy => ?_)
      (tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma s √s)
    have hy : 0 < y := hx.trans_le hxy
    rw [log_Gamma_add_one_div_Gamma_add_step (s := s) (by linarith) (by linarith),
      hψ (c := √s) (by linarith)]
    -- `log ((y + 1)/(y + s)) ≤ (1 − s)/√((y + s)(y + 1)) ≤ (1 − s)/(y + √s)`
    have hmean := log_div_le_sub_div_sqrt_mul (b := y + 1) (by linarith : 0 < y + s) (by linarith)
    have hgeo : y + √s ≤ √((y + s) * (y + 1)) := by
      rw [le_sqrt (by positivity) (by positivity)]
      nlinarith [sq_sqrt hs₀, mul_nonneg hy.le (sq_nonneg (1 - √s))]
    have hfrac : (y + 1 - (y + s)) / √((y + s) * (y + 1)) ≤ (1 - s) * (1 / (y + √s)) := by
      rw [show y + 1 - (y + s) = 1 - s by ring, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hgeo
    linarith
  · rw [← log_le_iff_le_exp hR, ← sub_nonneg]
    refine TauCeti.le_of_add_one_le_of_tendsto (f := fun y => (1 - s) * digamma (y + (s + 1) / 2) -
      log (Gamma (y + 1) / Gamma (y + s))) (fun y hxy => ?_)
      (by simpa using (tendsto_log_Gamma_add_one_div_Gamma_add_sub_mul_digamma s
        ((s + 1) / 2)).neg)
    have hy : 0 < y := hx.trans_le hxy
    rw [log_Gamma_add_one_div_Gamma_add_step (s := s) (by linarith) (by linarith),
      hψ (c := (s + 1) / 2) (by linarith)]
    -- `(1 − s)/(y + (s + 1)/2) = 2 (1 − s)/((y + s) + (y + 1)) ≤ log ((y + 1)/(y + s))`
    have hmean :=
      two_mul_sub_one_div_add_one_le_log (x := (y + 1) / (y + s))
        ((one_le_div (by linarith)).2 (by linarith))
    have harith : 2 * ((y + 1) / (y + s) - 1) / ((y + 1) / (y + s) + 1) =
        (1 - s) * (1 / (y + (s + 1) / 2)) := by
      field_simp
      ring
    linarith

end Real
