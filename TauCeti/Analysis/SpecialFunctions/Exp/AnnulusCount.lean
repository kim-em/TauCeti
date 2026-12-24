/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

set_option doc.verso true

/-!
# An annulus estimate from a monotone exponentially weighted ratio

If $`s \mapsto \exp(a s) V(s) / s^m` is nondecreasing, an upper bound on the increment of $`V`
across an annulus bounds its value on the outer ball. The resulting correction factor tends
to one as the outer radius and the ratio of inner to outer radius tend to zero.

This scalar estimate is the area-counting step of multiplicity-one regularity for minimal
immersions in a Riemannian ambient manifold.

## References

Giada Franz, _Contributions to the theory of free boundary minimal surfaces_,
[arXiv:2208.12188](https://arxiv.org/abs/2208.12188), §1.6, proof of Lemma 1.6.1, pp. 20–21:
the annular area estimate and its extension to the inner ball by monotonicity.
-/

public section

open Filter Set
open scoped Real Topology

namespace TauCeti

/-- *The area count from a monotone weighted ratio.* If $`s \mapsto e^{as} V(s) / s^m` is
nondecreasing on $`(0, R)`, $`a \ge 0`, $`V(r) \ge 0` and
$`V(r) - V(\eta r) \le c (r^m - (\eta r)^m)` for some $`0 < r < R` and $`0 < \eta < 1` with
$`e^{ar} \eta^m < 1`, then $`V(r) \le c r^m (1 - \eta^m) / (1 - e^{ar} \eta^m)`. -/
theorem le_div_of_annulus_of_monotoneOn {V : ℝ → ℝ} {m : ℕ} {a R r η c : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r < R) (hη : 0 < η)
    (hmono : MonotoneOn (fun s ↦ rexp (a * s) * V s / s ^ m) (Ioo 0 R)) (hV : 0 ≤ V r)
    (hann : V r - V (η * r) ≤ c * (r ^ m - (η * r) ^ m)) (hsmall : rexp (a * r) * η ^ m < 1) :
    V r ≤ c * r ^ m * (1 - η ^ m) / (1 - rexp (a * r) * η ^ m) := by
  have hη1 : η < 1 := by
    by_contra! hη1
    have hpow : 1 ≤ η ^ m := one_le_pow₀ hη1
    have hexp : 1 ≤ rexp (a * r) := Real.one_le_exp (mul_nonneg ha hr.le)
    nlinarith
  have hηr : η * r < r := by nlinarith
  have hηr0 : 0 < η * r := mul_pos hη hr
  have h := hmono ⟨hηr0, hηr.trans hrR⟩ ⟨hr, hrR⟩ hηr.le
  simp only at h
  rw [div_le_div_iff₀ (pow_pos hηr0 m) (pow_pos hr m), mul_pow] at h
  have hrm : 0 < r ^ m := pow_pos hr m
  have hηm : 0 ≤ η ^ m := pow_nonneg hη.le m
  have hexp : 1 ≤ rexp (a * (η * r)) := Real.one_le_exp (by positivity)
  have hinner : V (η * r) ≤ rexp (a * r) * η ^ m * V r := by
    rcases le_or_gt (V (η * r)) 0 with hneg | hpos
    · exact hneg.trans (by positivity)
    · have h1 : V (η * r) * r ^ m ≤ rexp (a * (η * r)) * V (η * r) * r ^ m := by
        have := mul_le_mul_of_nonneg_right hexp (le_of_lt (mul_pos hpos hrm))
        nlinarith
      have h2 : V (η * r) * r ^ m ≤ (rexp (a * r) * η ^ m * V r) * r ^ m := by nlinarith
      exact le_of_mul_le_mul_right h2 hrm
  rw [mul_pow] at hann
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- *The area count is almost sharp at small scales.* For $`m \ne 0`, every {lean}`a` and every
$`\varepsilon > 0`, for $`(r, \eta)` close to $`(0, 0)` the hypothesis $`e^{ar} \eta^m < 1` holds
and the factor $`(1 - \eta^m) / (1 - e^{ar} \eta^m)` is less than $`1 + \varepsilon`. -/
theorem eventually_annulusFactor_lt (a : ℝ) {m : ℕ} (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), rexp (a * q.1) * q.2 ^ m < 1 ∧
      (1 - q.2 ^ m) / (1 - rexp (a * q.1) * q.2 ^ m) < 1 + ε := by
  have hc₁ : ContinuousAt (fun q : ℝ × ℝ ↦ rexp (a * q.1) * q.2 ^ m) (0, 0) := by fun_prop
  have hc₂ : ContinuousAt (fun q : ℝ × ℝ ↦ (1 - q.2 ^ m) / (1 - rexp (a * q.1) * q.2 ^ m))
      (0, 0) := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hm]
  have h₁ : rexp (a * (0 : ℝ)) * (0 : ℝ) ^ m < 1 := by simp [hm]
  have h₂ : (1 - (0 : ℝ) ^ m) / (1 - rexp (a * (0 : ℝ)) * (0 : ℝ) ^ m) < 1 + ε := by
    simp [hm, hε]
  exact (hc₁.eventually (Iio_mem_nhds h₁)).and (hc₂.eventually (Iio_mem_nhds h₂))

end TauCeti
