/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import scripts.DocRoles

set_option doc.verso true

/-!
# Residues of the complex Gamma and digamma functions

The complex Gamma function has simple poles at the nonpositive integers $`-n` with residues
$`(-1)^n / n!`, as follows from {name}`Complex.tendsto_add_natCast_mul_Gamma` and the simple-pole
limit formula {name}`TauCeti.Contour.residue_eq_of_tendsto_sub_mul`. Multiplying by a weight $`w`
analytic at $`-n` scales the residue by $`w(-n)`. The numerator $`(z + n) \Gamma(z)`, extended by
the residue at $`-n`, is analytic there, and the affine change of variable $`s = A - 2t` gives the
residue $`(-1)^{n+1} / (2 n!)` of $`\Gamma(A - 2t)` at its pole $`t = (A + n) / 2`.

The digamma function $`\psi = \Gamma'/\Gamma` ({name}`Complex.digamma`) also has simple poles at the
nonpositive integers, but with residue $`-1` at every one of them, independent of $`n`: the residue
of a logarithmic derivative is the order of the function
({name}`TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt`), and $`\Gamma` has order $`-1` at
$`-n`. Equivalently $`(z + n) \psi(z) \to -1` as $`z \to -n`.

## Main results

* {forward}`Complex.residue_Gamma_mul_neg_nat`:
  $`\operatorname{residue}(s \mapsto \Gamma(s) w(s), -n) = ((-1)^n / n!) w(-n)` for $`w` analytic at
  $`-n`.
* {forward}`Complex.residue_Gamma_mul_zero`:
  $`\operatorname{residue}(s \mapsto \Gamma(s) w(s), 0) = w(0)` for $`w` analytic at $`0`.
* {forward}`Complex.residue_Gamma_neg_nat`: $`\operatorname{residue}(\Gamma, -n) = (-1)^n / n!`.
* {forward}`Complex.residue_Gamma_zero`: $`\operatorname{residue}(\Gamma, 0) = 1`.
* {forward}`Complex.analyticAt_update_add_natCast_mul_Gamma`: $`(z + n) \Gamma(z)`, extended by
  $`(-1)^n / n!` at $`-n`, is analytic at $`-n`.
* {forward}`Complex.tendsto_sub_mul_Gamma_sub_two_mul`:
  $`(t - (A + n) / 2) \Gamma(A - 2t) \to (-1)^{n+1} / (2 n!)` as $`t \to (A + n) / 2`.
* {forward}`Complex.meromorphicOrderAt_digamma_neg_nat`: $`\psi` has a simple pole at $`-n`.
* {forward}`Complex.residue_digamma_neg_nat`, {forward}`Complex.tendsto_add_natCast_mul_digamma`:
  the residue of $`\psi` at $`-n` is $`-1`, that is, $`(z + n) \psi(z) \to -1` as $`z \to -n`.
* {forward}`Complex.residue_digamma_mul_neg_nat`:
  $`\operatorname{residue}(s \mapsto \psi(s) w(s), -n) = -w(-n)` for $`w` analytic at $`-n`.

## References

* E. C. Titchmarsh, _The Theory of Functions_, §4.41.
* H. Iwaniec, E. Kowalski, _Analytic Number Theory_, §5.1.
* F. W. J. Olver, _Asymptotics and Special Functions_, Ch. 2, §2.1 (the poles of $`\psi`).
-/

public section

open Filter
open scoped Topology
open Complex hiding exp continuous_exp

namespace Complex

/-- The residue of {name}`Complex.Gamma` at the nonpositive integer $`-n` is $`(-1)^n / n!`. -/
-- Deliberately not `@[simp]`: `simp` rewrites the LHS to `meromorphicTrailingCoeffAt Gamma (-n)`
-- via `residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one` and
-- `meromorphicOrderAt_Gamma_neg_nat`, then closes via `meromorphicTrailingCoeffAt_Gamma_neg_nat`.
theorem residue_Gamma_neg_nat (n : ℕ) :
    TauCeti.Contour.residue Gamma (-(n : ℂ)) = (-1) ^ n / (n.factorial : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul (Meromorphic.Gamma _)
    (by simpa only [sub_neg_eq_add] using tendsto_add_natCast_mul_Gamma n)

/-- Multiplying {name}`Complex.Gamma` by a function {lean}`w` analytic at $`-n` scales the residue
at $`-n` by {lean}`w (-n)`. -/
theorem residue_Gamma_mul_neg_nat (n : ℕ) {w : ℂ → ℂ} (hw : AnalyticAt ℂ w (-(n : ℂ))) :
    TauCeti.Contour.residue (fun s ↦ Gamma s * w s) (-(n : ℂ)) =
      (-1) ^ n / (n.factorial : ℂ) * w (-(n : ℂ)) := by
  rw [TauCeti.Contour.residue_mul_of_neg_one_le (Meromorphic.Gamma _)
    (meromorphicOrderAt_Gamma_neg_nat n).ge hw, residue_Gamma_neg_nat]

/-- Multiplying {name}`Complex.Gamma` by a function {lean}`w` analytic at $`0` gives residue
{lean}`w 0` at $`0`. -/
theorem residue_Gamma_mul_zero {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 0) :
    TauCeti.Contour.residue (fun s ↦ Gamma s * w s) 0 = w 0 := by
  simpa using residue_Gamma_mul_neg_nat 0 (by simpa using hw)

/-- The residue of {name}`Complex.Gamma` at $`0` is $`1`. -/
@[simp]
theorem residue_Gamma_zero : TauCeti.Contour.residue Gamma 0 = 1 := by
  simpa using residue_Gamma_neg_nat 0

/-- The numerator $`(z + n) \Gamma(z)` of the pole of $`\Gamma` at $`-n`, extended by its limit
$`(-1)^n / n!` at $`-n`, is analytic there. Near $`-n` this writes
$`\Gamma(z) = \varphi(z) / (z + n)` with $`\varphi` analytic. -/
theorem analyticAt_update_add_natCast_mul_Gamma (n : ℕ) :
    AnalyticAt ℂ (Function.update (fun z : ℂ ↦ (z + n) * Gamma z) (-(n : ℂ))
      ((-1) ^ n / (n.factorial : ℂ))) (-(n : ℂ)) := by
  refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (continuousAt_update_same.mpr (tendsto_add_natCast_mul_Gamma n))
  filter_upwards [(Meromorphic.Gamma (-(n : ℂ))).eventually_analyticAt, eventually_mem_nhdsWithin]
    with z hz hzn
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ (z + n) * Gamma z) z := by fun_prop
  refine ha.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hzn] with w hw
  exact Function.update_of_ne hw _ _

/-- *The residue of $`\Gamma(A - 2t)` at $`t = (A + n) / 2`*:
$`(t - (A + n) / 2) \Gamma(A - 2t) \to (-1)^{n+1} / (2 n!)`. -/
-- The factor `-1/2` relative to `Complex.tendsto_add_natCast_mul_Gamma` comes from the affine
-- change of variable `s = A - 2t`.
theorem tendsto_sub_mul_Gamma_sub_two_mul (A : ℂ) (n : ℕ) :
    Tendsto (fun t : ℂ ↦ (t - (A + n) / 2) * Gamma (A - 2 * t))
      (𝓝[≠] ((A + n) / 2)) (𝓝 ((-1 : ℂ) ^ (n + 1) / (2 * n.factorial))) := by
  have hs : Tendsto (fun t : ℂ ↦ A - 2 * t) (𝓝[≠] ((A + n) / 2)) (𝓝[≠] (-(n : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun t : ℂ ↦ A - 2 * t) (𝓝 ((A + n) / 2)) (𝓝 (A - 2 * ((A + n) / 2))) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).tendsto _
      have hpole : A - 2 * ((A + n) / 2) = -(n : ℂ) := by ring
      rw [hpole] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht h
      exact ht (Set.mem_singleton_iff.mpr
        (by linear_combination (-1 / 2 : ℂ) * Set.mem_singleton_iff.mp h))
  have h := ((tendsto_add_natCast_mul_Gamma n).comp hs).const_mul (-1 / 2 : ℂ)
  have hres : (-1 / 2 : ℂ) * ((-1) ^ n / (n.factorial : ℂ)) =
      (-1 : ℂ) ^ (n + 1) / (2 * n.factorial) := by
    rw [pow_succ]
    ring
  rw [hres] at h
  refine h.congr fun t ↦ ?_
  simp only [Function.comp_apply]
  ring

/-! ### The poles of digamma -/

/-- The digamma function has a simple pole at each nonpositive integer. -/
@[simp]
theorem meromorphicOrderAt_digamma_neg_nat (n : ℕ) :
    meromorphicOrderAt digamma (-(n : ℂ)) = -1 := by
  rw [digamma_def]
  exact meromorphicOrderAt_logDeriv_eq_neg_one (by simp) (by simp)

/-- The residue of {name}`Complex.digamma` at the nonpositive integer $`-n` is $`-1`, for every
{lean}`n`. -/
-- Deliberately not `@[simp]`: `simp` proves it through
-- `residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one`,
-- `meromorphicOrderAt_digamma_neg_nat` and `meromorphicTrailingCoeffAt_digamma_neg_nat`.
theorem residue_digamma_neg_nat (n : ℕ) :
    TauCeti.Contour.residue digamma (-(n : ℂ)) = -1 := by
  rw [digamma_def, TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt (Meromorphic.Gamma _)
    (n := -1) (by simp)]
  simp

/-- *The residue of $`\psi` at $`-n`*: $`(z + n) \psi(z) \to -1` as $`z \to -n`. Unlike the residue
$`(-1)^n / n!` of $`\Gamma` ({name}`Complex.tendsto_add_natCast_mul_Gamma`), it does not depend on
{lean}`n`. -/
theorem tendsto_add_natCast_mul_digamma (n : ℕ) :
    Tendsto (fun z : ℂ ↦ (z + n) * digamma z) (𝓝[≠] (-(n : ℂ))) (𝓝 (-1)) := by
  simpa only [residue_digamma_neg_nat, sub_neg_eq_add] using
    TauCeti.Contour.tendsto_sub_mul_nhds_residue_of_order_eq_neg_one
      (meromorphicOrderAt_digamma_neg_nat n)

/-- The leading Laurent coefficient of {name}`Complex.digamma` at $`-n` is $`-1`. -/
@[simp]
theorem meromorphicTrailingCoeffAt_digamma_neg_nat (n : ℕ) :
    meromorphicTrailingCoeffAt digamma (-(n : ℂ)) = -1 := by
  rw [← TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one
    (meromorphicOrderAt_digamma_neg_nat n), residue_digamma_neg_nat]

/-- The leading Laurent coefficient of {name}`Complex.digamma` at $`0` is $`-1`. -/
@[simp]
theorem meromorphicTrailingCoeffAt_digamma_zero : meromorphicTrailingCoeffAt digamma 0 = -1 := by
  simpa using meromorphicTrailingCoeffAt_digamma_neg_nat 0

/-- Multiplying {name}`Complex.digamma` by a function {lean}`w` analytic at $`-n` gives residue
{lean}`-w (-n)` at $`-n`. -/
theorem residue_digamma_mul_neg_nat (n : ℕ) {w : ℂ → ℂ} (hw : AnalyticAt ℂ w (-(n : ℂ))) :
    TauCeti.Contour.residue (fun s ↦ digamma s * w s) (-(n : ℂ)) = -w (-(n : ℂ)) := by
  rw [TauCeti.Contour.residue_mul_of_neg_one_le (meromorphic_digamma _)
    (meromorphicOrderAt_digamma_neg_nat n).ge hw, residue_digamma_neg_nat, neg_one_mul]

/-- Multiplying {name}`Complex.digamma` by a function {lean}`w` analytic at $`0` gives residue
{lean}`-w 0` at $`0`. -/
theorem residue_digamma_mul_zero {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 0) :
    TauCeti.Contour.residue (fun s ↦ digamma s * w s) 0 = -w 0 := by
  simpa using residue_digamma_mul_neg_nat 0 (by simpa using hw)

/-- The residue of {name}`Complex.digamma` at $`0` is $`-1`. -/
@[simp]
theorem residue_digamma_zero : TauCeti.Contour.residue digamma 0 = -1 := by
  simpa using residue_digamma_neg_nat 0

end Complex
