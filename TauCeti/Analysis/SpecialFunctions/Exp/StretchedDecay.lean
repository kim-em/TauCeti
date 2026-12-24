/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import scripts.DocRoles

set_option doc.verso true

/-!
# Stretched exponential decay implies rapid power decay

For positive $`c` and $`\alpha`, the stretched exponential $`\exp (-c \cdot t^{\alpha})` decays
faster than every real power of $`t` at infinity. Consequently an error bounded by this exponential
satisfies the power-decay hypotheses in
{name (scope := "Mathlib.NumberTheory.LSeries.AbstractFuncEq")}`WeakFEPair` and hence in the
Mellin-transform construction of completed zeta and L-functions.

The estimate is obtained from Mathlib's {name}`isLittleO_exp_neg_mul_rpow_atTop` by the substitution
$`u = t^{\alpha}`. No regularity of the dominated function is needed, and its values may lie in any
type carrying a norm. In particular a power times a stretched exponential is summable over the
natural numbers, extending Mathlib's {name}`Real.summable_pow_mul_exp_neg_nat_mul` from the exponent
$`\alpha = 1` to every $`\alpha > 0`.

In addition, for any function continuous on a ray $`[a, \infty)` with $`0 < a \lor 0 \le \alpha`, an
eventual big-O or pointwise bound by $`\exp (-p \cdot u^{\alpha})` at infinity upgrades to a uniform
bound $`C \cdot \exp (-p \cdot u^{\alpha})` on all of $`[a, \infty)`, with $`C \ge 0`. Dividing the
argument by a positive real $`N` preserves stretched-exponential asymptotic bounds
$`f = O\left(\exp(-c \cdot u^{\alpha})\right)` as $`u \to \infty`, rescaling the coefficient from
$`c` to $`c / N^{\alpha}`.

On the complex side, for $`c \ge 0` and $`|\alpha| \le 1` the principal power satisfies
$`c \cos (\alpha \pi) \|z\|^{\alpha} \le \operatorname{Re} (c z^{\alpha})` on the whole plane, which
gives the pointwise bound {forward}`TauCeti.norm_cexp_neg_mul_cpow_le`. In any closed sector
$`|\alpha \cdot \arg z| \le \theta` with $`\theta < \pi / 2`, $`\exp(-c(z)^{\alpha})` is little-o of
every real power of $`\|z\|` for any $`\alpha > 0`:
{forward}`TauCeti.isLittleO_cexp_neg_mul_cpow_sector`. Specializing to $`\theta = \alpha \pi` for
$`0 < \alpha < 1/2` yields decay along $`\operatorname{cobounded}(\mathbb{C})`:
{forward}`TauCeti.isLittleO_cexp_neg_mul_cpow_cobounded`. At $`\alpha = 1/2` this whole-plane decay
fails along $`\operatorname{cobounded}(\mathbb{C})`, because $`\exp (-c z^{1/2})` has norm one on
the negative real axis. The function $`\exp(-c(z)^{\alpha})` is holomorphic on the slit plane:
{forward}`TauCeti.differentiableAt_cexp_neg_mul_cpow`. These estimates generalize the fourth-root
case of the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean).
-/

public section

open Asymptotics Filter Real Set

namespace TauCeti

/-- A stretched exponential with positive rate and exponent is little-o of every real
power at infinity. The power {lean}`r` may be negative. -/
theorem isLittleO_exp_neg_mul_rpow_rpow_atTop {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (r : ℝ) :
    (fun t : ℝ ↦ Real.exp (-c * t ^ α)) =o[atTop] fun t ↦ t ^ r := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (r / α)).comp_tendsto
    (tendsto_rpow_atTop hα)
  refine h.congr' .rfl ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, ← Real.rpow_mul ht, mul_div_cancel₀ r hα.ne']

/-- Exponential decay supplies the rapid power bounds required by the Mellin principle:
$`f = O(\exp(-c(t)^{\alpha}))` implies $`f = O(t^r)` for every real {lean}`r`, when
$`c, \alpha > 0`. -/
theorem isBigO_rpow_of_isBigO_exp_neg {E : Type*} [Norm E] {f : ℝ → E} {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hf : f =O[atTop] fun t ↦ Real.exp (-c * t ^ α)) (r : ℝ) :
    f =O[atTop] fun t ↦ t ^ r :=
  (hf.trans_isLittleO (isLittleO_exp_neg_mul_rpow_rpow_atTop hc hα r)).isBigO

/-- A power times a stretched exponential with positive rate {lean}`c` and exponent {lean}`α` is
summable over the natural numbers: $`\sum_{n} n^{k} \exp(-c n^{\alpha}) < \infty`. -/
theorem summable_pow_mul_exp_neg_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (k : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * exp (-c * (n : ℝ) ^ α) := by
  -- `exp (-c n ^ α) = O(n ^ (-(k + 2)))`, so the terms are `O(n ^ (-2))`.
  have h := (isLittleO_exp_neg_mul_rpow_rpow_atTop hc hα (-(k + 2))).isBigO.comp_tendsto
    tendsto_natCast_atTop_atTop
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
    (((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ k) atTop).mul h).congr' .rfl ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_add (Nat.cast_pos.2 hn)]
  ring_nf

/-- Dividing the argument by a positive real {lean}`N` preserves stretched-exponential asymptotic
bounds, rescaling the coefficient {lean}`c` to $`c / N^{\alpha}`. -/
theorem isBigO_comp_div_exp_neg_mul_rpow {E : Type*} [Norm E] {f : ℝ → E} {N c α : ℝ}
    (hN : 0 < N) (hf : f =O[atTop] fun u ↦ exp (-c * u ^ α)) :
    (fun u ↦ f (u / N)) =O[atTop] fun u ↦ exp (-(c / N ^ α) * u ^ α) := by
  refine (hf.comp_tendsto (tendsto_id.atTop_div_const hN)).congr' .rfl ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  simp only [Function.comp_apply, id_eq]
  congr 1
  rw [div_rpow hu hN.le]
  ring

/-- A function continuous on $`[a, \infty)` with $`0 < a \lor 0 \le \alpha` and an eventual bound
$`O(\exp(-p(u)^{\alpha}))` satisfies $`\|f u\| \le C \exp (-p u^{\alpha})` for every $`u \ge a`,
with $`C \ge 0`. The condition $`0 < a \lor 0 \le \alpha` ensures continuity of
$`u \mapsto u^{\alpha}` on $`[a, \infty)`. -/
theorem exists_norm_le_mul_exp_neg_mul_rpow_Ici_of_isBigO {F : Type*} [SeminormedAddGroup F]
    {f : ℝ → F} {a p α : ℝ} (ha : 0 < a ∨ 0 ≤ α) (hf : ContinuousOn f (Ici a))
    (h : f =O[atTop] fun u ↦ exp (-p * u ^ α)) :
    ∃ C ≥ 0, ∀ u ∈ Ici a, ‖f u‖ ≤ C * exp (-p * u ^ α) := by
  have hg : ContinuousOn (fun u : ℝ ↦ exp (-p * u ^ α)) (Ici a) :=
    continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
      continuousOn_id.rpow_const fun u hu ↦ ha.imp (fun ha0 ↦ (ha0.trans_le hu).ne') id
  obtain ⟨C, hC⟩ := isBigO_principal.mp (h.isBigO_principal_Ici_of_continuousOn hf
    hg fun u _ ↦ norm_ne_zero_iff.mpr (exp_pos _).ne')
  refine ⟨max C 0, le_max_right _ _, fun u hu ↦ ?_⟩
  have hCu := hC u hu
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hCu
  exact hCu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)

/-- Promotes an eventual pointwise stretched-exponential bound at $`\infty` on a function continuous
on $`[a, \infty)` (with $`0 < a \lor 0 \le \alpha`) to a uniform bound on all of $`[a, \infty)`. -/
theorem exists_norm_le_mul_exp_neg_mul_rpow_Ici_of_eventually {F : Type*} [SeminormedAddGroup F]
    {f : ℝ → F} {a C₀ p α : ℝ} (ha : 0 < a ∨ 0 ≤ α) (hf : ContinuousOn f (Ici a))
    (h : ∀ᶠ u in atTop, ‖f u‖ ≤ C₀ * exp (-p * u ^ α)) :
    ∃ C ≥ 0, ∀ u ∈ Ici a, ‖f u‖ ≤ C * exp (-p * u ^ α) := by
  refine exists_norm_le_mul_exp_neg_mul_rpow_Ici_of_isBigO ha hf (IsBigO.of_bound C₀ ?_)
  filter_upwards [h] with u hu
  rwa [Real.norm_eq_abs, abs_of_pos (exp_pos _)]

section Cpow

open Complex Bornology

/-- For $`c \ge 0` and $`|\alpha| \le 1`, the principal power gives the pointwise bound
$`\|\exp (-c z^{\alpha})\| \le \exp (-(c \cos (\alpha \pi)) \|z\|^{\alpha})` on the whole plane. -/
theorem norm_cexp_neg_mul_cpow_le {c α : ℝ} (hc : 0 ≤ c) (hα : |α| ≤ 1) (z : ℂ) :
    ‖cexp (-(c * z ^ (α : ℂ)))‖ ≤ Real.exp (-(c * Real.cos (α * π)) * ‖z‖ ^ α) := by
  simp only [Complex.norm_exp, neg_re, re_ofReal_mul]
  have h := mul_le_mul_of_nonneg_left (cos_mul_norm_rpow_le_re_cpow (z := z) hα) hc
  refine Real.exp_le_exp.2 ?_
  rw [neg_mul, mul_assoc]
  exact neg_le_neg h

/-- For $`c > 0`, $`\alpha > 0`, and $`\theta < \pi / 2`, the function $`\exp(-c(z)^{\alpha})` is
little-o of every real power of $`\|z\|` along {lean}`cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}`. -/
theorem isLittleO_cexp_neg_mul_cpow_sector {c α θ : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hθ : θ < π / 2) (r : ℝ) :
    (fun z : ℂ => cexp (-(c * z ^ (α : ℂ)))) =o[
      cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}] fun z => ‖z‖ ^ r := by
  by_cases hθ0 : 0 ≤ θ
  · have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
    have h : (fun z : ℂ => Real.exp (-(c * Real.cos θ) * ‖z‖ ^ α)) =o[
        cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}] fun z => ‖z‖ ^ r :=
      (isLittleO_exp_neg_mul_rpow_rpow_atTop (mul_pos hc hcos) hα r).comp_tendsto
        ((tendsto_norm_cobounded_atTop (E := ℂ)).mono_left inf_le_left)
    have hbd : (fun z : ℂ => cexp (-(c * z ^ (α : ℂ)))) =O[
        cobounded ℂ ⊓ 𝓟 {z : ℂ | |α * z.arg| ≤ θ}]
        fun z : ℂ => Real.exp (-(c * Real.cos θ) * ‖z‖ ^ α) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Filter.mem_inf_of_right (mem_principal_self _)] with z hz
      have hcone := cos_mul_norm_rpow_le_re_exp_mul_cpow (z := z) (y := α) (φ := 0) (δ := θ)
        (by simpa [sub_zero, mul_comm] using hz) (by linarith [Real.pi_pos])
      simp only [neg_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hcone
      rw [one_mul, Complex.norm_exp, neg_re, re_ofReal_mul,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    exact hbd.trans_isLittleO h
  · have hemp : {z : ℂ | |α * z.arg| ≤ θ} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hθ0) (abs_nonneg _)
    rw [hemp, principal_empty, inf_bot_eq]
    exact isLittleO_bot _ _

/-- For $`c > 0` and $`0 < \alpha < 1/2`, the function $`\exp(-c(z)^{\alpha})` is little-o of every
real power of $`\|z\|` along {lean}`cobounded ℂ`. -/
theorem isLittleO_cexp_neg_mul_cpow_cobounded {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hα2 : α < 1 / 2) (r : ℝ) :
    (fun z : ℂ => cexp (-(c * z ^ (α : ℂ)))) =o[cobounded ℂ] fun z => ‖z‖ ^ r := by
  have h := isLittleO_cexp_neg_mul_cpow_sector (θ := α * π) hc hα (by nlinarith [pi_pos]) r
  refine h.mono (le_inf le_rfl (le_principal_iff.mpr (Eventually.of_forall fun z => ?_)))
  rw [abs_mul, abs_of_pos hα]
  exact mul_le_mul_of_nonneg_left (abs_arg_le_pi z) hα.le

/-- The damping exponential $`\exp(-b(z)^{\alpha})` is holomorphic on the slit plane, for all
complex {lean}`b` and {lean}`α`. -/
theorem differentiableAt_cexp_neg_mul_cpow (b α : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (fun w : ℂ => cexp (-(b * w ^ α))) z :=
  ((differentiableAt_id.cpow_const hz).const_mul _).neg.cexp

end Cpow

end TauCeti
