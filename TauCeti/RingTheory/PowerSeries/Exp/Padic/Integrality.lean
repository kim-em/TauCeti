/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Exp.Padic.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
import TauCeti.RingTheory.PowerSeries.GaussNorm.CoeffBound
import Mathlib.Analysis.Normed.Algebra.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility of $`\exp(G) - 1`, integral logarithms and prime-to-$`p` roots

Let $`K` be a normed field extending $`\mathbb{Q}_p` isometrically, and write $`\exp(G)` for the
substitution $`\operatorname{exp}_K(G)` of a power series $`G` without constant term. A number
$`c` divides a coefficient $`a` when $`\|a\| \le \|c\|`, and a series is integral when its
coefficients have norm at most $`1`. The condition $`v_p(c) \ge 1 / (p - 1)` reads
$`\|c\| \le p^{-1 / (p - 1)}`.

* *Divisibility of $`\exp(G) - 1`.* If $`c` divides the coefficients of $`G` below a degree $`l`, so
  does it divide those of $`\exp(G) - 1`. The terms are $`G^j / j!`, and
  $`\|c\|^j / \|j!\| \le \|c\|` for $`j \ge 1` by Legendre's bound $`v_p(j!) \le (j - 1) / (p - 1)`.
* *Integral logarithms.* If $`c \ne 0` and $`\exp(c G) = 1 + c H` with $`H` integral, then $`G` is
  integral: $`c G = \log(1 + c H)` has terms $`\pm (c H)^j / j`, and $`\|c\|^j / \|j\| \le \|c\|`.
* *Prime-to-$`p` roots.* If $`\exp(G)^m` is integral for some $`m` not divisible by $`p`, then
  $`\exp(G)` is integral. This is {name}`PowerSeries.norm_coeff_le_one_of_norm_coeff_pow_le_one`
  and, in $`T`, {name}`PowerSeries.exists_eq_subst_of_pow_eq_subst`
  ({module}`TauCeti.RingTheory.PowerSeries.GaussNorm.CoeffBound`), for $`\|m\| = 1`.

For the exponential, the last two hold also for the integral series $`F(T)`, that is
{name}`PowerSeries.subst` of $`T` into $`F`, in a series $`T` without constant term (the ring
$`\mathcal{O}[[T]]`): if $`\exp(c G) = 1 + c H_0(T)`, then $`G = G_0(T)` with
$`G_0 = \log(1 + c H_0) / c` integral, and if $`\exp(G)^m = F(T)`, then $`\exp(G) = f_0(T)` with the
formal binomial power $`f_0 = F^{1 / m}` integral.

## Main results

* {forward}`PowerSeries.norm_coeff_subst_exp_sub_one_mul_prod_le`: the weighted coefficientwise
  bound for $`\exp(B) - 1`, $`B` a multivariate series.
* {forward}`PowerSeries.norm_coeff_subst_exp_sub_one_le`: $`c` divides $`\exp(G) - 1` below the
  degree $`l` if it divides $`G` there.
* {forward}`PowerSeries.norm_coeff_le_one_of_subst_exp_smul_eq`,
  {forward}`PowerSeries.exists_eq_subst_of_subst_exp_smul_eq`: $`\exp(c G) = 1 + c H` with $`H`
  integral (in $`T`) forces $`G` integral (in $`T`).
* {forward}`PowerSeries.exists_subst_exp_eq_subst_of_pow_eq_subst`: $`\exp(G)` is integral in $`T`
  when $`\exp(G)^m` is, for $`m` prime to $`p`.

## References

* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, 2nd ed., GTM 58,
  Chapter IV, §1.
* The statements follow the formal proof in the folder grh of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  [Lib/General/Algebra/SeriesBounds.lean][SeriesBounds] (the source's coefficient bound for the
  exponential substitution minus one, the source's integrality lemma for the exponential of a scaled
  series, the source's integrality lemma for roots of the exponential).

[SeriesBounds]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Algebra/SeriesBounds.lean
-/

public section

namespace PowerSeries

open Nat

/-- For $`0 \le r \le r_0 = p^{-1 / (p - 1)}` and $`n \ne 0`, if $`r_0^{n - 1} \le \|x\|` then
$`\|1 / x\| r^n \le r`. For $`x = n!` and $`x = n` the hypothesis is
{name}`TauCeti.amiceRadius_zero_pow_sub_one_le_norm_factorial` and
{name}`TauCeti.amiceRadius_zero_pow_sub_one_le_norm_natCast`. -/
private theorem norm_inv_mul_pow_le {p : ℕ} {K : Type*} [NormedField K] {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {n : ℕ} (hn : n ≠ 0) {x : K}
    (hx : TauCeti.amiceRadius p 0 ^ (n - 1) ≤ ‖x‖) : ‖x⁻¹‖ * r ^ n ≤ r :=
  TauCeti.norm_mul_pow_le_of_norm_mul_pow_sub_one_le hr0 (absurd · hn) <| by
    rw [norm_inv]
    exact inv_mul_le_one_of_le₀
      ((pow_le_pow_left₀ hr0 (hr.trans_eq (by simp [TauCeti.amiceRadius_def])) _).trans hx)
      (norm_nonneg x)

/-! ### Divisibility of $`\exp(G) - 1` and integral logarithms -/

section Padic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [Algebra ℚ K] {σ : Type*} {c : σ → ℝ}

/-- *Divisibility of $`\exp(B) - 1`, coefficientwise.* Let {lean}`B` have no constant term, and let
$`r \le p^{-1 / (p - 1)}` bound the weighted coefficients
$`\|\operatorname{coeff}(m, B)\| \cdot \prod_i c_i^{m_i}` for $`m \le n`. Then {lean}`r` bounds the
weighted coefficient of $`\exp(B) - 1` at {lean}`n`. -/
theorem norm_coeff_subst_exp_sub_one_mul_prod_le (hc : 0 ≤ c) {B : MvPowerSeries σ K}
    (hB : MvPowerSeries.constantCoeff B = 0) {r : ℝ} (hr : r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {n : σ →₀ ℕ} (hBn : ∀ m ≤ n, ‖MvPowerSeries.coeff m B‖ * m.prod (c · ^ ·) ≤ r) :
    ‖MvPowerSeries.coeff n ((exp K).subst B - 1)‖ * n.prod (c · ^ ·) ≤ r := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hsub : HasSubst B := .of_constantCoeff_zero hB
  have hr0 : 0 ≤ r := by simpa [hB] using hBn 0 (_root_.zero_le)
  rw [← subst_one (R := K) B, ← subst_sub hsub]
  refine norm_coeff_subst_mul_prod_le hc hsub hBn fun j ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using hr0
  · rw [coeff_exp_sub_one_of_ne_zero hj]
    exact norm_inv_mul_pow_le hr0 hr hj
      (TauCeti.amiceRadius_zero_pow_sub_one_le_norm_factorial hj)

/-- *Divisibility of $`\exp(G) - 1`.* If {lean}`G` has no constant term, $`r \le p^{-1 / (p - 1)}`
and {lean}`‖coeff k G‖ ≤ r` in the degrees $`k < l`, then
{lean}`∀ k < l, ‖coeff k ((exp K).subst G - 1)‖ ≤ r` there. With $`r = \|c\|`: if $`c` divides the
coefficients of {lean}`G` below {lean}`l`, it divides those of $`\exp(G) - 1`. -/
theorem norm_coeff_subst_exp_sub_one_le {G : K⟦X⟧} (hG : constantCoeff G = 0) {r : ℝ}
    (hr : r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {l : ℕ} (hGl : ∀ k < l, ‖coeff k G‖ ≤ r) :
    ∀ k < l, ‖coeff k ((exp K).subst G - 1)‖ ≤ r := fun k hk ↦
  (norm_coeff_single_mul_prod_one _ k).symm.trans_le <| norm_coeff_subst_exp_sub_one_mul_prod_le
    (c := fun _ : Unit ↦ 1) (fun _ ↦ zero_le_one) hG hr
    (norm_coeff_mul_prod_le_of_le fun i hi ↦ hGl i (hi.trans_lt hk))

/-- *Integral logarithms, coefficientwise.* Let $`a \ne 0` with $`\|a\| \le p^{-1 / (p - 1)}`, and
let {lean}`G` have no constant term. If {lean}`(exp K).subst (a • G) = 1 + a • H` and {lean}`H` is
integral in the degrees at most {lean}`n`, then the coefficient of {lean}`G` of degree {lean}`n` is
integral. -/
theorem norm_coeff_le_one_of_subst_exp_smul_eq {a : K} (ha0 : a ≠ 0)
    (ha : ‖a‖ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {G H : K⟦X⟧} (hG : constantCoeff G = 0)
    (h : (exp K).subst (a • G) = 1 + a • H) {n : ℕ} (hH : ∀ k ≤ n, ‖coeff k H‖ ≤ 1) :
    ‖coeff n G‖ ≤ 1 := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have haG : constantCoeff (a • G) = 0 := by simp [hG]
  have haH : constantCoeff (a • H) = 0 := by
    have h0 := congrArg constantCoeff h
    rw [constantCoeff_subst_exp haG, map_add, map_one, left_eq_add] at h0
    exact h0
  -- `a G = log (exp (a G)) = log (1 + a H)`.
  have hlog : a • G = (log K).subst (a • H) := by
    rw [← logOf_subst_exp haG, h, logOf_eq, add_sub_cancel_left]
  have key : ‖coeff n (a • G)‖ ≤ ‖a‖ := by
    rw [hlog]
    refine norm_coeff_subst_le_of_le haH (ρ := ‖a‖) (fun k hk ↦ ?_) fun j ↦ ?_
    · rw [coeff_smul, smul_eq_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg a) (hH k hk)
    · rcases eq_or_ne j 0 with rfl | hj
      · simp
      simpa [coeff_log_eq_neg_one_pow_div, hj] using norm_inv_mul_pow_le (norm_nonneg a) ha hj
        (TauCeti.amiceRadius_zero_pow_sub_one_le_norm_natCast (L := K) hj)
  rw [coeff_smul, smul_eq_mul, norm_mul] at key
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (norm_pos_iff.2 ha0)

end Padic

/-! ### Integral series in a series $`T` without constant term -/

section Padic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K]
  [NormedAlgebra ℚ_[p] K]

/-- *Integral logarithms in {lean}`T`.* Let $`a \ne 0` with $`\|a\| \le p^{-1 / (p - 1)}`, let
{lean}`G` and {lean}`T` have no constant term, and let $`\exp(a G) = 1 + a H_0(T)` with {lean}`H₀`
integral. Then $`G = G_0(T)` for an integral $`G_0`, namely $`G_0 = \log(1 + a H_0) / a`. -/
theorem exists_eq_subst_of_subst_exp_smul_eq {a : K} (ha0 : a ≠ 0)
    (ha : ‖a‖ ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {T : K⟦X⟧} (hT0 : constantCoeff T = 0)
    {G H₀ : K⟦X⟧} (hG : constantCoeff G = 0) (hH₀ : ∀ k, ‖coeff k H₀‖ ≤ 1)
    (h : (exp K).subst (a • G) = 1 + a • H₀.subst T) :
    ∃ G₀ : K⟦X⟧, (∀ k, ‖coeff k G₀‖ ≤ 1) ∧ G = G₀.subst T := by
  have hT : HasSubst T := .of_constantCoeff_zero' hT0
  have hH₀0 : constantCoeff H₀ = 0 := by
    have h0 := congrArg constantCoeff h
    simpa [hG, constantCoeff_subst_of_constantCoeff_zero' hT0, ha0] using h0
  have h1 : constantCoeff (1 + a • H₀) = 1 := by simp [hH₀0]
  set G₀ := a⁻¹ • logOf (1 + a • H₀)
  have hG₀ : constantCoeff G₀ = 0 := by simp [G₀, constantCoeff_logOf h1]
  have hexp : (exp K).subst (a • G₀) = 1 + a • H₀ := by
    rw [smul_inv_smul₀ ha0, subst_exp_logOf h1]
  refine ⟨G₀, fun k ↦ norm_coeff_le_one_of_subst_exp_smul_eq ha0 ha hG₀ hexp fun j _ ↦ hH₀ j,
    smul_right_injective _ ha0 ((subst_exp_inj (by simp [hG]) ?_).1 ?_)⟩
  · simp [constantCoeff_subst_of_constantCoeff_zero' hT0, hG₀]
  · have haG₀ : HasSubst (a • G₀) := .of_constantCoeff_zero' (by simp [hG₀])
    -- the goal is stated with `(fun x ↦ a • x) G`; reduce it to `a • G` so that `h` rewrites
    beta_reduce
    rw [h, ← subst_smul hT a G₀, ← subst_comp_subst_apply haG₀ hT, hexp, subst_add hT,
      subst_one, subst_smul hT]

/-- *Prime-to-{lean}`p` roots of exponentials in {lean}`T`.* Let {lean}`G` and {lean}`T` have no
constant term and {lean}`m` be prime to {lean}`p`. If $`\exp(G)^m = F(T)` with {lean}`F` integral,
then $`\exp(G) = f_0(T)` for an integral $`f_0`, namely the formal binomial power
$`f_0 = F^{1 / m}`: this is {name}`PowerSeries.exists_eq_subst_of_pow_eq_subst` with $`\|m\| = 1`.
For $`T = X`: if $`\exp(G)^m` is integral, so is $`\exp(G)`. -/
theorem exists_subst_exp_eq_subst_of_pow_eq_subst {T : K⟦X⟧} (hT0 : constantCoeff T = 0)
    {G : K⟦X⟧} (hG : constantCoeff G = 0) {m : ℕ} (hm : ¬p ∣ m) {F : K⟦X⟧}
    (hF : ∀ k, ‖coeff k F‖ ≤ 1) (h : (exp K).subst G ^ m = F.subst T) :
    ∃ f₀ : K⟦X⟧, (∀ k, ‖coeff k f₀‖ ≤ 1) ∧ (exp K).subst G = f₀.subst T := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hm' : ‖(m : K)‖ = 1 := by
    rwa [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff,
      Nat.Prime.coprime_iff_not_dvd hp.out]
  exact exists_eq_subst_of_pow_eq_subst hT0 (constantCoeff_subst_exp hG) hm' hF h

end Padic

end PowerSeries
