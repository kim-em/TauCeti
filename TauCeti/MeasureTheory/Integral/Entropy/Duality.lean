/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality and variational formulas for entropy

For a function $`g` such that $`g` and $`g \log g` are integrable, this file studies the entropy
$`\operatorname{Ent}_\mu(g) = \int g \log g \, d\mu - \left(\int g \, d\mu\right) \log \left(\int g \, d\mu\right)`:

* the *duality formula*: for an a.e. nonnegative $`g` under a finite nonzero measure,
  $`\operatorname{Ent}_\mu(g)` is the least upper bound of $`\int U g \, d\mu` over the functions
  $`U` with $`\exp U` and $`U g` integrable and $`\int \exp U \, d\mu = 1`, and more generally
  $`\int W g \, d\mu \le \operatorname{Ent}_\mu(g) + \left(\int g \, d\mu\right) \log \int \exp W \, d\mu`
  for every $`W` with $`\exp W` and $`W g` integrable (this inequality only needs $`\mu \ne 0`). The
  supremum is approached by
  $`U = \log \left(\frac{g + s}{\int g \, d\mu + s \mu(\operatorname{univ})}\right)` as
  $`s \to 0^+`, which comes within $`s \mu(\operatorname{univ})` of $`\operatorname{Ent}_\mu(g)`;
* the *variational formula*: for a probability measure and a nonnegative mean $`\int g \, d\mu`,
  $`\operatorname{Ent}_\mu(g) \le \int \left(g (\log g - \log u) - (g - u)\right) d\mu` for every
  constant $`u > 0`, which is sharp: at $`u = \int g \, d\mu` the right side equals
  $`\operatorname{Ent}_\mu(g)`. The integral is the entropy plus the same scalar expression
  evaluated at the mean; this identity requires no sign assumptions.

Both are the steps through which the entropy method turns bounds on entropies into bounds on
moment generating functions: the duality formula decouples $`\int W g \, d\mu` into an entropy and a
logarithmic moment generating function, and the variational formula bounds an entropy by the
integral of a pointwise nonnegative quantity when $`g` is a.e. nonnegative.

## Main statements

* {forward}`MeasureTheory.Measure.integral_mul_le_entropy_add_mul_log_integral_exp`: the entropy
  inequality
  $`\int W g \, d\mu \le \operatorname{Ent}_\mu(g) + \left(\int g \, d\mu\right) \log \int \exp W \, d\mu`.
* {forward}`MeasureTheory.Measure.isLUB_entropy`: the duality formula, for a finite nonzero measure.
* {forward}`MeasureTheory.Measure.integral_mul_log_sub_eq_entropy_add`: the entropy plus the scalar
  gap at the mean.
* {forward}`MeasureTheory.Measure.entropy_le_integral_mul_log_sub`: the variational formula.

## References

* S. Boucheron, G. Lugosi and P. Massart, _Concentration Inequalities_, Theorem 4.13 (p. 97)
  and Corollary 4.17 (p. 100).
* R. van Handel, _Probability in High Dimension_, Lemma 3.15 (p. 57).
-/

public section

open MeasureTheory Real

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- *The entropy inequality.* For an a.e. nonnegative {lean}`g` with {lean}`g` and $`g \log g`
integrable under a nonzero measure, and every {lean}`W` with $`\exp W` and $`W g` integrable,
$`\int W g \, d\mu \le \operatorname{Ent}_\mu(g) + \left(\int g \, d\mu\right) \log \int \exp W \, d\mu`.
-/
theorem integral_mul_le_entropy_add_mul_log_integral_exp (μ : Measure α) [NeZero μ]
    {g W : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ)
    (hgl : Integrable (fun x ↦ g x * log (g x)) μ)
    (hW : Integrable (fun x ↦ exp (W x)) μ) (hWg : Integrable (fun x ↦ W x * g x) μ) :
    ∫ x, W x * g x ∂μ ≤
      entropy μ g + (∫ x, g x ∂μ) * log (∫ x, exp (W x) ∂μ) := by
  set m := ∫ x, g x ∂μ with hm_def
  set Z := ∫ x, exp (W x) ∂μ with hZ_def
  have hZ : 0 < Z := integral_exp_pos hW
  rcases (integral_nonneg_of_ae hg).eq_or_lt with hm | hm
  · -- A function with zero mean vanishes a.e., and then both sides are `0`.
    have h0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg hgi).1 hm.symm
    have hint : ∫ x, W x * g x ∂μ = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [h0] with x hx; simp [hx])
    have hent : entropy μ g = 0 := by rw [entropy_congr_ae μ h0]; exact entropy_zero μ
    rw [hint, hent, hm_def, ← hm]
    simp
  -- The supporting line of `x log x` at `a = (m / Z) exp W` gives
  -- `W g ≤ g log g + (log Z - log m - 1) g + (m / Z) exp W`.
  have hpt : ∀ᵐ x ∂μ, W x * g x ≤
      (g x * log (g x) + (log Z - log m - 1) * g x) + m / Z * exp (W x) := by
    filter_upwards [hg] with x hx
    have ha : 0 < m / Z * exp (W x) := by positivity
    have h := mul_log_sub_mul_log_ge ha hx
    rw [log_mul (div_pos hm hZ).ne' (exp_pos _).ne', log_div hm.ne' hZ.ne', log_exp] at h
    linarith [h]
  have h1 : Integrable (fun x ↦ (log Z - log m - 1) * g x) μ := hgi.const_mul _
  have h2 : Integrable (fun x ↦ m / Z * exp (W x)) μ := hW.const_mul _
  have h12 : Integrable (fun x ↦ g x * log (g x) + (log Z - log m - 1) * g x) μ := hgl.add h1
  have hb : Integrable (fun x ↦
      (g x * log (g x) + (log Z - log m - 1) * g x) + m / Z * exp (W x)) μ := h12.add h2
  refine (integral_mono_ae hWg hb hpt).trans_eq ?_
  rw [integral_add h12 h2, integral_add hgl h1, integral_const_mul, integral_const_mul, ← hm_def,
    ← hZ_def, entropy_def, ← hm_def]
  field_simp
  ring

/-- *The duality formula for entropy.* For a finite nonzero measure {lean}`μ` and an a.e.
nonnegative {lean}`g` with {lean}`g` and $`g \log g` integrable, $`\operatorname{Ent}_\mu(g)` is the
least upper bound of $`\int U g \, d\mu` over the functions $`U` with $`\exp U` integrable,
$`\int \exp U \, d\mu = 1` and $`U g` integrable. -/
theorem isLUB_entropy (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ] {g : α → ℝ}
    (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ) :
    IsLUB {r | ∃ U : α → ℝ, Integrable (fun x ↦ exp (U x)) μ ∧
        ∫ x, exp (U x) ∂μ = 1 ∧ Integrable (fun x ↦ U x * g x) μ ∧
          r = ∫ x, U x * g x ∂μ}
      (entropy μ g) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨U, hU, hU1, hUg, rfl⟩
    simpa [hU1] using integral_mul_le_entropy_add_mul_log_integral_exp μ hg hgi hgl hU hUg
  set m := ∫ x, g x ∂μ with hm_def
  set c := μ.real Set.univ
  have hm : 0 ≤ m := integral_nonneg_of_ae hg
  have hc : 0 < c := measureReal_univ_pos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- The admissible function `U = log ((g + s) / (m + s c))` with `s c = ε`.
  set s := ε / c
  have hs : 0 < s := div_pos hε hc
  have hmsc : 0 < m + s * c := by positivity
  have hgs : Integrable (fun x ↦ g x * log (g x + s)) μ := by
    have hbd : Integrable (fun x ↦ |g x * log (g x)| + s) μ := hgl.abs.add (integrable_const s)
    refine hbd.mono' (hgi.1.mul (measurable_log.comp_aemeasurable
      (hgi.1.aemeasurable.add_const s)).aestronglyMeasurable) ?_
    filter_upwards [hg] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [mul_log_add_le_mul_log_add hx hs.le,
      mul_log_le_mul_log_add hx hs.le, le_abs_self (g x * log (g x)),
      neg_abs_le (g x * log (g x))]
  set U : α → ℝ := fun x ↦ log ((g x + s) / (m + s * c))
  have hexp : (fun x ↦ exp (U x)) =ᵐ[μ] fun x ↦ (g x + s) / (m + s * c) := by
    filter_upwards [hg] with x (hx : 0 ≤ g x)
    exact exp_log (div_pos (by linarith) hmsc)
  have hexp1 : ∫ x, exp (U x) ∂μ = 1 := by
    rw [integral_congr_ae hexp, integral_div, integral_add hgi (integrable_const s),
      integral_const, smul_eq_mul, ← hm_def, mul_comm c s]
    exact div_self hmsc.ne'
  have hUg : (fun x ↦ U x * g x) =ᵐ[μ] fun x ↦ g x * log (g x + s) - g x * log (m + s * c) := by
    filter_upwards [hg] with x (hx : 0 ≤ g x)
    simp only [U]
    rw [log_div (show g x + s ≠ 0 by linarith) hmsc.ne']
    ring
  have hval := hb ⟨U, ((hgi.add (integrable_const s)).div_const _).congr hexp.symm, hexp1,
    (hgs.sub (hgi.mul_const _)).congr hUg.symm, rfl⟩
  rw [integral_congr_ae hUg, integral_sub hgs (hgi.mul_const _), integral_mul_const,
    ← hm_def] at hval
  -- `Ent_μ(g)` exceeds `∫ U g dμ` by at most `s c = ε`.
  have h₁ := integral_mono_ae hgl hgs
    (by filter_upwards [hg] with x hx using mul_log_le_mul_log_add hx hs.le)
  have h₂ := mul_log_add_le_mul_log_add hm (mul_nonneg hs.le hc.le)
  have hsc : s * c = ε := div_mul_cancel₀ ε hc.ne'
  rw [entropy_def, ← hm_def]
  linarith

/-- The integral of the logarithmic tangent gap is the entropy plus the same gap at the mean. For a
probability measure this identity holds for every real {lean}`u` and every {lean}`g` with {lean}`g`
and $`g \log g` integrable, without sign assumptions. In particular, the integral equals the entropy
when {lean}`u` is the mean, including when the mean is zero. -/
theorem integral_mul_log_sub_eq_entropy_add (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (hgi : Integrable g μ)
    (hgl : Integrable (fun x ↦ g x * log (g x)) μ) (u : ℝ) :
    ∫ x, (g x * (log (g x) - log u) - (g x - u)) ∂μ =
      entropy μ g + ((∫ x, g x ∂μ) * (log (∫ x, g x ∂μ) - log u) -
        ((∫ x, g x ∂μ) - u)) := by
  have hfun : (fun x ↦ g x * (log (g x) - log u) - (g x - u)) =
      fun x ↦ g x * log (g x) - (log u + 1) * g x + u := by
    ext x
    ring
  have h1 : Integrable (fun x ↦ (log u + 1) * g x) μ := hgi.const_mul _
  have h2 : Integrable (fun x ↦ g x * log (g x) - (log u + 1) * g x) μ := hgl.sub h1
  rw [hfun, integral_add h2 (integrable_const u), integral_sub hgl h1, integral_const_mul,
    integral_const, probReal_univ, one_smul, entropy_def]
  ring

/-- *The variational formula for entropy.* For {lean}`g` with nonnegative mean and with {lean}`g`
and $`g \log g` integrable under a probability measure, and every constant $`u > 0`,
$`\operatorname{Ent}_\mu(g) \le \int \left(g (\log g - \log u) - (g - u)\right) d\mu`. For a.e.
nonnegative {lean}`g`, the integrand is the Bregman divergence of $`x \log x` from {lean}`u` to
{lean}`g`. At $`u = \int g \, d\mu > 0` the right side is $`\operatorname{Ent}_\mu(g)`. -/
theorem entropy_le_integral_mul_log_sub (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ}
    (hm : 0 ≤ ∫ x, g x ∂μ) (hgi : Integrable g μ)
    (hgl : Integrable (fun x ↦ g x * log (g x)) μ) {u : ℝ} (hu : 0 < u) :
    entropy μ g ≤ ∫ x, (g x * (log (g x) - log u) - (g x - u)) ∂μ := by
  rw [integral_mul_log_sub_eq_entropy_add μ hgi hgl u]
  nlinarith [mul_log_sub_mul_log_ge hu hm]

end MeasureTheory.Measure
