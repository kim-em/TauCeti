/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.VectorValued
import TauCeti.Analysis.Normed.Module.Bases.Auerbach
import TauCeti.MeasureTheory.Integral.MaximalFunction.Subsingleton
import scripts.DocRoles

set_option doc.verso true

/-!
# The vector-valued maximal inequality of Fefferman and Stein

Let $`\mu` be an additive Haar measure on a real normed space $`E` of finite dimension $`n`, let
$`M` be the centred Hardy–Littlewood maximal function ({name}`TauCeti.maximalFunction`) and let
$`1 < p, r < \infty`. The *vector-valued maximal inequality* of Fefferman and Stein bounds the
$`\mathcal{l}^r`-valued maximal function of a countable family on $`L^p(\mathcal{l}^r)`:

$`\left\|\left(\sum_i (M f_i)^r\right)^{1/r}\right\|_p \le C(n, p, r) \left\|\left(\sum_i \|f_i\|^r\right)^{1/r}\right\|_p`.

For $`r = 2` this is the square-function form that Littlewood–Paley theory uses. This file states it
as a single theorem for every $`1 < p, r < \infty`, with a constant
{forward_lean}`TauCeti.vectorMaximalFunctionConst n p r` that depends only on the dimension and the
exponents, not on $`E`, its norm, the measure or the family.

The three ranges of $`p` are proved elsewhere: $`p = r` is
{name}`TauCeti.lintegral_tsum_maximalFunction_rpow_le`, $`r < p` is
{name}`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le_of_exponent_lt`, and $`p < r` is
{name}`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le_of_lt_exponent`. The last is stated
through a continuous linear equivalence $`e` from $`E` to $`\iota \to \mathbb{R}` and pays the
factor $`(\|e\| \|e^{-1}\|)^{n p}`. Coordinates in an Auerbach basis
({name}`TauCeti.exists_continuousLinearEquiv_pi_norm_le_one_and_norm_symm_le`) have
$`\|e\| \|e^{-1}\| \le n`, which makes that factor at most $`n^{n p}` on every $`n`-dimensional
space. In dimension zero the maximal function of $`f` is $`\|f\|_e`
({name}`TauCeti.maximalFunction_of_subsingleton`), and the inequality holds with constant $`1`.

## Main declarations

* {forward}`TauCeti.vectorMaximalFunctionConst`: the constant $`C(n, p, r)`.
* {forward}`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le`: the inequality for the integrals
  $`\int^{-} \left(\sum_i (\cdot_i)^r\right)^{p/r}`.
* {forward}`TauCeti.eLpNorm_tsum_maximalFunction_rpow_rpow_inv_le`: the inequality for the $`L^p`
  seminorms of the pointwise $`\mathcal{l}^r` norms.

## References

* C. Fefferman, E. M. Stein, _Some maximal inequalities_, Amer. J. Math. *93* (1971), 107–115,
  Theorem 1.
* L. Grafakos, _Classical Fourier Analysis_, Theorem 5.6.6.
-/

public section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal

/-- The constant $`C(n, p, r)` of the vector-valued maximal inequality of Fefferman and Stein
({forward}`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le`) in dimension {lean}`n`, for
$`L^p(\mathcal{l}^r)`. With $`c(t) = 2 t 2^{t - 1} / (t - 1)`, $`c(n, t) = c(t) 4^n` the constant
{forward_lean}`TauCeti.maximalFunctionConst n t` of the scalar maximal inequality and $`A` the
constant {lean}`TauCeti.vectorMaximalFunctionWeakConst n r` of the weak type $`(1, 1)` bound, it is

* $`n^{n p} (p / (p - 1) \cdot 2 A + p / (r - p) \cdot 2^r c(n, r))` for $`p < r`;
* $`c(n, p)` for $`p = r`;
* $`(c(r) 5^n c(n, s)^{1 / s})^{p / r}` for $`r < p`, where $`s = p / (p - r)`. -/
noncomputable def vectorMaximalFunctionConst (n : ℕ) (p r : ℝ) : ℝ≥0∞ :=
  if p < r then
    ENNReal.ofReal ((n : ℝ) ^ n) ^ p *
      (ENNReal.ofReal (p / (p - 1)) * (2 * vectorMaximalFunctionWeakConst n r) +
        ENNReal.ofReal (p / (r - p)) * (2 ^ r * maximalFunctionConst n r))
  else if p = r then maximalFunctionConst n p
  else
    (ENNReal.ofReal (2 * r * 2 ^ (r - 1) / (r - 1)) * 5 ^ n *
      (ENNReal.ofReal (2 * (p / (p - r)) * 2 ^ (p / (p - r) - 1) / (p / (p - r) - 1)) *
        4 ^ n) ^ ((p - r) / p)) ^ (p / r)

/-- Below the exponent of the sum, $`p < r`, the constant
{lean}`TauCeti.vectorMaximalFunctionConst n p r` is that of
{name}`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le_of_lt_exponent` in Auerbach coordinates,
where $`\|e\| \|e^{-1}\| \le n`. -/
theorem vectorMaximalFunctionConst_of_lt (n : ℕ) {p r : ℝ} (h : p < r) :
    vectorMaximalFunctionConst n p r =
      ENNReal.ofReal ((n : ℝ) ^ n) ^ p *
        (ENNReal.ofReal (p / (p - 1)) * (2 * vectorMaximalFunctionWeakConst n r) +
          ENNReal.ofReal (p / (r - p)) * (2 ^ r * maximalFunctionConst n r)) := by
  rw [vectorMaximalFunctionConst, ite_eq_left h]

/-- On the diagonal $`p = r` the constant {lean}`TauCeti.vectorMaximalFunctionConst n p p` is the
constant {lean}`TauCeti.maximalFunctionConst n p` of the scalar maximal inequality. -/
@[simp]
theorem vectorMaximalFunctionConst_self (n : ℕ) (p : ℝ) :
    vectorMaximalFunctionConst n p p = maximalFunctionConst n p := by
  rw [vectorMaximalFunctionConst, ite_eq_right (lt_irrefl p), ite_eq_left rfl]

/-- Above the exponent of the sum, $`r < p`, the constant
{lean}`TauCeti.vectorMaximalFunctionConst n p r` is that of
{name}`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le_of_exponent_lt`. -/
theorem vectorMaximalFunctionConst_of_gt (n : ℕ) {p r : ℝ} (h : r < p) :
    vectorMaximalFunctionConst n p r =
      (ENNReal.ofReal (2 * r * 2 ^ (r - 1) / (r - 1)) * 5 ^ n *
        (ENNReal.ofReal (2 * (p / (p - r)) * 2 ^ (p / (p - r) - 1) / (p / (p - r) - 1)) *
          4 ^ n) ^ ((p - r) / p)) ^ (p / r) := by
  rw [vectorMaximalFunctionConst, ite_eq_right h.not_gt, ite_eq_right h.ne']

/-- The constant {lean}`TauCeti.vectorMaximalFunctionConst n p r` is finite for $`0 < r`, in
particular for every $`1 < p, r < \infty`. -/
theorem vectorMaximalFunctionConst_ne_top (n : ℕ) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    vectorMaximalFunctionConst n p r ≠ ∞ := by
  rcases lt_trichotomy p r with h | rfl | h
  · have hn : (n : ℝ) ^ n = ((n ^ n : ℕ) : ℝ) := (Nat.cast_pow n n).symm
    rw [vectorMaximalFunctionConst_of_lt n h, vectorMaximalFunctionWeakConst_def, hn]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero
      (ENNReal.ofReal_pos.2 (Nat.cast_pos.2 Nat.pow_self_pos)).ne' ENNReal.ofReal_ne_top)
      (by finiteness)
  · simp
  · have hp : 0 < p := hr.trans h
    rw [vectorMaximalFunctionConst_of_gt n h]
    exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg hp.le hr.le) (ENNReal.mul_ne_top
      (by finiteness) (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) hp.le)
        (by finiteness)))

/-- In dimension zero and for $`1 < p < r`, the constant
{lean}`TauCeti.vectorMaximalFunctionConst 0 p r` is at least $`1`, the optimal constant there. -/
private theorem one_le_vectorMaximalFunctionConst_zero_of_lt {p r : ℝ} (hp : 1 < p) (h : p < r) :
    1 ≤ vectorMaximalFunctionConst 0 p r := by
  rw [vectorMaximalFunctionConst_of_lt 0 h, Nat.cast_zero, pow_zero, ENNReal.ofReal_one,
    ENNReal.one_rpow, one_mul]
  have h1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) :=
    ENNReal.one_le_ofReal.2 ((one_le_div (by linarith)).2 (by linarith))
  have h2 : 1 ≤ vectorMaximalFunctionWeakConst 0 r := by
    rw [vectorMaximalFunctionWeakConst_def, pow_zero]
    exact le_self_add
  calc (1 : ℝ≥0∞) = 1 * (1 * 1) := by simp
    _ ≤ ENNReal.ofReal (p / (p - 1)) * (2 * vectorMaximalFunctionWeakConst 0 r) := by
        gcongr
        exact one_le_two
    _ ≤ _ := le_self_add

variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [ENorm F] [Countable κ]

/-- *The vector-valued maximal inequality of Fefferman and Stein.* Let {lean}`μ` be an additive Haar
measure on a real normed space {lean}`E` of finite dimension $`n` and let $`1 < p, r < \infty`. For
every countable family $`f_i`, the $`\mathcal{l}^r`-valued maximal function is bounded on
$`L^p(\mathcal{l}^r)`:

$`\int^{-} \left(\sum_i (M f_i)^r\right)^{p/r} \, d\mu \le C(n, p, r) \int^{-} \left(\sum_i \|f_i\|_e^r\right)^{p/r} \, d\mu`,

where $`C(n, p, r)` (that is, {name}`TauCeti.vectorMaximalFunctionConst` at $`n`, $`p` and $`r`)
depends only on $`n`, {lean}`p` and {lean}`r`. For $`r = 2` this is the square-function form
$`\left\|\left(\sum_i (M f_i)^2\right)^{1/2}\right\|_p \le C' \left\|\left(\sum_i \|f_i\|^2\right)^{1/2}\right\|_p`;
the $`L^p` form is {forward}`TauCeti.eLpNorm_tsum_maximalFunction_rpow_rpow_inv_le`. -/
theorem lintegral_rpow_tsum_maximalFunction_rpow_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : κ → E → F} (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) {p r : ℝ} (hp : 1 < p)
    (hr : 1 < r) :
    ∫⁻ x, (∑' i, maximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ ≤
      vectorMaximalFunctionConst (finrank ℝ E) p r *
        ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ := by
  rcases lt_trichotomy p r with h | rfl | h
  · rcases (finrank ℝ E).eq_zero_or_pos with hn | hn
    · -- In dimension zero `M fᵢ = ‖fᵢ‖ₑ`, and the constant is at least `1`.
      have : Subsingleton E := finrank_zero_iff.1 hn
      simp_rw [maximalFunction_of_subsingleton]
      rw [hn]
      exact le_mul_of_one_le_left' (one_le_vectorMaximalFunctionConst_zero_of_lt hp h)
    · -- In positive dimension, transport to `Fin n → ℝ` by Auerbach coordinates.
      have : Nonempty (Fin (finrank ℝ E)) := Fin.pos_iff_nonempty.1 hn
      obtain ⟨e, he, he'⟩ := exists_continuousLinearEquiv_pi_norm_le_one_and_norm_symm_le
        (ι := Fin (finrank ℝ E)) (𝕜 := ℝ) (E := E) (Fintype.card_fin _)
      refine (lintegral_rpow_tsum_maximalFunction_rpow_le_of_lt_exponent μ e hf hp h).trans ?_
      rw [vectorMaximalFunctionConst_of_lt _ h, Fintype.card_fin]
      gcongr
      calc ‖(e : E →L[ℝ] Fin (finrank ℝ E) → ℝ)‖ * ‖(e.symm : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E)‖
          ≤ 1 * (Fintype.card (Fin (finrank ℝ E)) : ℝ) := by gcongr
        _ = finrank ℝ E := by simp
  · simpa [div_self (by linarith : p ≠ 0)] using lintegral_tsum_maximalFunction_rpow_le μ hf hp
  · rw [vectorMaximalFunctionConst_of_gt _ h]
    exact lintegral_rpow_tsum_maximalFunction_rpow_le_of_exponent_lt μ hf hr h

/-- *The vector-valued maximal inequality of Fefferman and Stein for $`L^p` seminorms.* For
$`1 < p < \infty` and $`1 < r < \infty`, the pointwise $`\mathcal{l}^r` norms satisfy

$`\left\|\left(\sum_i (M f_i)^r\right)^{1/r}\right\|_p \le C(n, p, r)^{1/p} \left\|\left(\sum_i \|f_i\|_e^r\right)^{1/r}\right\|_p`,

with $`C(n, p, r)` (that is, {name}`TauCeti.vectorMaximalFunctionConst` at $`n`, $`p` and $`r`)
({name}`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le`). -/
theorem eLpNorm_tsum_maximalFunction_rpow_rpow_inv_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : κ → E → F} (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) {p : ℝ≥0∞} {r : ℝ}
    (hp : 1 < p) (hp_top : p ≠ ∞) (hr : 1 < r) :
    eLpNorm (fun x => (∑' i, maximalFunction μ (f i) x ^ r) ^ r⁻¹) p μ ≤
      vectorMaximalFunctionConst (finrank ℝ E) p.toReal r ^ (1 / p.toReal) *
        eLpNorm (fun x => (∑' i, ‖f i x‖ₑ ^ r) ^ r⁻¹) p μ := by
  have hp1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpow : ∀ a : ℝ≥0∞, (a ^ r⁻¹) ^ p.toReal = a ^ (p.toReal / r) := fun a => by
    rw [← ENNReal.rpow_mul, inv_mul_eq_div]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      ((Measurable.tsum fun i => (measurable_maximalFunction μ (f i)).pow_const r).pow_const
        _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      ((AEMeasurable.tsum fun i => (hf i).pow_const r).pow_const _).aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simp only [eNorm_eq_self, hpow]
  gcongr
  exact lintegral_rpow_tsum_maximalFunction_rpow_le μ hf hp1 hr

end TauCeti
