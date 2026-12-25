/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Raising
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant terms of Eisenstein series at the cusps

For a weight {forward_lean (ns := TauCeti.EisensteinSeries)}`(W : (Fin 2 → ZMod N) → ℂ)` and
$`k \ge 3`, the weighted Eisenstein series
$`G_W(z) = \sum_{x \in \mathbb{Z}^2} W(x \bmod N) (x_0 z + x_1)^{-k}` tends at $`i\infty` to the sum
of its row $`x_0 = 0`, $`\sum_{n \in \mathbb{Z}} W(0, n) n^{-k}`: every other summand decays like
$`(\operatorname{Im} z)^{-k}`, and the series is dominated uniformly on the imaginary axis. Since
slashing by $`\gamma \in \operatorname{SL}_2(\mathbb{Z})` changes $`W` to
$`a \mapsto W(a \gamma^{-1})`, the constant term of $`G_W` at the cusp $`\gamma \infty = a / c` is
the sum over the multiples of the row $`(-c, a)` of $`\gamma^{-1}`:
$`\sum_{n \in \mathbb{Z}} W(-n c, n a) n^{-k}`.

For the Eisenstein series with character $`G_k^{\psi,\varphi}`, with $`\psi` modulo $`u` and
$`\varphi` modulo $`v`, this sum factors: the constant term at $`a / c` vanishes unless $`v \mid c`,
and then equals
$`\psi(-c / v) \varphi^{-1}(a) \sum_{n \in \mathbb{Z}} \psi(n) \varphi^{-1}(n) n^{-k}`. These are
the constant-term vectors whose span is compared with the image of the constant-term map on
$`M_k(N, \chi)` in the cusp–Eisenstein decomposition
$`M_k(N, \chi) = S_k(N, \chi) \oplus E_k(N, \chi)`.

## Main results

* {forward}`TauCeti.EisensteinSeries.tendsto_weightedEisensteinSeries_atImInfty`: the limit of
  $`G_W` at $`i\infty`.
* {forward}`TauCeti.EisensteinSeries.valueAtInfty_weightedEisensteinSeries_slash`: the value at
  $`i\infty` of every $`\operatorname{SL}_2(\mathbb{Z})`-translate of $`G_W`.
* {forward}`TauCeti.EisensteinSeries.constantTermAt_weightedEisensteinSeriesMF`: the constant term
  of $`G_W` at every cusp.
* {forward}`TauCeti.EisensteinSeries.constantTermAt_charEisensteinSeriesMF`: the constant term of
  $`G_k^{\psi,\varphi}` at every cusp.
* {forward}`TauCeti.EisensteinSeries.constantTermAt_charEisensteinSeriesMFRaise`: the constant term
  of $`G_k^{\psi,\varphi}(tz)` at every cusp, with the scaling factor $`(\gcd(c,t)/t)^k`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §4.2
  and §4.5.
-/

public section

noncomputable section

open ModularForm Matrix Matrix.SpecialLinearGroup CongruenceSubgroup Complex Filter
open UpperHalfPlane hiding I
open EisensteinSeries

open scoped MatrixGroups Topology

namespace TauCeti.EisensteinSeries

variable {N : ℕ} (W : (Fin 2 → ZMod N) → ℂ) {k : ℤ}

/-- On the imaginary axis, a summand $`(x_0 z + x_1)^{-k}` with $`x_0 \ne 0` tends to $`0`, and a
summand with $`x_0 = 0` is the constant $`x_1^{-k}`. -/
lemma tendsto_eisSummand_ofComplex_I_mul (hk : 0 < k) (x : Fin 2 → ℤ) :
    Tendsto (fun t : ℝ ↦ eisSummand k x (ofComplex (I * t))) atTop
      (𝓝 (if x 0 = 0 then (x 1 : ℂ) ^ (-k) else 0)) := by
  by_cases hx : x 0 = 0
  · simp [eisSummand, hx]
  simp only [hx, ↓reduceIte]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_zpow_atTop_zero (neg_neg_of_pos hk))
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hz : ((ofComplex (I * t) : ℍ) : ℂ) = I * t := by
    rw [ofComplex_apply_of_im_pos (by simpa using ht), UpperHalfPlane.coe_mk]
  -- the imaginary part `x₀ t` bounds the linear form from below
  have hle : t ≤ ‖(x 0 : ℂ) * (ofComplex (I * t) : ℍ) + x 1‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    have h1 : (1 : ℝ) ≤ |(x 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hx
    simpa [hz, abs_mul, abs_of_pos ht] using le_mul_of_one_le_left ht.le h1
  rw [eisSummand, _root_.zpow_neg, norm_inv, norm_zpow, _root_.zpow_neg]
  exact inv_anti₀ (zpow_pos ht _) (zpow_le_zpow_left₀ hk.le ht.le hle)

variable [NeZero N]

/-- The weighted series tends along the imaginary axis to the sum of its row $`x_0 = 0`. -/
private lemma tendsto_weightedEisensteinSeries_ofComplex_I_mul (hk : 3 ≤ k) :
    Tendsto (fun t : ℝ ↦ weightedEisensteinSeries W k (ofComplex (I * t))) atTop
      (𝓝 (∑' n : ℤ, W ((↑) ∘ ![0, n]) * (n : ℂ) ^ (-k))) := by
  have hk' : (2 : ℝ) < k := by exact_mod_cast (by omega : (2 : ℤ) < k)
  have hk0 : 0 < k := by omega
  have hB : (0 : ℝ) < 1 := one_pos
  -- the limit, as a sum over all integer pairs, is supported on the row `x₀ = 0`
  have hrow : ∑' n : ℤ, W ((↑) ∘ ![0, n]) * (n : ℂ) ^ (-k) =
      ∑' x : Fin 2 → ℤ, W ((↑) ∘ x) * (if x 0 = 0 then (x 1 : ℂ) ^ (-k) else 0) := by
    have hinj : Function.Injective fun n : ℤ ↦ ![0, n] := fun m n h ↦ by
      simpa using congrFun h 1
    rw [← hinj.tsum_eq]
    · simp
    · intro x hx
      have hx0 : x 0 = 0 := by
        by_contra h
        simp [h] at hx
      exact ⟨x 1, by ext i; fin_cases i <;> simp [hx0]⟩
  rw [hrow]
  simp_rw [weightedEisensteinSeries_def]
  refine tendsto_tsum_of_dominated_convergence (bound := fun x : Fin 2 → ℤ ↦
      (∑ b, ‖W b‖) * (r ⟨⟨0, 1⟩, hB⟩ ^ (-k : ℝ) * ‖x‖ ^ (-k : ℝ)))
    (((summable_one_div_norm_rpow hk').mul_left _).mul_left _)
    (fun x ↦ (tendsto_eisSummand_ofComplex_I_mul hk0 x).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht x
  have hz : (ofComplex (I * t) : ℍ) ∈ verticalStrip 0 1 := by
    rw [ofComplex_apply_of_im_pos (by simpa using (zero_lt_one.trans_le ht))]
    simpa [verticalStrip] using ht
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · exact Finset.single_le_sum (f := fun b ↦ ‖W b‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ _)
  · simpa only [eisSummand, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
      Int.cast_neg] using summand_bound_of_mem_verticalStrip (by positivity) x hB hz

/-- *The limit at $`i\infty` of a weighted Eisenstein series*: for $`k \ge 3`, the series
$`\sum_{x \in \mathbb{Z}^2} W(x) (x_0 z + x_1)^{-k}` tends to
$`\sum_{n \in \mathbb{Z}} W(0, n) n^{-k}`. -/
theorem tendsto_weightedEisensteinSeries_atImInfty (hk : 3 ≤ k) :
    Tendsto (weightedEisensteinSeries W k) atImInfty
      (𝓝 (∑' n : ℤ, W ((↑) ∘ ![0, n]) * (n : ℂ) ^ (-k))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hlim := TauCeti.ModularFormClass.tendsto_valueAtInfty
    (weightedEisensteinSeriesMF W hk) hN (by simp)
  rw [coe_weightedEisensteinSeriesMF] at hlim
  -- the limit along `i∞` is also the limit along the imaginary axis
  rw [tendsto_nhds_unique (tendsto_weightedEisensteinSeries_ofComplex_I_mul W hk)
    (hlim.comp tendsto_ofComplex_I_mul_atTop_atImInfty)]
  exact hlim

/-- The value at $`i\infty` of a weighted Eisenstein series is the sum of its row $`x_0 = 0`. -/
theorem valueAtInfty_weightedEisensteinSeries (hk : 3 ≤ k) :
    valueAtInfty (weightedEisensteinSeries W k) =
      ∑' n : ℤ, W ((↑) ∘ ![0, n]) * (n : ℂ) ^ (-k) :=
  (tendsto_weightedEisensteinSeries_atImInfty W hk).limUnder_eq

/-- *The value at $`i\infty` of a translated weighted Eisenstein series.* For
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}_2(\mathbb{Z})`, the
value at $`i\infty` of $`G_W \mid[k] \gamma` is $`\sum_{n \in \mathbb{Z}} W(-n c, n a) n^{-k}`: only
the multiples of the row $`(-c, a)` of $`\gamma^{-1}` contribute, the pairs whose linear form
vanishes at the cusp $`a / c`. -/
theorem valueAtInfty_weightedEisensteinSeries_slash (hk : 3 ≤ k) (γ : SL(2, ℤ)) :
    valueAtInfty (weightedEisensteinSeries W k ∣[k] γ) =
      ∑' n : ℤ, W ((↑) ∘ ![-(n * γ 1 0), n * γ 0 0]) * (n : ℂ) ^ (-k) := by
  rw [weightedEisensteinSeries_slash_apply, valueAtInfty_weightedEisensteinSeries _ hk]
  refine tsum_congr fun n ↦ ?_
  congr 2
  ext i
  fin_cases i <;> simp [vecMul, dotProduct, Matrix.adjugate_fin_two]

/-- *The constant term of a weighted Eisenstein series at every cusp.* At the cusp represented by
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}_2(\mathbb{Z})`, the
constant term of $`G_W` is $`\sum_{n \in \mathbb{Z}} W(-n c, n a) n^{-k}`. -/
theorem constantTermAt_weightedEisensteinSeriesMF (hk : 3 ≤ k) (γ : SL(2, ℤ)) :
    constantTermAt γ (weightedEisensteinSeriesMF W hk) =
      ∑' n : ℤ, W ((↑) ∘ ![-(n * γ 1 0), n * γ 0 0]) * (n : ℂ) ^ (-k) := by
  have h : weightedEisensteinSeries W k ∣[k] mapGL ℝ γ = weightedEisensteinSeries W k ∣[k] γ :=
    (SL_slash _ γ).symm
  rw [constantTermAt_eq_valueAtInfty, coe_translate, coe_weightedEisensteinSeriesMF, h,
    valueAtInfty_weightedEisensteinSeries_slash W hk]

variable {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- *The constant term of the Eisenstein series with character at every cusp.* For {lean}`ψ` modulo
{lean}`u`, {lean}`φ` modulo {lean}`v` with $`u v \mid N`, and
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}_2(\mathbb{Z})`, the
constant term of $`G_k^{\psi,\varphi}` at the cusp $`a / c` is
$`\psi(-c / v) \varphi^{-1}(a) \sum_{n \in \mathbb{Z}} \psi(n) \varphi^{-1}(n) n^{-k}` if
$`v \mid c`, and $`0` otherwise. -/
theorem constantTermAt_charEisensteinSeriesMF (hk : 3 ≤ k) (huv : u * v ∣ N) (γ : SL(2, ℤ)) :
    constantTermAt γ (charEisensteinSeriesMF ψ φ hk huv) =
      if (v : ℤ) ∣ γ 1 0 then
        ψ ((-(γ 1 0 / v) : ℤ) : ZMod u) * φ⁻¹ (γ 0 0 : ZMod v) *
          ∑' n : ℤ, ψ (n : ZMod u) * φ⁻¹ (n : ZMod v) * (n : ℂ) ^ (-k)
      else 0 := by
  have h : weightedEisensteinSeries (charWeight N ψ φ) k ∣[k] mapGL ℝ γ =
      weightedEisensteinSeries (charWeight N ψ φ) k ∣[k] γ :=
    (SL_slash _ γ).symm
  rw [constantTermAt_eq_valueAtInfty, coe_translate, coe_charEisensteinSeriesMF, h,
    valueAtInfty_weightedEisensteinSeries_slash _ hk, tsum_charWeight_mul_zpow ψ φ huv]

/-- *The constant term of a raised character Eisenstein series at every cusp.* At the cusp $`a/c`,
put $`g = \gcd(c,t)`. The constant term of $`G_k^{\psi,\varphi}(tz)` is $`(g/t)^k` times
$`\psi(-c/(gv)) \varphi^{-1}(ta/g) \sum_n \psi(n) \varphi^{-1}(n) n^{-k}` when $`v \mid c/g`, and is
zero otherwise. No primitivity or parity hypothesis is needed. The integer divisions are exact in
the nonvanishing branch. -/
theorem constantTermAt_charEisensteinSeriesMFRaise {t : ℕ} (hk : 3 ≤ k)
    (htuv : t * (u * v) ∣ N) (γ : SL(2, ℤ)) :
    constantTermAt γ (charEisensteinSeriesMFRaise ψ φ t hk htuv) =
      ((Int.gcd (γ 1 0) t : ℂ) / t) ^ k *
        (if (v : ℤ) ∣ γ 1 0 / Int.gcd (γ 1 0) t then
          ψ ((-(γ 1 0 / Int.gcd (γ 1 0) t / v) : ℤ) : ZMod u) *
            φ⁻¹ (((t : ℤ) * γ 0 0 / Int.gcd (γ 1 0) t : ℤ) : ZMod v) *
            ∑' n : ℤ, ψ (n : ZMod u) * φ⁻¹ (n : ZMod v) * (n : ℂ) ^ (-k)
        else 0) := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  obtain ⟨δ, hδa, hδc, hδ⟩ := _root_.ModularForm.exists_constantTermAt_levelRaise
    (charEisensteinSeriesMF ψ φ hk dvd_rfl) (Gamma1_map_le_conjAct_scaleGL_of_dvd htuv) γ
  rw [charEisensteinSeriesMFRaise_eq_levelRaise, hδ,
    constantTermAt_charEisensteinSeriesMF ψ φ hk dvd_rfl, hδa, hδc]

end TauCeti.EisensteinSeries
