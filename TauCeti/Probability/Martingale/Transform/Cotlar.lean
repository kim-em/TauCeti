/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ConditionalMaximal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotlar's inequality for martingale transforms

Let $`F` be a σ-finite filtration on $`(\Omega, \mu)` indexed by a countable set, with conditional
expectations $`E_j`, and let $`0 < \delta < 1`. A martingale transform $`T` of a terminal function
$`f` has truncations $`T_j f`, measurable at level $`j`, whose differences from the terminal
transform $`Tf` are transforms of the processes $`f - E_j f` started at $`j`. If $`T` is of weak
type $`(1, 1)` with norm $`K`, localizing to a set $`A` of level $`j` bounds the weak $`L^1` norm of
$`1_A (Tf - T_j f)` by $`K \int_A \|f - E_j f\|`. *Cotlar's inequality* turns this localized weak
bound into the pointwise bound

$`T^{\star} f \le 2^{1 / \delta - 1} M_{\delta}(Tf) + (2 / (1 - \delta))^{1 / \delta} K M_1 f`

for the maximal truncation $`T^{\star} f = \sup_j \|T_j f\|`, where
$`M_{\delta} g = \sup_j (E_j \|g\|^{\delta})^{1 / \delta}` is {name}`TauCeti.conditionalMaxPower`.

The statements here are made for an arbitrary terminal function $`G` and an arbitrary family $`T`
of functions with $`T_j` almost everywhere strongly measurable at level $`j`; the transform
structure enters only through the localized weak bound.

* {forward}`TauCeti.ae_iSup_eNorm_le_conditionalMaxPower_add_iSup_condLExp`: if
  $`\mu(A \cap \{\|G - T_j\| > t\}) \le t^{-1} \int_A h_j` for all sets $`A` of level $`j` with
  finite measure and all $`t > 0`, then
  $`\sup_j \|T_j\| \le 2^{1 / \delta - 1} (M_{\delta} G + (1 / (1 - \delta))^{1 / \delta} \sup_j E_j h_j)`
  almost everywhere.
* {forward}`TauCeti.ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one`: *Cotlar's
  inequality*. If the weak $`L^1` norm of $`1_A (G - T_j)` is at most $`K \int_A \|f - E_j f\|`,
  then
  $`\sup_j \|T_j\| \le 2^{1 / \delta - 1} M_{\delta} G + (2 / (1 - \delta))^{1 / \delta} K M_1 f`
  almost everywhere.
* {forward}`TauCeti.eLorentzNorm_iSup_eNorm_le_mul_eLpNorm_of_localized_weak_bound`: if moreover
  $`\|G\|_{1, \infty} \le K \|f\|_1`, then $`\|\sup_j \|T_j\|\|_{1, \infty} \le 48 K \|f\|_1`. For a
  transform of weak type $`(1, 1)` with norm $`K` this bounds the maximal truncation $`T^{\star}`
  from $`L^1` to weak $`L^1` by $`48 K`.

## Implementation notes

The pointwise bound combines two conditional estimates at each level $`j`. Since
$`\|T_j\|^{\delta} \le \|G\|^{\delta} + \|G - T_j\|^{\delta}` and $`T_j` is measurable at level
$`j`,
$`\|T_j\| \le 2^{1 / \delta - 1} ((E_j \|G\|^{\delta})^{1 / \delta} + (E_j \|G - T_j\|^{\delta})^{1 / \delta})`
({name}`TauCeti.MeasureTheory.ae_eNorm_le_mul_rpow_condLExp_add_rpow_condLExp`). The conditional
Kolmogorov inequality {name}`TauCeti.MeasureTheory.condLExp_rpow_le_of_measure_lt_le` bounds
$`E_j \|G - T_j\|^{\delta}` by $`(1 - \delta)^{-1} (E_j h_j)^{\delta}`. For
$`h_j = K \|f - E_j f\|`, {name}`TauCeti.MeasureTheory.condLExp_eNorm_sub_condExp_le` gives
$`E_j h_j \le 2 K E_j \|f\|`. The weak-type bound follows at $`\delta = 1 / 2` from the Doob
inequalities {name}`TauCeti.eLorentzNorm_conditionalMaxPower_le` and
{name}`TauCeti.eLorentzNorm_conditionalMaxPower_le_eLpNorm` for $`M_{\delta}`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, _Analysis in Banach Spaces_, Vol. I,
  Springer, 2016, §3.5, pp. 235–238.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω ι E Y : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [NormedAddCommGroup Y] [Countable ι]

section Preorder

variable [Preorder ι] {F : Filtration ι m₀} [SigmaFiniteFiltration μ F] {δ : ℝ}

/-- *Pointwise bound for truncations from localized distribution bounds.* Let $`0 < \delta < 1`, let
{lean}`G` be almost everywhere strongly measurable and let each $`T(j)` be almost everywhere
strongly measurable for the level $`F(j)`. Suppose that at each level $`j` the differences
$`G - T(j)` satisfy the localized distribution bound
$`\mu(A \cap \{\|G - T(j)\| > t\}) \le t^{-1} \int_A h(j)` for every set $`A` of level $`j` with
finite measure and every $`t > 0`. Then almost everywhere

$`\sup_j \|T j\| \le 2^{1 / \delta - 1} (M_{\delta} G + (1 / (1 - \delta))^{1 / \delta} \sup_j E_j (h j))`.
-/
theorem ae_iSup_eNorm_le_conditionalMaxPower_add_iSup_condLExp (hδ : 0 < δ) (hδ1 : δ < 1)
    {G : Ω → Y} {T : ι → Ω → Y} (hG : AEStronglyMeasurable G μ)
    (hT : ∀ j, AEStronglyMeasurable[F j] (T j) μ) (h : ι → Ω → ℝ≥0∞)
    (hloc : ∀ j A, MeasurableSet[F j] A → μ A < ∞ → ∀ t, 0 < t →
      μ.restrict A {x | ENNReal.ofReal t < ‖G x - T j x‖ₑ} ≤
        ENNReal.ofReal t⁻¹ * ∫⁻ x in A, h j x ∂μ) :
    ∀ᵐ ω ∂μ, ⨆ j, ‖T j ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) *
      (conditionalMaxPower μ F δ G ω +
        ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * ⨆ j, μ⁻[h j | F j] ω) := by
  have hlevel (j : ι) : ∀ᵐ ω ∂μ, ‖T j ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) *
      ((μ⁻[fun x => ‖G x‖ₑ ^ δ | F j] ω) ^ (1 / δ) +
        ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * μ⁻[h j | F j] ω) := by
    have hTj : AEStronglyMeasurable[F j] (fun x => ‖T j x‖ₑ ^ δ) μ := by
      obtain ⟨g, hg, hTg⟩ := hT j
      exact ⟨fun x => ‖g x‖ₑ ^ δ, (hg.eNorm.pow_const δ).stronglyMeasurable,
        hTg.mono fun x hx => by simp only [hx]⟩
    have hsplit := TauCeti.MeasureTheory.ae_eNorm_le_mul_rpow_condLExp_add_rpow_condLExp
      (F.le j) hδ hδ1.le (hG.eNorm.pow_const δ) hTj
    -- The conditional Kolmogorov inequality at the exponents `δ < 1`.
    have hkol := TauCeti.MeasureTheory.condLExp_rpow_le_of_measure_lt_le (m := F j) hδ.le hδ1
      (φ := fun x => ‖G x - T j x‖ₑ) (h := h j) fun A hA hAμ t ht => by
        simpa [Real.rpow_neg_one] using hloc j A hA hAμ t ht
    filter_upwards [hsplit, hkol] with ω hω hk
    refine hω.trans (mul_le_mul_right (add_le_add_right ?_ _) _)
    calc (μ⁻[fun x => ‖G x - T j x‖ₑ ^ δ | F j] ω) ^ (1 / δ)
        ≤ (ENNReal.ofReal (1 / (1 - δ)) * μ⁻[h j | F j] ω ^ (δ / 1)) ^ (1 / δ) := by
          gcongr
      _ = ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * μ⁻[h j | F j] ω := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hδ).le, div_one, ← ENNReal.rpow_mul,
            mul_one_div_cancel hδ.ne', ENNReal.rpow_one]
  filter_upwards [ae_all_iff.2 hlevel] with ω hω
  refine iSup_le fun j => (hω j).trans ?_
  gcongr
  · exact rpow_condLExp_le_conditionalMaxPower F δ G j ω
  · exact le_iSup (fun j => μ⁻[h j | F j] ω) j

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The constant of Cotlar's inequality:
$`2^{1 / \delta - 1} ((1 - \delta)^{-1})^{1 / \delta} \cdot 2 = (2 / (1 - \delta))^{1 / \delta}`. -/
private theorem two_rpow_mul_ofReal_rpow_mul_two (hδ : 0 < δ) (hδ1 : δ < 1) :
    (2 : ℝ≥0∞) ^ (1 / δ - 1) * ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * 2 =
      ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  have hinv : 0 ≤ 1 / δ := (one_div_pos.2 hδ).le
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos,
    ENNReal.ofReal_rpow_of_nonneg (one_div_pos.2 h1δ).le hinv, ← ENNReal.ofReal_mul
      (Real.rpow_nonneg zero_le_two _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_one_div 2 (1 - δ), Real.mul_rpow zero_le_two (one_div_pos.2 h1δ).le,
    Real.rpow_sub two_pos, Real.rpow_one]
  field_simp

/-- *Cotlar's inequality.* Let $`0 < \delta < 1`, let {lean}`G` be almost everywhere strongly
measurable and let each $`T(j)` be almost everywhere strongly measurable for the level $`F(j)`.
Suppose that for every level $`j` and every set $`A` of level $`j` with finite measure the weak
$`L^1` norm of $`1_A (G - T(j))` is at most $`K \int_A \|f - E_j f\|`. Then almost everywhere

$`\sup_j \|T j\| \le 2^{1 / \delta - 1} M_{\delta} G + (2 / (1 - \delta))^{1 / \delta} K M_1 f`.

For the truncations $`T j = T_j f` of a martingale transform {lean}`T` of weak type $`(1, 1)` with
norm {lean}`K`, and $`G = Tf` its terminal value, the hypothesis is the weak bound for the transform
of the process $`1_A (f - E_j f)` started at $`j`. -/
theorem ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one (hδ : 0 < δ)
    (hδ1 : δ < 1) {G : Ω → Y} {T : ι → Ω → Y} (hG : AEStronglyMeasurable G μ)
    (hT : ∀ j, AEStronglyMeasurable[F j] (T j) μ) (f : Ω → E) (K : ℝ≥0)
    (hloc : ∀ j A, MeasurableSet[F j] A → μ A < ∞ →
      eLorentzNorm (A.indicator fun x => G x - T j x) 1 ∞ μ ≤
        K * ∫⁻ x in A, ‖f x - μ[f | F j] x‖ₑ ∂μ) :
    ∀ᵐ ω ∂μ, ⨆ j, ‖T j ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) * conditionalMaxPower μ F δ G ω +
      ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) * K * conditionalMaxPower μ F 1 f ω := by
  have hdist (j : ι) (A : Set Ω) (hA : MeasurableSet[F j] A) (hAμ : μ A < ∞) (t : ℝ)
      (ht : 0 < t) : μ.restrict A {x | ENNReal.ofReal t < ‖G x - T j x‖ₑ} ≤
        ENNReal.ofReal t⁻¹ * ∫⁻ x in A, K * ‖f x - μ[f | F j] x‖ₑ ∂μ := by
    have hcheb := measure_ofReal_lt_enorm_le_rpow_neg_mul_eLorentzNorm_top (μ := μ)
      (f := A.indicator fun x => G x - T j x) one_pos ht
    rw [ENNReal.ofReal_one, ENNReal.rpow_one, Real.rpow_neg_one] at hcheb
    rw [Measure.restrict_apply' (F.le j A hA), lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine le_trans (le_of_eq ?_) (hcheb.trans (mul_le_mul_right (hloc j A hA hAμ) _))
    congr 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hmain := ae_iSup_eNorm_le_conditionalMaxPower_add_iSup_condLExp hδ hδ1 hG hT
    (fun j x => K * ‖f x - μ[f | F j] x‖ₑ) hdist
  have hlevel (j : ι) : ∀ᵐ ω ∂μ,
      μ⁻[fun x => K * ‖f x - μ[f | F j] x‖ₑ | F j] ω ≤
        K * (2 * μ⁻[fun x => ‖f x‖ₑ | F j] ω) := by
    filter_upwards [condLExp_smul' (mΩ := F j) (fun x => ‖f x - μ[f | F j] x‖ₑ)
      (c := (K : ℝ≥0∞)) ENNReal.coe_ne_top,
      TauCeti.MeasureTheory.condLExp_eNorm_sub_condExp_le (m := F j) (P := μ) f]
      with ω hω hle
    simp only [Pi.smul_def, smul_eq_mul] at hω
    rw [hω]
    exact mul_le_mul_right (by simpa using hle) _
  filter_upwards [hmain, ae_all_iff.2 hlevel] with ω hω hj
  refine hω.trans ?_
  have hsup : ⨆ j, μ⁻[fun x => K * ‖f x - μ[f | F j] x‖ₑ | F j] ω ≤
      K * (2 * conditionalMaxPower μ F 1 f ω) := by
    refine iSup_le fun j => (hj j).trans ?_
    gcongr
    simpa using rpow_condLExp_le_conditionalMaxPower (μ := μ) F 1 f j ω
  calc (2 : ℝ≥0∞) ^ (1 / δ - 1) * (conditionalMaxPower μ F δ G ω +
        ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) *
          ⨆ j, μ⁻[fun x => K * ‖f x - μ[f | F j] x‖ₑ | F j] ω)
      ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) * (conditionalMaxPower μ F δ G ω +
        ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * (K * (2 * conditionalMaxPower μ F 1 f ω))) := by
        gcongr
    _ = _ := by
        rw [mul_add, ← two_rpow_mul_ofReal_rpow_mul_two hδ hδ1]
        ring

end Preorder

section LinearOrder

variable [LinearOrder ι] {F : Filtration ι m₀} [SigmaFiniteFiltration μ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- *Weak type $`(1, 1)` of the maximal truncation.* Let {lean}`G` be almost everywhere strongly
measurable with $`\|G\|_{1, \infty} \le K \|f\|_1`, and let each $`T(j)` be almost everywhere
strongly measurable for the level $`F(j)`. Suppose that for every level $`j` and every set $`A` of
level $`j` with finite measure the weak $`L^1` norm of $`1_A (G - T(j))` is at most
$`K \int_A \|f - E_j f\|`. Then

$`\|\sup_j \|T(j)\|\|_{1, \infty} \le 48 K \|f\|_1`.

For a martingale transform {lean}`T` of weak type $`(1, 1)` with norm {lean}`K`, applied to
{lean}`f` with truncations $`T j = T_j f` and terminal value $`G = Tf`, this bounds the maximal
truncation $`T^{\star} f = \sup_j \|T_j f\|` from $`L^1` to weak $`L^1` by $`48 K`. -/
theorem eLorentzNorm_iSup_eNorm_le_mul_eLpNorm_of_localized_weak_bound {G : Ω → Y}
    {T : ι → Ω → Y} (hG : AEStronglyMeasurable G μ)
    (hT : ∀ j, AEStronglyMeasurable[F j] (T j) μ) (f : Ω → E) (K : ℝ≥0)
    (hGK : eLorentzNorm G 1 ∞ μ ≤ K * eLpNorm f 1 μ)
    (hloc : ∀ j A, MeasurableSet[F j] A → μ A < ∞ →
      eLorentzNorm (A.indicator fun x => G x - T j x) 1 ∞ μ ≤
        K * ∫⁻ x in A, ‖f x - μ[f | F j] x‖ₑ ∂μ) :
    eLorentzNorm (fun ω => ⨆ j, ‖T j ω‖ₑ) 1 ∞ μ ≤ 48 * K * eLpNorm f 1 μ := by
  have hpt := ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one
    (δ := 1 / 2) (by norm_num) (by norm_num) hG hT f K hloc
  have hc₁ : (2 : ℝ≥0∞) ^ (1 / (1 / 2 : ℝ) - 1) = 2 := by norm_num
  have hc₂ : ENNReal.ofReal ((2 / (1 - 1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))) = 16 := by
    rw [show (2 / (1 - 1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) = 16 by norm_num]
    exact ENNReal.ofReal_ofNat 16
  rw [hc₁, hc₂] at hpt
  -- Doob's weak-type inequalities for `M_{1/2}` on weak `L¹` and for `M₁` on `L¹`.
  have hM : eLorentzNorm (conditionalMaxPower μ F (1 / 2) G) 1 ∞ μ ≤ 4 * (K * eLpNorm f 1 μ) := by
    have h := eLorentzNorm_conditionalMaxPower_le (μ := μ) (F := F) (p := 1) (δ := 1 / 2)
      (by norm_num) (by norm_num) G
    have h4 : ENNReal.ofReal (1 / (1 - 1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) = 4 := by
      rw [show (1 / (1 - 1 / 2 : ℝ)) = 2 by norm_num, show (1 / (1 / 2 : ℝ)) = 2 by norm_num,
        ENNReal.ofReal_ofNat, ENNReal.rpow_two]
      norm_num
    rw [ENNReal.ofReal_one, h4] at h
    exact h.trans (mul_le_mul_right hGK _)
  have hM₁ : eLorentzNorm (conditionalMaxPower μ F 1 f) 1 ∞ μ ≤ eLpNorm f 1 μ := by
    simpa using eLorentzNorm_conditionalMaxPower_le_eLpNorm (μ := μ) (F := F) (p := 1) (δ := 1)
      one_pos le_rfl f
  have hsup : AEStronglyMeasurable (fun ω => ⨆ j, ‖T j ω‖ₑ) μ :=
    (AEMeasurable.iSup fun j => ((hT j).mono (F.le j)).eNorm).aestronglyMeasurable
  have hMG := (measurable_conditionalMaxPower (μ := μ) F (1 / 2) G).aestronglyMeasurable (μ := μ)
  have hMf := (measurable_conditionalMaxPower (μ := μ) F 1 f).aestronglyMeasurable (μ := μ)
  calc eLorentzNorm (fun ω => ⨆ j, ‖T j ω‖ₑ) 1 ∞ μ
      ≤ eLorentzNorm ((fun ω => 2 * conditionalMaxPower μ F (1 / 2) G ω) +
          fun ω => 16 * (K : ℝ≥0∞) * conditionalMaxPower μ F 1 f ω) 1 ∞ μ :=
        eLorentzNorm_mono_eNorm_ae hsup (hpt.mono fun ω hω => by simpa using hω)
    _ ≤ ENNReal.ofReal (2 ^ ((1 : ℝ≥0∞)⁻¹).toReal) *
          (eLorentzNorm (fun ω => 2 * conditionalMaxPower μ F (1 / 2) G ω) 1 ∞ μ +
            eLorentzNorm (fun ω => 16 * (K : ℝ≥0∞) * conditionalMaxPower μ F 1 f ω) 1 ∞ μ) :=
        eLorentzNorm_add_le le_top
    _ ≤ 2 * (2 * (4 * (K * eLpNorm f 1 μ)) + 16 * K * eLpNorm f 1 μ) := by
        rw [eLorentzNorm_const_mul_ennreal _ hMG, eLorentzNorm_const_mul_ennreal _ hMf]
        simp only [inv_one, ENNReal.toReal_one, Real.rpow_one, ENNReal.ofReal_ofNat]
        gcongr
    _ = 48 * K * eLpNorm f 1 μ := by ring

end LinearOrder

end TauCeti
