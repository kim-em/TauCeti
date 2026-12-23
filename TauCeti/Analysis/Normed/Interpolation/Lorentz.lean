/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.L1Linfty
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Hardy
import scripts.DocRoles

set_option doc.verso true

/-!
# Real interpolation of $`(L^1, L^{\infty})` and Lorentz classes

For $`0 < \theta < 1`, $`1 / p = 1 - \theta`, and $`1 \le q \le \infty`, Peetre's $`K`-method
applied to the Lebesgue couple $`(L^1(\mu; E), L^{\infty}(\mu; E))`
({name}`TauCeti.CompatibleCouple.lebesgue`) coincides with the Lorentz class $`L^{p, q}(\mu; E)`
({name}`TauCeti.MemLorentz`), with equivalent norms:

* *Lower bound (constant $`1`):* $`t \|f\|^*(t) \le \int_0^t \|f\|^* \le K(t, v)`, giving
  $`\|f\|_{p, q} \le \|v\|_{\theta, q}` for all $`q \in [0, \infty]` over any normed field
  $`\mathbb{k}` ({forward}`TauCeti.CompatibleCouple.eLorentzNorm_le_kMethodENorm_lebesgue_one_top`).
* *Upper bounds:* when $`E` is also a real normed space, $`K(t, v) = \int_0^t \|f\|^*` and the
  prefix Hardy bound ({name}`TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le`) gives
  $`\|v\|_{\theta, q} \le \theta^{-1} \|f\|_{p, q}`
  ({forward}`TauCeti.CompatibleCouple.kMethodENorm_lebesgue_one_top_le_eLorentzNorm`); without
  {name}`NormedSpace` ℝ $`E`, indicator truncation gives
  $`\|v\|_{\theta, q} \le 2 \theta^{-1} \|f\|_{p, q}`
  ({forward}`TauCeti.CompatibleCouple.kMethodENorm_lebesgue_one_top_le_two_mul_eLorentzNorm`).
* *Embedding into $`L^1 + L^{\infty}` and characterization:* every $`f \in L^{p, q}` ($`q \ne 0`)
  has $`\int_0^t \|f\|^* < \infty`
  ({forward}`TauCeti.MemLorentz.integratedDecreasingRearrangement_lt_top`), hence represents an
  element of $`L^1 + L^{\infty}` ({forward}`TauCeti.MemLorentz.exists_l1AddLinfty`), and for
  $`1 \le q \le \infty` $`(L^1, L^{\infty})_{\theta, q}` represents precisely $`L^{p, q}`
  ({forward}`TauCeti.CompatibleCouple.exists_mem_kMethod_lebesgue_one_top_iff_memLorentz`).
* *Diagonal isomorphism and sharpness:* $`(L^1, L^{\infty})_{\theta, p}` isomorphic to
  $`L^p(\mu; E)` as normed spaces over $`\mathbb{k}`
  ({forward}`TauCeti.CompatibleCouple.lebesgueOneTopKMethodEquivLp`), and
  $`t \mapsto t^{\theta - 1}` on $`(0, \infty)` attains
  $`\|v\|_{\theta, \infty} = \theta^{-1} \|f\|_{p, \infty}`
  ({forward}`TauCeti.CompatibleCouple.kMethodENorm_lebesgue_one_top_rpow_sub_one`).

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §5.2–§5.3 (Theorems 5.2.1 and 5.3.1).
* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., GTM 249, Springer, 2014, §1.4.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

section Helpers

variable {θ : ℝ} {p : ℝ≥0∞}

private theorem exp_ne_zero_of_inv_eq (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) : p ≠ 0 := fun h ↦ by
  rw [h, ENNReal.inv_zero] at hp; exact ENNReal.ofReal_ne_top hp.symm

private theorem exp_ne_top_of_inv_eq (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    p ≠ ∞ := fun h ↦
  (ENNReal.ofReal_pos.2 (sub_pos.2 hθ.2)).ne (by simpa [h] using hp.symm)

private theorem toReal_inv_eq_one_sub (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    (p⁻¹).toReal = 1 - θ := by
  rw [hp, ENNReal.toReal_ofReal (sub_nonneg.2 hθ.2.le)]

private theorem one_le_of_inv_eq (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    1 ≤ p :=
  ENNReal.inv_le_one.1 <| hp.trans_le <| ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)

end Helpers

section EmbeddingIntoSum

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {θ : ℝ} {p q : ℝ≥0∞}

/-- Quantitative bound $`\int_0^t \|f\|^* \le \|f\|_{p, \infty} \cdot (t^{\theta} / \theta)` for
$`0 < \theta < 1`, $`1 / p = 1 - \theta`, and $`t \ge 0`. -/
theorem integratedDecreasingRearrangement_le_eLorentzNorm_top {ε : Type*} [TopologicalSpace ε]
    [ENorm ε] {f : α → ε} (hf : AEStronglyMeasurable f μ) (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) {t : ℝ} (ht : 0 ≤ t) :
    μ.integratedDecreasingRearrangement (‖f ·‖ₑ) t ≤
      eLorentzNorm f p ∞ μ * ENNReal.ofReal (t ^ θ / θ) := by
  obtain rfl | ht0 := ht.eq_or_lt
  · simp
  rw [μ.integratedDecreasingRearrangement_apply, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  calc ∫⁻ s in Ioo 0 t, μ.decreasingRearrangement (‖f ·‖ₑ) s
      ≤ ∫⁻ s in Ioo 0 t, eLorentzNorm f p ∞ μ * ENNReal.ofReal (s ^ (θ - 1)) := by
        refine setLIntegral_mono_ae ((measurable_const.mul
          ((measurable_id.pow_const _).ennreal_ofReal)).aemeasurable)
          (Eventually.of_forall fun s hs ↦ ?_)
        have hle : ENNReal.ofReal (s ^ (1 - θ)) * μ.decreasingRearrangement (‖f ·‖ₑ) s ≤
            eLorentzNorm f p ∞ μ := by
          rw [eLorentzNorm_top_eq_iSup_Ioi hf (exp_ne_zero_of_inv_eq hp),
            toReal_inv_eq_one_sub hθ hp]
          exact le_iSup₂_of_le s hs.1 le_rfl
        have hmul : ENNReal.ofReal (s ^ (θ - 1)) * ENNReal.ofReal (s ^ (1 - θ)) = 1 := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1,
            sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]
        calc μ.decreasingRearrangement (‖f ·‖ₑ) s
            = ENNReal.ofReal (s ^ (θ - 1)) *
                (ENNReal.ofReal (s ^ (1 - θ)) * μ.decreasingRearrangement (‖f ·‖ₑ) s) := by
              rw [← mul_assoc, hmul, one_mul]
          _ ≤ eLorentzNorm f p ∞ μ * ENNReal.ofReal (s ^ (θ - 1)) := by
              rw [mul_comm (eLorentzNorm f p ∞ μ)]; exact mul_le_mul_right hle _
    _ = eLorentzNorm f p ∞ μ * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (θ - 1)) :=
        lintegral_const_mul _ ((measurable_id.pow_const _).ennreal_ofReal)
    _ = eLorentzNorm f p ∞ μ * ENNReal.ofReal (t ^ θ / θ) := by
        rw [lintegral_ofReal_rpow_Ioo (by linarith [hθ.1]) ht0.le, sub_add_cancel]

/-- Every function in $`L^{p, q}` with $`1 < p < \infty` ($`1 / p = 1 - \theta`, $`0 < \theta < 1`)
and $`q \ne 0` has finite rearrangement integral $`\int_0^t \|f\|^*` on bounded intervals. -/
theorem MemLorentz.integratedDecreasingRearrangement_lt_top {ε : Type*} [TopologicalSpace ε]
    [ENorm ε] {f : α → ε} (hf : MemLorentz f p q μ) (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : q ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.integratedDecreasingRearrangement (‖f ·‖ₑ) t < ∞ :=
  (integratedDecreasingRearrangement_le_eLorentzNorm_top hf.aestronglyMeasurable hθ hp
    ht).trans_lt <| ENNReal.mul_lt_top
      (hf.mono_exponent (exp_ne_zero_of_inv_eq hp) (exp_ne_top_of_inv_eq hθ hp) hq
        le_top).eLorentzNorm_lt_top ENNReal.ofReal_lt_top

/-- Every function in $`L^{p, q}(\mu; E)` ($`0 < \theta < 1`, $`1 / p = 1 - \theta`, $`q \ne 0`)
represents an element of $`L^1(\mu; E) + L^{\infty}(\mu; E)`. No real normed space structure on
{lean}`E` is needed. -/
theorem MemLorentz.exists_l1AddLinfty {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : α → E} (hf : MemLorentz f p q μ) (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : q ≠ 0) :
    ∃ u : L1AddLinfty 𝕜 E μ, ⇑(L1AddLinfty.toAEEqFun 𝕜 u) =ᵐ[μ] f :=
  (L1AddLinfty.exists_toAEEqFun_ae_eq_iff_integratedDecreasingRearrangement_lt_top one_pos).2
    ⟨hf.aestronglyMeasurable, hf.integratedDecreasingRearrangement_lt_top hθ hp hq zero_le_one⟩

end EmbeddingIntoSum

namespace CompatibleCouple

variable {𝕜 E α : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {θ : ℝ} {p q : ℝ≥0∞}

/-! ### Compatibility between {name}`l1Linfty` and
$`\operatorname{lebesgue}(\mathbb{k}, E, \mu, 1, \infty)` -/

/-- The embedding of the sum space of {lean}`lebesgue 𝕜 E μ 1 ∞` into $`L^1 + L^{\infty}` preserves
the $`K`-method norm. -/
theorem kMethodENorm_l1Linfty_sumSpaceEmbed (θ : ℝ) (q : ℝ≥0∞)
    (v : (lebesgue 𝕜 E μ 1 ∞).SumSpace) :
    (l1Linfty 𝕜 E μ).kMethodENorm θ q ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v) =
      (lebesgue 𝕜 E μ 1 ∞).kMethodENorm θ q v := by
  rw [kMethodENorm_def, kMethodENorm_def]
  exact eLpNorm_congr_ae (ae_pos_multHaar.mono fun t ht ↦ by
    dsimp only; rw [kFunctional_l1Linfty_sumSpaceEmbed ht.le])

/-- The embedding {name}`sumSpaceEmbed` preserves $`K`-method membership between the sum space of
{lean}`lebesgue 𝕜 E μ 1 ∞` and $`L^1(\mu; E) + L^{\infty}(\mu; E)`. -/
theorem mem_kMethod_lebesgue_one_top_iff_l1Linfty {v : (lebesgue 𝕜 E μ 1 ∞).SumSpace} :
    v ∈ (lebesgue 𝕜 E μ 1 ∞).kMethod θ q ↔
      (lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v ∈ (l1Linfty 𝕜 E μ).kMethod θ q := by
  rw [mem_kMethod_iff, mem_kMethod_iff, kMethodENorm_l1Linfty_sumSpaceEmbed]

/-- The $`q = \infty` interpolation norm of $`L^1 + L^{\infty}` is the supremum of the weighted
integrals of the decreasing rearrangement. -/
theorem kMethodENorm_l1Linfty_top_eq_iSup [NormedSpace ℝ E] (θ : ℝ)
    {u : L1AddLinfty 𝕜 E μ} {f : α → E}
    (hu : ⇑(L1AddLinfty.toAEEqFun 𝕜 u) =ᵐ[μ] f) :
    (l1Linfty 𝕜 E μ).kMethodENorm θ ∞ u = ⨆ t > 0, ENNReal.ofReal (t ^ (-θ)) *
      μ.integratedDecreasingRearrangement (‖f ·‖ₑ) t := by
  rw [kMethodENorm_def, eLpNorm_exponent_top (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u),
    eLpNormEssSup_eq_essSup_eNorm]
  have hcont : ContinuousOn (fun t : ℝ ↦
      t ^ (-θ) * (l1Linfty 𝕜 E μ).kFunctional t u) (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      (continuousOn_kFunctional _)
  rw [essSup_multHaar_eq_iSup_Ioi fun t ht ↦
    (hcont.eNorm t ht).mono (Ici_subset_Ioi.2 ht)]
  refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
  rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le)),
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ofReal_kFunctional_l1Linfty hu ht.le]

/-- The $`q = \infty` norm formula for the Lebesgue couple $`(L^1, L^{\infty})`. -/
theorem kMethodENorm_lebesgue_one_top_top_eq_iSup [NormedSpace ℝ E] (θ : ℝ)
    {v : (lebesgue 𝕜 E μ 1 ∞).SumSpace} {f : α → E}
    (hv : ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v)) =ᵐ[μ] f) :
    (lebesgue 𝕜 E μ 1 ∞).kMethodENorm θ ∞ v = ⨆ t > 0, ENNReal.ofReal (t ^ (-θ)) *
      μ.integratedDecreasingRearrangement (‖f ·‖ₑ) t := by
  rw [← kMethodENorm_l1Linfty_sumSpaceEmbed]
  exact kMethodENorm_l1Linfty_top_eq_iSup θ hv

/-! ### Equivalence of the $`K`-method norm and the Lorentz gauge -/

/-- *Lower bound ($`\|f\|_{p, q} \le \|u\|_{\theta, q}`).* For $`0 < \theta < 1`,
$`1 / p = 1 - \theta`, and any $`q \in [0, \infty]`, the Lorentz gauge is bounded by the $`K`-method
norm of $`(L^1, L^{\infty})`. -/
theorem eLorentzNorm_le_kMethodENorm_l1Linfty (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) {u : L1AddLinfty 𝕜 E μ} {f : α → E}
    (hu : ⇑(L1AddLinfty.toAEEqFun 𝕜 u) =ᵐ[μ] f) :
    eLorentzNorm f p q μ ≤ (l1Linfty 𝕜 E μ).kMethodENorm θ q u := by
  rw [eLorentzNorm_eq_eLpNorm ((AEEqFun.aestronglyMeasurable _).congr hu)
    (exp_ne_zero_of_inv_eq hp), kMethodENorm_def]
  refine eLpNorm_mono_eNorm_ae
    (μ.measurable_rpow_mul_decreasingRearrangement _ _).aestronglyMeasurable
    (ae_pos_multHaar.mono fun t ht ↦ ?_)
  simp only [eNorm_eq_self]
  calc ENNReal.ofReal (t ^ (p⁻¹).toReal) * μ.decreasingRearrangement (‖f ·‖ₑ) t
      = ENNReal.ofReal (t ^ (-θ)) * (ENNReal.ofReal t * μ.decreasingRearrangement (‖f ·‖ₑ) t) := by
        rw [toReal_inv_eq_one_sub hθ hp, sub_eq_neg_add, Real.rpow_add_one ht.ne',
          ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), mul_assoc]
    _ ≤ ENNReal.ofReal (t ^ (-θ)) * ENNReal.ofReal ((l1Linfty 𝕜 E μ).kFunctional t u) :=
        mul_le_mul_right
          ((μ.mul_decreasingRearrangement_le_integratedDecreasingRearrangement _ t).trans
            (integratedDecreasingRearrangement_le_ofReal_kFunctional_l1Linfty hu ht.le)) _
    _ = ‖t ^ (-θ) * (l1Linfty 𝕜 E μ).kFunctional t u‖ₑ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
          Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le))]

/-- *Lower bound ($`\|f\|_{p, q} \le \|v\|_{\theta, q}`)* for the Lebesgue couple
$`(L^1, L^{\infty})`. -/
theorem eLorentzNorm_le_kMethodENorm_lebesgue_one_top (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) {v : (lebesgue 𝕜 E μ 1 ∞).SumSpace} {f : α → E}
    (hv : ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v)) =ᵐ[μ] f) :
    eLorentzNorm f p q μ ≤ (lebesgue 𝕜 E μ 1 ∞).kMethodENorm θ q v :=
  kMethodENorm_l1Linfty_sumSpaceEmbed θ q v ▸ eLorentzNorm_le_kMethodENorm_l1Linfty hθ hp hv

/-- *General upper bound ($`\|u\|_{\theta, q} \le 2 \theta^{-1} \|f\|_{p, q}`).* Over any normed
field {lean}`𝕜` (without requiring {lean}`NormedSpace ℝ E`), indicator truncation and the prefix
Hardy inequality bound the $`K`-method norm of $`(L^1, L^{\infty})` by $`2 \theta^{-1}` times the
Lorentz gauge for $`1 \le q \le \infty`. -/
theorem kMethodENorm_l1Linfty_le_two_mul_eLorentzNorm (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : 1 ≤ q) {u : L1AddLinfty 𝕜 E μ} {f : α → E}
    (hu : ⇑(L1AddLinfty.toAEEqFun 𝕜 u) =ᵐ[μ] f) :
    (l1Linfty 𝕜 E μ).kMethodENorm θ q u ≤ 2 * ENNReal.ofReal θ⁻¹ * eLorentzNorm f p q μ := by
  set g : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (t ^ (-θ)) * μ.integratedDecreasingRearrangement (‖f ·‖ₑ) t
  rw [kMethodENorm_def, eLorentzNorm_eq_eLpNorm ((AEEqFun.aestronglyMeasurable _).congr hu)
    (exp_ne_zero_of_inv_eq hp), toReal_inv_eq_one_sub hθ hp]
  calc eLpNorm (fun t ↦ t ^ (-θ) * (l1Linfty 𝕜 E μ).kFunctional t u) q multHaar
      ≤ eLpNorm (fun t ↦ 2 * g t) q multHaar :=
        eLpNorm_mono_eNorm_ae (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u)
          (ae_pos_multHaar.mono fun t ht ↦ by
            rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
              (kFunctional_nonneg ht.le)), eNorm_eq_self,
              ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
            exact (mul_le_mul_right (ofReal_kFunctional_l1Linfty_le_two_mul hu ht.le) _).trans_eq
              (mul_left_comm _ _ _))
    _ = 2 * eLpNorm g q multHaar := eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hq)
    _ ≤ _ := by
      simp only [g, μ.integratedDecreasingRearrangement_apply]
      exact (mul_le_mul_right (eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le hθ.1 hq
        (μ.measurable_decreasingRearrangement _).aemeasurable) 2).trans_eq (mul_assoc _ _ _).symm

/-- *General upper bound ($`\|v\|_{\theta, q} \le 2 \theta^{-1} \|f\|_{p, q}`)* for the Lebesgue
couple $`(L^1, L^{\infty})`, without requiring {lean}`NormedSpace ℝ E`. -/
theorem kMethodENorm_lebesgue_one_top_le_two_mul_eLorentzNorm (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : 1 ≤ q) {v : (lebesgue 𝕜 E μ 1 ∞).SumSpace}
    {f : α → E}
    (hv : ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v)) =ᵐ[μ] f) :
    (lebesgue 𝕜 E μ 1 ∞).kMethodENorm θ q v ≤ 2 * ENNReal.ofReal θ⁻¹ * eLorentzNorm f p q μ :=
  kMethodENorm_l1Linfty_sumSpaceEmbed θ q v ▸
    kMethodENorm_l1Linfty_le_two_mul_eLorentzNorm hθ hp hq hv

/-- *Sharp Hardy upper bound ($`\|u\|_{\theta, q} \le \theta^{-1} \|f\|_{p, q}`)* when {lean}`E` is
also a real normed space: combining $`K(t, u) = \int_0^t \|f\|^*` with the prefix Hardy inequality
gives the sharp constant $`\theta^{-1}` for $`0 < \theta < 1`, $`1 / p = 1 - \theta`, and
$`1 \le q \le \infty`. -/
theorem kMethodENorm_l1Linfty_le_eLorentzNorm [NormedSpace ℝ E] (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : 1 ≤ q) {u : L1AddLinfty 𝕜 E μ} {f : α → E}
    (hu : ⇑(L1AddLinfty.toAEEqFun 𝕜 u) =ᵐ[μ] f) :
    (l1Linfty 𝕜 E μ).kMethodENorm θ q u ≤ ENNReal.ofReal θ⁻¹ * eLorentzNorm f p q μ := by
  rw [kMethodENorm_def, eLorentzNorm_eq_eLpNorm ((AEEqFun.aestronglyMeasurable _).congr hu)
    (exp_ne_zero_of_inv_eq hp), toReal_inv_eq_one_sub hθ hp]
  refine (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u)
    (ae_pos_multHaar.mono fun t ht ↦ ?_)).trans
    (eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le hθ.1 hq
      (μ.measurable_decreasingRearrangement _).aemeasurable)
  rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le)),
    eNorm_eq_self, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
    ofReal_kFunctional_l1Linfty hu ht.le, μ.integratedDecreasingRearrangement_apply]

/-- *Sharp Hardy upper bound ($`\|v\|_{\theta, q} \le \theta^{-1} \|f\|_{p, q}`)* for the Lebesgue
couple $`(L^1, L^{\infty})` when {lean}`E` is also a real normed space. -/
theorem kMethodENorm_lebesgue_one_top_le_eLorentzNorm [NormedSpace ℝ E] (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : 1 ≤ q) {v : (lebesgue 𝕜 E μ 1 ∞).SumSpace}
    {f : α → E}
    (hv : ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v)) =ᵐ[μ] f) :
    (lebesgue 𝕜 E μ 1 ∞).kMethodENorm θ q v ≤ ENNReal.ofReal θ⁻¹ * eLorentzNorm f p q μ :=
  kMethodENorm_l1Linfty_sumSpaceEmbed θ q v ▸ kMethodENorm_l1Linfty_le_eLorentzNorm hθ hp hq hv

/-! ### Membership characterization $`(L^1, L^{\infty})_{\theta, q} = L^{p, q}` -/

/-- An element {lean}`u` of $`L^1 + L^{\infty}` represented by {lean}`f` lies in
$`(L^1, L^{\infty})_{\theta, q}` ($`0 < \theta < 1`, $`1 / p = 1 - \theta`, $`1 \le q \le \infty`)
if and only if $`f \in L^{p, q}(\mu; E)`. -/
theorem mem_kMethod_l1Linfty_iff_memLorentz (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : 1 ≤ q) {u : L1AddLinfty 𝕜 E μ} {f : α → E}
    (hu : ⇑(L1AddLinfty.toAEEqFun 𝕜 u) =ᵐ[μ] f) :
    u ∈ (l1Linfty 𝕜 E μ).kMethod θ q ↔ MemLorentz f p q μ := by
  rw [mem_kMethod_iff, memLorentz_iff]
  exact ⟨fun h ↦ (eLorentzNorm_le_kMethodENorm_l1Linfty hθ hp hu).trans_lt h,
    fun h ↦ (kMethodENorm_l1Linfty_le_two_mul_eLorentzNorm hθ hp hq hu).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) h)⟩

/-- An element {lean}`v` of the sum space of {lean}`lebesgue 𝕜 E μ 1 ∞` represented by {lean}`f`
lies in $`(L^1, L^{\infty})_{\theta, q}` ($`0 < \theta < 1`, $`1 / p = 1 - \theta`,
$`1 \le q \le \infty`) if and only if $`f \in L^{p, q}(\mu; E)`. -/
theorem mem_kMethod_lebesgue_one_top_iff_memLorentz (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : 1 ≤ q) {v : (lebesgue 𝕜 E μ 1 ∞).SumSpace}
    {f : α → E}
    (hv : ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v)) =ᵐ[μ] f) :
    v ∈ (lebesgue 𝕜 E μ 1 ∞).kMethod θ q ↔ MemLorentz f p q μ :=
  mem_kMethod_lebesgue_one_top_iff_l1Linfty.trans (mem_kMethod_l1Linfty_iff_memLorentz hθ hp hq hv)

/-- *Real interpolation of $`(L^1, L^{\infty})` at function level:* for $`0 < \theta < 1`,
$`1 / p = 1 - \theta`, and $`1 \le q \le \infty`, a function $`f : \alpha \to E` is represented by
an element of $`(L^1, L^{\infty})_{\theta, q}` if and only if {lean}`f` belongs to the Lorentz class
$`L^{p, q}(\mu; E)`. -/
theorem exists_mem_kMethod_lebesgue_one_top_iff_memLorentz (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (hq : 1 ≤ q) {f : α → E} :
    (∃ v ∈ (lebesgue 𝕜 E μ 1 ∞).kMethod θ q,
      ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed v)) =ᵐ[μ] f) ↔
      MemLorentz f p q μ := by
  refine ⟨fun ⟨v, hv, hvf⟩ ↦ (mem_kMethod_lebesgue_one_top_iff_memLorentz hθ hp hq hvf).1 hv,
    fun hf ↦ ?_⟩
  obtain ⟨u, hu⟩ := hf.exists_l1AddLinfty (𝕜 := 𝕜) hθ hp (zero_lt_one.trans_le hq).ne'
  obtain ⟨v, rfl⟩ := lebesgue_one_top_sumSpaceEmbed_surjective u
  exact ⟨v, (mem_kMethod_lebesgue_one_top_iff_memLorentz hθ hp hq hu).2 hf, hu⟩

/-! ### Diagonal normed-space isomorphism $`(L^1, L^{\infty})_{\theta, p}` isomorphic to $`L^p` as
normed spaces over $`\mathbb{k}` -/

section Diagonal

private theorem memLp_toAEEqFun_kMethodSpace (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (u : (lebesgue 𝕜 E μ 1 ∞).KMethodSpace θ p) :
    MemLp (L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed (KMethodSpace.toSumₗ u)))
      p μ := by
  have hp0 : p ≠ 0 := ENNReal.inv_ne_top.1 (hp ▸ ENNReal.ofReal_ne_top)
  rw [← memLorentz_self hp0, memLorentz_iff]
  exact (eLorentzNorm_le_kMethodENorm_lebesgue_one_top hθ hp EventuallyEq.rfl).trans_lt
    (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u))

section

variable [Fact (1 ≤ p)]

private theorem coeFn_lpToLebesgueOneTopSum (g : Lp E p μ) :
    ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed
      (lpToLebesgueSum (𝕜 := 𝕜) (Fact.out : 1 ≤ p) le_top g))) =ᵐ[μ] ⇑g := by
  rw [sumSpaceEmbed_lpToLebesgueSum, L1AddLinfty.toAEEqFun_ofLp]

private theorem norm_toLp_kMethodSpace_le (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ))
    (u : (lebesgue 𝕜 E μ 1 ∞).KMethodSpace θ p) :
    ‖(memLp_toAEEqFun_kMethodSpace hθ hp u).toLp _‖ ≤ ‖u‖ := by
  rw [Lp.norm_toLp, KMethodSpace.norm_def]
  exact ENNReal.toReal_mono (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u)).ne (by
    rw [← eLorentzNorm_self]
    exact eLorentzNorm_le_kMethodENorm_lebesgue_one_top hθ hp EventuallyEq.rfl)

private theorem lpToLebesgueSum_mem_kMethod (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ))
    (g : Lp E p μ) :
    lpToLebesgueSum (𝕜 := 𝕜) (Fact.out : 1 ≤ p) le_top g ∈ (lebesgue 𝕜 E μ 1 ∞).kMethod θ p :=
  (mem_kMethod_lebesgue_one_top_iff_memLorentz hθ hp Fact.out (coeFn_lpToLebesgueOneTopSum g)).2
    ((memLorentz_self (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2 (Lp.memLp g))

private theorem norm_lpToLebesgueOneTopKMethod_le (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (g : Lp E p μ) :
    ‖KMethodSpace.mk (lpToLebesgueSum (𝕜 := 𝕜) (Fact.out : 1 ≤ p) le_top g)
      (lpToLebesgueSum_mem_kMethod hθ hp g)‖ ≤ 2 * θ⁻¹ * ‖g‖ := by
  have hle := kMethodENorm_lebesgue_one_top_le_two_mul_eLorentzNorm (q := p) hθ hp Fact.out
    (coeFn_lpToLebesgueOneTopSum (𝕜 := 𝕜) g)
  rw [eLorentzNorm_self] at hle
  rw [KMethodSpace.norm_mk, Lp.norm_def, ← ENNReal.toReal_ofReal (inv_nonneg.2 hθ.1.le),
    ← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.ofReal_ne_top) (Lp.eLpNorm_ne_top g)) hle

private def lebesgueOneTopKMethodToLp (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    (lebesgue 𝕜 E μ 1 ∞).KMethodSpace θ p →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun u := (memLp_toAEEqFun_kMethodSpace hθ hp u).toLp _
      map_add' u v := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by simp only [map_add]; exact AEEqFun.coeFn_add _ _)
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by simp only [map_smul]; exact AEEqFun.coeFn_smul _ _) }
    1 fun u ↦ (norm_toLp_kMethodSpace_le hθ hp u).trans_eq (one_mul _).symm

private def lpToLebesgueOneTopKMethod (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    Lp E p μ →L[𝕜] (lebesgue 𝕜 E μ 1 ∞).KMethodSpace θ p :=
  LinearMap.mkContinuous
    { toFun g := KMethodSpace.mk (lpToLebesgueSum (𝕜 := 𝕜) (Fact.out : 1 ≤ p) le_top g)
        (lpToLebesgueSum_mem_kMethod hθ hp g)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    (2 * θ⁻¹) (norm_lpToLebesgueOneTopKMethod_le hθ hp)

end

/-- *Diagonal real interpolation isomorphism:* for $`0 < \theta < 1` and $`1 / p = 1 - \theta`, the
real interpolation space $`(L^1(\mu; E), L^{\infty}(\mu; E))_{\theta, p}` is isomorphic as a normed
space over {lean}`𝕜` to $`L^p(\mu; E)`, with forward norm at most $`1` and inverse norm at most
$`2 \theta^{-1}` (and at most $`\theta^{-1}` when {lean}`E` is also a real normed space). -/
def lebesgueOneTopKMethodEquivLp (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    letI : Fact (1 ≤ p) :=
      ⟨ENNReal.inv_le_one.1 (hp.trans_le (ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)))⟩
    (lebesgue 𝕜 E μ 1 ∞).KMethodSpace θ p ≃L[𝕜] Lp E p μ :=
  letI : Fact (1 ≤ p) := ⟨one_le_of_inv_eq hθ hp⟩
  ContinuousLinearEquiv.ofContinuousLinearMap
    (lebesgueOneTopKMethodToLp hθ hp) (lpToLebesgueOneTopKMethod hθ hp)
    (ContinuousLinearMap.ext <|
      show Function.RightInverse (lpToLebesgueOneTopKMethod hθ hp)
        (lebesgueOneTopKMethodToLp hθ hp) from
      fun g ↦ Lp.ext <| (memLp_toAEEqFun_kMethodSpace hθ hp _).coeFn_toLp.trans <| by
      simp only [lpToLebesgueOneTopKMethod, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, KMethodSpace.toSumₗ_mk, sumSpaceEmbed_lpToLebesgueSum,
        L1AddLinfty.toAEEqFun_ofLp]
      exact EventuallyEq.rfl)
    (ContinuousLinearMap.ext <|
      show Function.LeftInverse (lpToLebesgueOneTopKMethod hθ hp)
        (lebesgueOneTopKMethodToLp hθ hp) from
      fun u ↦ KMethodSpace.ext <| (lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed_injective <|
      L1AddLinfty.toAEEqFun_injective <| AEEqFun.ext <| by
        simp only [lpToLebesgueOneTopKMethod, lebesgueOneTopKMethodToLp,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, KMethodSpace.toSumₗ_mk,
          sumSpaceEmbed_lpToLebesgueSum, L1AddLinfty.toAEEqFun_ofLp]
        exact MemLp.coeFn_toLp _)

/-- The diagonal isomorphism $`(L^1, L^{\infty})_{\theta, p}` isomorphic to $`L^p(\mu; E)` as normed
spaces over $`\mathbb{k}` sends {lean}`u` to an $`L^p` element representing the same function almost
everywhere as {lean}`u` in $`L^1 + L^{\infty}`. -/
theorem coeFn_lebesgueOneTopKMethodEquivLp (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (u : (lebesgue 𝕜 E μ 1 ∞).KMethodSpace θ p) :
    ⇑(lebesgueOneTopKMethodEquivLp hθ hp u) =ᵐ[μ]
      ⇑(L1AddLinfty.toAEEqFun 𝕜 ((lebesgue 𝕜 E μ 1 ∞).sumSpaceEmbed (KMethodSpace.toSumₗ u))) :=
  (memLp_toAEEqFun_kMethodSpace hθ hp u).coeFn_toLp

/-- In the ambient sum space of $`(L^1, L^{\infty})`, the inverse isomorphism
$`L^p(\mu; E) \to (L^1, L^{\infty})_{\theta, p}` agrees with {name}`lpToLebesgueSum`. -/
@[simp]
theorem toSumₗ_lebesgueOneTopKMethodEquivLp_symm (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (g : Lp E p μ) :
    letI : Fact (1 ≤ p) :=
      ⟨ENNReal.inv_le_one.1 (hp.trans_le (ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)))⟩
    KMethodSpace.toSumₗ ((lebesgueOneTopKMethodEquivLp (𝕜 := 𝕜) hθ hp).symm g) =
      lpToLebesgueSum (𝕜 := 𝕜) (Fact.out : 1 ≤ p) le_top g := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq hθ hp⟩
  simp [lebesgueOneTopKMethodEquivLp, lpToLebesgueOneTopKMethod]

/-- The forward isomorphism $`(L^1, L^{\infty})_{\theta, p} \to L^p(\mu; E)` is norm-nonincreasing
($`\|\cdot\|_p \le \|\cdot\|_{\theta, p}`). -/
theorem norm_lebesgueOneTopKMethodEquivLp_le (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (u : (lebesgue 𝕜 E μ 1 ∞).KMethodSpace θ p) :
    letI : Fact (1 ≤ p) :=
      ⟨ENNReal.inv_le_one.1 (hp.trans_le (ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)))⟩
    ‖lebesgueOneTopKMethodEquivLp hθ hp u‖ ≤ ‖u‖ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq hθ hp⟩
  exact norm_toLp_kMethodSpace_le hθ hp u

/-- Over any normed field {lean}`𝕜` (without requiring {lean}`NormedSpace ℝ E`), the inverse
isomorphism $`L^p(\mu; E) \to (L^1, L^{\infty})_{\theta, p}` satisfies
$`\|\cdot\|_{\theta, p} \le 2 \theta^{-1} \|\cdot\|_p`. -/
theorem norm_lebesgueOneTopKMethodEquivLp_symm_le (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (g : Lp E p μ) :
    letI : Fact (1 ≤ p) :=
      ⟨ENNReal.inv_le_one.1 (hp.trans_le (ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)))⟩
    ‖(lebesgueOneTopKMethodEquivLp (𝕜 := 𝕜) hθ hp).symm g‖ ≤ 2 * θ⁻¹ * ‖g‖ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq hθ hp⟩
  exact norm_lpToLebesgueOneTopKMethod_le hθ hp g

/-- When {lean}`E` is also a real normed space, the inverse isomorphism
$`L^p(\mu; E) \to (L^1, L^{\infty})_{\theta, p}` has norm bounded by the sharp Hardy constant
$`\theta^{-1}`. -/
theorem norm_lebesgueOneTopKMethodEquivLp_symm_le_of_normedSpace_real [NormedSpace ℝ E]
    (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) (g : Lp E p μ) :
    letI : Fact (1 ≤ p) :=
      ⟨ENNReal.inv_le_one.1 (hp.trans_le (ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)))⟩
    ‖(lebesgueOneTopKMethodEquivLp (𝕜 := 𝕜) hθ hp).symm g‖ ≤ θ⁻¹ * ‖g‖ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq hθ hp⟩
  have hle := kMethodENorm_lebesgue_one_top_le_eLorentzNorm (q := p) hθ hp Fact.out
    (coeFn_lpToLebesgueOneTopSum (𝕜 := 𝕜) g)
  rw [eLorentzNorm_self] at hle
  rw [KMethodSpace.norm_def, toSumₗ_lebesgueOneTopKMethodEquivLp_symm, Lp.norm_def,
    ← ENNReal.toReal_ofReal (inv_nonneg.2 hθ.1.le), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle

section OpNorm

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' E]

/-- Over a nontrivially normed field, the forward isomorphism (a continuous $`\mathbb{k}'`-linear
map from $`(L^1, L^{\infty})_{\theta, p}` to $`L^p(\mu; E)`) has operator norm at most $`1`. -/
theorem opNorm_lebesgueOneTopKMethodEquivLp_le (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    letI : Fact (1 ≤ p) :=
      ⟨ENNReal.inv_le_one.1 (hp.trans_le (ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)))⟩
    ‖(lebesgueOneTopKMethodEquivLp (𝕜 := 𝕜') (E := E) (μ := μ) hθ hp).toContinuousLinearMap‖
      ≤ 1 := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq hθ hp⟩
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using norm_lebesgueOneTopKMethodEquivLp_le hθ hp u

/-- Over any nontrivially normed field (without requiring {lean}`NormedSpace ℝ E`), the inverse
isomorphism (a continuous $`\mathbb{k}'`-linear map from $`L^p(\mu; E)` to
$`(L^1, L^{\infty})_{\theta, p}`) has operator norm at most $`2 \theta^{-1}`. -/
theorem opNorm_lebesgueOneTopKMethodEquivLp_symm_le (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    letI : Fact (1 ≤ p) :=
      ⟨ENNReal.inv_le_one.1 (hp.trans_le (ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)))⟩
    ‖((lebesgueOneTopKMethodEquivLp (𝕜 := 𝕜') (E := E) (μ := μ) hθ hp).symm).toContinuousLinearMap‖
      ≤ 2 * θ⁻¹ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq hθ hp⟩
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (inv_nonneg.2 hθ.1.le))
    (norm_lebesgueOneTopKMethodEquivLp_symm_le hθ hp)

/-- When {lean}`E` is also a real normed space, the inverse isomorphism (a continuous
$`\mathbb{k}'`-linear map from $`L^p(\mu; E)` to $`(L^1, L^{\infty})_{\theta, p}`) has operator norm
bounded by the sharp Hardy constant $`\theta^{-1}`. -/
theorem opNorm_lebesgueOneTopKMethodEquivLp_symm_le_of_normedSpace_real [NormedSpace ℝ E]
    (hθ : θ ∈ Ioo 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    letI : Fact (1 ≤ p) :=
      ⟨ENNReal.inv_le_one.1 (hp.trans_le (ENNReal.ofReal_le_one.2 (sub_le_self 1 hθ.1.le)))⟩
    ‖((lebesgueOneTopKMethodEquivLp (𝕜 := 𝕜') (E := E) (μ := μ) hθ hp).symm).toContinuousLinearMap‖
      ≤ θ⁻¹ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq hθ hp⟩
  exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hθ.1.le)
    (norm_lebesgueOneTopKMethodEquivLp_symm_le_of_normedSpace_real hθ hp)

end OpNorm

end Diagonal

/-! ### Sharpness of the Hardy constant $`\theta^{-1}` -/

section Sharpness

private theorem eLorentzNorm_rpow_sub_one_Ioi (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    eLorentzNorm (fun t : ℝ ↦ t ^ (θ - 1)) p ∞ (volume.restrict (Ioi 0)) = 1 := by
  have hpow : (fun t : ℝ ↦ t ^ (θ - 1)) = fun t : ℝ ↦ t ^ (-(p⁻¹).toReal) := by
    ext t; rw [toReal_inv_eq_one_sub hθ hp, neg_sub]
  exact hpow ▸ eLorentzNorm_rpow_neg_inv_Ioi (exp_ne_zero_of_inv_eq hp) (exp_ne_top_of_inv_eq hθ hp)

/-- *Sharpness of $`\theta^{-1}`:* on $`(0, \infty)` with Lebesgue measure, any element {lean}`v` of
$`L^1 + L^{\infty}` representing $`t \mapsto t^{\theta - 1}` ($`0 < \theta < 1`) has
$`(L^1, L^{\infty})_{\theta, \infty}` norm equal to $`\theta^{-1}`, whereas
$`\|t \mapsto t^{\theta - 1}\|_{p, \infty} = 1` ($`1 / p = 1 - \theta`). -/
theorem kMethodENorm_lebesgue_one_top_rpow_sub_one (hθ : θ ∈ Ioo 0 1)
    {v : (lebesgue ℝ ℝ (volume.restrict (Ioi 0)) 1 ∞).SumSpace}
    (hv : ⇑(L1AddLinfty.toAEEqFun ℝ
      ((lebesgue ℝ ℝ (volume.restrict (Ioi 0)) 1 ∞).sumSpaceEmbed v)) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ t ^ (θ - 1)) :
    (lebesgue ℝ ℝ (volume.restrict (Ioi 0)) 1 ∞).kMethodENorm θ ∞ v = ENNReal.ofReal θ⁻¹ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hlor := eLorentzNorm_rpow_sub_one_Ioi (p := (ENNReal.ofReal (1 - θ))⁻¹) hθ (inv_inv _)
  refine le_antisymm
    ((kMethodENorm_lebesgue_one_top_le_eLorentzNorm hθ (inv_inv _) le_top hv).trans_eq
      (by rw [hlor, mul_one])) ?_
  have hμ : (multHaar : Measure ℝ) ≠ 0 := fun h ↦ by simpa [h] using multHaar_Icc_one_exp_one
  -- Express `ENNReal.ofReal θ⁻¹` as a constant `L^∞(dt / t)` seminorm so `eLpNorm_mono_eNorm_ae`
  -- compares the `ℝ≥0∞`-valued constant with the `ℝ`-valued `K`-functional integrand across `‖·‖ₑ`.
  have hconst : eLpNorm (fun _ : ℝ ↦ ENNReal.ofReal θ⁻¹) ∞ multHaar = ENNReal.ofReal θ⁻¹ := by
    simp [eLpNorm_const _ ENNReal.top_ne_zero hμ]
  rw [kMethodENorm_def, ← hconst]
  refine eLpNorm_mono_eNorm_ae aestronglyMeasurable_const (ae_pos_multHaar.mono fun t ht ↦ ?_)
  have hint : ν.integratedDecreasingRearrangement (fun x : ℝ ↦ ‖x ^ (θ - 1)‖ₑ) t =
      ENNReal.ofReal (t ^ θ / θ) := by
    rw [Measure.integratedDecreasingRearrangement_apply, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [Measure.decreasingRearrangement_eNorm_rpow_Ioi (sub_nonpos.mpr hθ.2.le) hs.1],
      lintegral_ofReal_rpow_Ioo (by linarith [hθ.1]) ht.le, sub_add_cancel]
  simp only [eNorm_eq_self]
  calc ENNReal.ofReal θ⁻¹
      = ENNReal.ofReal (t ^ (-θ)) * ENNReal.ofReal (t ^ θ / θ) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), Real.rpow_neg ht.le]
        congr 1; have := (Real.rpow_pos_of_pos ht θ).ne'; field_simp
    _ ≤ ENNReal.ofReal (t ^ (-θ)) * ENNReal.ofReal ((lebesgue ℝ ℝ ν 1 ∞).kFunctional t v) :=
        hint ▸ mul_le_mul_right
          (integratedDecreasingRearrangement_le_ofReal_kFunctional_lebesgue_one_top hv ht.le) _
    _ = ‖t ^ (-θ) * (lebesgue ℝ ℝ ν 1 ∞).kFunctional t v‖ₑ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
          Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le))]

/-- On $`(0, \infty)`, $`t \mapsto t^{\theta - 1}` ($`0 < \theta < 1`, $`1 / p = 1 - \theta`)
represents an element of $`(L^1, L^{\infty})_{\theta, \infty}` that attains the upper bound
$`\|v\|_{\theta, \infty} = \theta^{-1} \|f\|_{p, \infty}` with nonzero norm. -/
theorem exists_kMethod_lebesgue_one_top_rpow_sub_one (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ)) :
    ∃ v ∈ (lebesgue ℝ ℝ (volume.restrict (Ioi 0)) 1 ∞).kMethod θ ∞,
      (⇑(L1AddLinfty.toAEEqFun ℝ ((lebesgue ℝ ℝ (volume.restrict (Ioi 0)) 1 ∞).sumSpaceEmbed v))
        =ᵐ[volume.restrict (Ioi 0)] fun t : ℝ ↦ t ^ (θ - 1)) ∧
      eLorentzNorm (fun t : ℝ ↦ t ^ (θ - 1)) p ∞ (volume.restrict (Ioi 0)) = 1 ∧
      (lebesgue ℝ ℝ (volume.restrict (Ioi 0)) 1 ∞).kMethodENorm θ ∞ v = ENNReal.ofReal θ⁻¹ := by
  have hlor := eLorentzNorm_rpow_sub_one_Ioi hθ hp
  obtain ⟨v, hv, hvf⟩ := (exists_mem_kMethod_lebesgue_one_top_iff_memLorentz (𝕜 := ℝ) (E := ℝ) hθ hp
    le_top).2 (by rw [memLorentz_iff, hlor]; exact ENNReal.one_lt_top)
  exact ⟨v, hv, hvf, hlor, kMethodENorm_lebesgue_one_top_rpow_sub_one hθ hvf⟩

end Sharpness

end CompatibleCouple

end TauCeti
