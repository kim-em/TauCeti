/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Fractional Sobolev spaces

For a measure $`\mu` on a real normed space $`E` of dimension $`d`, an order $`s` and an exponent
$`1 \le p < \infty`, the _Gagliardo–Slobodeckij energy_ of $`f : E \to X` is

$`[f]_{s,p}^p = \int\int \|f(x) - f(y)\|^p / \|x - y\|^{d + s p} \, d\mu(x) \, d\mu(y)`,

an extended nonnegative real ({forward}`TauCeti.slobodeckijEnergy`). The diagonal contributes
nothing, because the numerator vanishes there. Taking $`\mu` to be Lebesgue measure restricted to an
open set $`D \subseteq \mathbb{R}^d` gives the energy on $`D`; taking $`0 < s < 1` gives the usual
fractional seminorm.

The energy is the $`p`-th power of the $`L^p` seminorm of the difference field
$`(x, y) \mapsto f x - f y` for the measure $`\|x - y\|^{-(d + s p)} \, d\mu(x) \, d\mu(y)` on
$`E \times E` ({forward}`TauCeti.slobodeckijMeasure`). This turns the fractional Sobolev space into
a closed graph: {forward}`TauCeti.FractionalSobolev` 𝕜 X μ s p consists of the pairs $`(f, g)` in
the $`\mathcal{l}^1` product of $`L^p(\mu; X)` and $`L^p` of that measure with $`g` the difference
field of $`f`. Its norm is $`\|f\|_p + [f]_{s,p}`; for complete $`X` it is complete, as a closed
subspace of a complete space; and its projection to $`L^p(\mu; X)` is injective with range the
classes of finite energy. The closed-graph construction follows
{name (scope := "TauCeti.Analysis.Sobolev.GraphStep.Basic")}`TauCeti.WeakDerivStep` (in
{module -checked}`TauCeti.Analysis.Sobolev.GraphStep.Basic`), which adjoins a weak derivative to a
space of $`L^p` fields as the closed graph of that derivative. These spaces are the fractional
Sobolev spaces $`W^{s,p}` whose real interpolation description is compared with the $`K`-method in
the theory of Banach-valued function spaces.

## Main definitions

* {forward}`TauCeti.slobodeckijEnergy` μ s p f: the energy $`[f]_{s,p}^p`, as a product-measure
  integral.
* {forward}`TauCeti.slobodeckijMeasure` μ s p: the measure
  $`\|x - y\|^{-(d + s p)} \, d(\mu \otimes \mu)` on $`E \times E`.
* {forward}`TauCeti.slobodeckijGraph` 𝕜 X μ s p: the closed graph of the difference field.
* {forward}`TauCeti.FractionalSobolev` 𝕜 X μ s p: the fractional Sobolev space, with its injective
  continuous linear map {forward}`TauCeti.FractionalSobolev.toLp` to $`L^p(\mu; X)` and the
  constructor {forward}`TauCeti.FractionalSobolev.mk` from a class of finite energy.

## Main statements

* {forward}`TauCeti.slobodeckijEnergy_congr_ae`: the energy depends only on the a.e. class of $`f`.
* {forward}`TauCeti.slobodeckijEnergy_mono_measure`: the energy is monotone in the measure.
* {forward}`TauCeti.slobodeckijEnergy_eq_of_toReal_eq_zero`: for $`p = 0` and $`p = \infty` the
  energy does not depend on the function.
* {forward}`TauCeti.slobodeckijEnergy_eq_zero_of_subsingleton`: in dimension zero the energy
  vanishes.
* {forward}`TauCeti.slobodeckijEnergy_eq_lintegral_lintegral`: the energy as an iterated integral.
* {forward}`TauCeti.slobodeckijEnergy_eq_lintegral_eLpNorm_rpow`: for a translation-invariant
  measure, the energy is $`\int \|f(\cdot + h) - f\|_p^p / \|h\|^{d + s p} \, dh`.
* {forward}`TauCeti.slobodeckijEnergy_add_rpow_le`: Minkowski's inequality for the seminorm
  $`[f]_{s,p}`.
* {forward}`TauCeti.FractionalSobolev.mem_range_toLp_iff`: the image of the fractional Sobolev space
  in $`L^p(\mu; X)` consists of the classes of finite energy.
* {forward}`TauCeti.FractionalSobolev.norm_eq`: the norm is $`\|f\|_p + [f]_{s,p}`, so the inclusion
  in $`L^p` does not increase norms ({forward}`TauCeti.FractionalSobolev.norm_toLp_le`).
* The instance {name}`CompleteSpace` ({forward}`TauCeti.FractionalSobolev` 𝕜 X μ s p) for complete
  $`X`.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. *136* (2012), 521–573, §2 (the definition of $`W^{s,p}`).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Springer, 2016, §2.5.d (the Banach-valued fractional Sobolev spaces).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Filter Topology Module
open scoped ENNReal

section Definitions

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup X]

/-- The Gagliardo–Slobodeckij energy
$`\int\int \|f(x) - f(y)\|^p / \|x - y\|^{d + s p} \, d\mu(x) \, d\mu(y)` of $`f : E \to X`, where
$`d` is the dimension of {lean}`E`. It is the {lean}`p`-th power of the fractional seminorm
$`[f]_{s,p}`, and is meaningful for finite {lean}`p`. The diagonal contributes nothing, because the
numerator vanishes there. -/
def slobodeckijEnergy (μ : Measure E) (s : ℝ) (p : ℝ≥0∞) (f : E → X) : ℝ≥0∞ :=
  ∫⁻ z, ‖f z.1 - f z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal)
    ∂μ.prod μ

/-- The measure $`\|x - y\|^{-(d + s p)} \, d\mu(x) \, d\mu(y)` on $`E \times E`, where $`d` is the
dimension of {lean}`E`. The Gagliardo–Slobodeckij energy of $`f` is the integral of
$`\|f(x) - f(y)\|^p` against it. -/
def slobodeckijMeasure (μ : Measure E) (s : ℝ) (p : ℝ≥0∞) : Measure (E × E) :=
  (μ.prod μ).withDensity fun z => (‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹

/-- The defining product-measure integral of the Gagliardo–Slobodeckij energy. -/
theorem slobodeckijEnergy_def (μ : Measure E) (s : ℝ) (p : ℝ≥0∞) (f : E → X) :
    slobodeckijEnergy μ s p f =
      ∫⁻ z, ‖f z.1 - f z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal)
        ∂μ.prod μ :=
  (rfl)

/-- The Gagliardo measure is $`\mu \otimes \mu` with density $`\|x - y\|^{-(d + s p)}`. -/
theorem slobodeckijMeasure_def (μ : Measure E) (s : ℝ) (p : ℝ≥0∞) :
    slobodeckijMeasure μ s p =
      (μ.prod μ).withDensity fun z => (‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹ :=
  (rfl)

end Definitions

section Energy

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup X] {μ : Measure E} {s : ℝ} {p : ℝ≥0∞} {f g : E → X}

/-- A {lean}`μ`-a.e. property holds at both coordinates for a.e. point of the Gagliardo measure. -/
theorem ae_slobodeckijMeasure_fst_and_snd {P : E → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂slobodeckijMeasure μ s p, P z.1 ∧ P z.2 :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_prod_fst_and_snd h h)

/-- The Gagliardo–Slobodeckij energy is monotone in the measure. -/
theorem slobodeckijEnergy_mono_measure {ν : Measure E} [SFinite ν] (h : μ ≤ ν)
    (s : ℝ) (p : ℝ≥0∞) (f : E → X) :
    slobodeckijEnergy μ s p f ≤ slobodeckijEnergy ν s p f := by
  rw [slobodeckijEnergy_def, slobodeckijEnergy_def]
  exact lintegral_mono' (Measure.prod_mono h h) le_rfl

/-- For $`p = 0` and $`p = \infty` the exponent {lean}`p.toReal` is $`0`, and the energy does not
depend on the function. -/
theorem slobodeckijEnergy_eq_of_toReal_eq_zero (hp : p.toReal = 0) :
    slobodeckijEnergy μ s p f = slobodeckijEnergy μ s p g := by
  simp only [slobodeckijEnergy_def, hp, ENNReal.rpow_zero]

/-- The energy depends only on the a.e. class of the function. -/
theorem slobodeckijEnergy_congr_ae (h : f =ᵐ[μ] g) :
    slobodeckijEnergy μ s p f = slobodeckijEnergy μ s p g := by
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_prod_fst_and_snd h h] with z hz
  rw [hz.1, hz.2]

/-- The difference field of an a.e. strongly measurable function is a.e. strongly measurable for
the Gagliardo measure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.slobodeckijMeasure_sub
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z : E × E => f z.1 - f z.2) (slobodeckijMeasure μ s p) :=
  (hf.comp_fst.sub hf.comp_snd).mono_ac (withDensity_absolutelyContinuous _ _)

/-- In dimension zero every difference $`f(x) - f(y)` vanishes, and so does the energy. -/
theorem slobodeckijEnergy_eq_zero_of_subsingleton [Subsingleton E] (hp : 0 < p.toReal) :
    slobodeckijEnergy μ s p f = 0 := by
  rw [slobodeckijEnergy_def]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun z ↦ ?_)
  simp [Subsingleton.elim z.1 z.2, ENNReal.zero_rpow_of_pos hp]

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

private theorem aemeasurable_kernel :
    AEMeasurable (fun z : E × E => (‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal))⁻¹)
      (μ.prod μ) := by
  fun_prop

/-- The energy is the {lean}`p`-th power of the $`L^p` seminorm of the difference field
$`(x, y) \mapsto f x - f y` for the Gagliardo measure. -/
theorem slobodeckijEnergy_eq_eLpNorm_rpow (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f =
      eLpNorm (fun z : E × E => f z.1 - f z.2) p (slobodeckijMeasure μ s p) ^ p.toReal := by
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hf.slobodeckijMeasure_sub,
    slobodeckijMeasure, lintegral_withDensity_eq_lintegral_mul₀
      (g := fun z : E × E => ‖f z.1 - f z.2‖ₑ ^ p.toReal) aemeasurable_kernel
      ((hf.comp_fst.sub hf.comp_snd).eNorm.pow_const _), slobodeckijEnergy]
  simp only [Pi.mul_apply, div_eq_mul_inv, mul_comm]

/-- The energy is finite exactly when the difference field is {lean}`p`-integrable for the Gagliardo
measure. -/
theorem slobodeckijEnergy_lt_top_iff_memLp (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f < ∞ ↔
      MemLp (fun z : E × E => f z.1 - f z.2) p (slobodeckijMeasure μ s p) := by
  rw [slobodeckijEnergy_eq_eLpNorm_rpow hp0 hp hf,
    ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp0 hp), memLp_iff_eLpNorm_of_ne_zero hp0]

/-- The energy as an iterated integral
$`\int \left(\int \|f(x) - f(y)\|^p / \|x - y\|^{d + s p} \, d\mu(y)\right) d\mu(x)`. -/
theorem slobodeckijEnergy_eq_lintegral_lintegral [SFinite μ] (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f =
      ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal)
        ∂μ ∂μ :=
  lintegral_prod _ ((hf.comp_fst.sub hf.comp_snd).eNorm.pow_const _ |>.mul aemeasurable_kernel)

omit [OpensMeasurableSpace E] in
/-- For a translation-invariant measure, the energy is the integral over the increments $`h` of
$`\|f(\cdot + h) - f\|_p^p / \|h\|^{d + s p}`. -/
theorem slobodeckijEnergy_eq_lintegral_eLpNorm_rpow [BorelSpace E] [SFinite μ]
    [μ.IsAddLeftInvariant] (hp0 : p ≠ 0) (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    slobodeckijEnergy μ s p f =
      ∫⁻ h, eLpNorm (fun x => f (x + h) - f x) p μ ^ p.toReal /
        ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * p.toReal) ∂μ := by
  set σ : ℝ := (finrank ℝ E : ℝ) + s * p.toReal
  set F : E × E → ℝ≥0∞ := fun z => ‖f z.1 - f z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ σ
  have hF : AEMeasurable F (μ.prod μ) :=
    (hf.comp_fst.sub hf.comp_snd).eNorm.pow_const _ |>.mul aemeasurable_kernel
  have hS := measurePreserving_prod_add μ μ
  -- Substitute `y = x + h` by the measure-preserving shear `(x, h) ↦ (x, x + h)`.
  have hshear : slobodeckijEnergy μ s p f = ∫⁻ z, F (z.1, z.1 + z.2) ∂μ.prod μ := by
    rw [slobodeckijEnergy, ← hS.lintegral_comp_emb
      (MeasurableEquiv.shearAddRight E).measurableEmbedding F]
  have hG : AEMeasurable (fun z : E × E => F (z.1, z.1 + z.2)) (μ.prod μ) :=
    hF.comp_quasiMeasurePreserving hS.quasiMeasurePreserving
  rw [hshear, lintegral_prod_symm _ hG]
  refine lintegral_congr fun h => ?_
  have hfh : AEStronglyMeasurable (fun x => f (x + h) - f x) μ := by
    have : AEStronglyMeasurable (fun x => f (h + x)) μ :=
      hf.comp_quasiMeasurePreserving (measurePreserving_add_left μ h).quasiMeasurePreserving
    simp_rw [add_comm _ h]
    exact this.sub hf
  have hF' (x : E) : F (x, x + h) = ‖f (x + h) - f x‖ₑ ^ p.toReal * (‖h‖ₑ ^ σ)⁻¹ := by
    simp only [F, div_eq_mul_inv, sub_add_cancel_left, eNorm_neg, eNorm_sub_rev (f x)]
  simp only [hF']
  rw [lintegral_mul_const'' _ (hfh.eNorm.pow_const _),
    lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hfh, div_eq_mul_inv]

/-- *Minkowski's inequality* for the Gagliardo–Slobodeckij energy: for $`1 \le p < \infty` the
fractional seminorm $`[f]_{s,p} = ([f]_{s,p}^p)^{1 / p}` is subadditive on a.e. strongly measurable
functions. For $`p = \infty` the exponent {lean}`1 / p.toReal` is $`0` and the inequality reads
$`1 \le 1 + 1`. -/
theorem slobodeckijEnergy_add_rpow_le (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    slobodeckijEnergy μ s p (f + g) ^ (1 / p.toReal) ≤
      slobodeckijEnergy μ s p f ^ (1 / p.toReal) + slobodeckijEnergy μ s p g ^ (1 / p.toReal) := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero]
    exact le_add_self
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp').ne'
  simp only [slobodeckijEnergy_eq_eLpNorm_rpow hp0 hp' (hf.add hg),
    slobodeckijEnergy_eq_eLpNorm_rpow hp0 hp' hf, slobodeckijEnergy_eq_eLpNorm_rpow hp0 hp' hg,
    one_div, ENNReal.rpow_rpow_inv hpr]
  -- The difference field of `f + g` is the sum of the difference fields of `f` and `g`.
  have h : (fun z : E × E => (f + g) z.1 - (f + g) z.2) =
      (fun z => f z.1 - f z.2) + fun z => g z.1 - g z.2 := by
    funext z
    simp only [Pi.add_apply, add_sub_add_comm]
  rw [h]
  exact eLpNorm_add_le hp

end Energy

section Space

variable {𝕜 E X : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {μ : Measure E} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (𝕜 X μ s p) in
/-- The ambient space of the fractional Sobolev graph: the $`\mathcal{l}^1` product of
$`L^p(\mu; X)` and $`L^p` of the Gagliardo measure. -/
abbrev SlobodeckijGraphLp :=
  WithLp 1 (Lp X p μ × Lp X p (slobodeckijMeasure μ s p))

/-- Membership in the fractional Sobolev graph: the second component is the difference field of
the first. -/
private def slobodeckijGraphCarrier : Set (SlobodeckijGraphLp X μ s p) :=
  {u | (u.snd : E × E → X) =ᵐ[slobodeckijMeasure μ s p] fun z => (u.fst : E → X) z.1 - u.fst z.2}

private theorem isClosed_slobodeckijGraphCarrier :
    IsClosed (slobodeckijGraphCarrier (X := X) (μ := μ) (s := s) (p := p)) := by
  refine IsSeqClosed.isClosed fun u v hu hv => ?_
  have h₁ : Tendsto (fun n => (u n).fst) atTop (𝓝 v.fst) :=
    (WithLp.continuous_fst 1 _ _).continuousAt.tendsto.comp hv
  have h₂ : Tendsto (fun n => (u n).snd) atTop (𝓝 v.snd) :=
    (WithLp.continuous_snd 1 _ _).continuousAt.tendsto.comp hv
  -- Pass to a subsequence along which the first components converge `μ`-a.e., then to a further
  -- one along which the second components converge a.e. for the Gagliardo measure.
  obtain ⟨ns, hns, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h₂.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [ae_slobodeckijMeasure_fst_and_snd (s := s) (p := p) hae₁, hae₂,
    ae_all_iff.2 fun n => hu (ns (ms n))] with z hz₁ hz₂ hz₃
  refine tendsto_nhds_unique hz₂ ?_
  simp only [Function.comp_apply, hz₃]
  exact (hz₁.1.comp hms.tendsto_atTop).sub (hz₁.2.comp hms.tendsto_atTop)

variable (𝕜 X μ s p) in
/-- The closed graph of the difference field: the pairs $`(f, g)` with $`f \in L^p(\mu; X)` and $`g`
equal to $`(x, y) \mapsto f x - f y` almost everywhere for the Gagliardo measure. -/
def slobodeckijGraph : ClosedSubmodule 𝕜 (SlobodeckijGraphLp X μ s p) where
  carrier := slobodeckijGraphCarrier
  zero_mem' := by
    simp only [slobodeckijGraphCarrier, Set.mem_ofPred_eq, WithLp.zero_fst, WithLp.zero_snd]
    filter_upwards [Lp.coeFn_zero X p (slobodeckijMeasure μ s p),
      ae_slobodeckijMeasure_fst_and_snd (s := s) (p := p) (Lp.coeFn_zero X p μ)] with z h₁ h₂
    rw [h₁, h₂.1, h₂.2, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, sub_zero]
  add_mem' {u v} hu hv := by
    simp only [slobodeckijGraphCarrier, Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd] at *
    filter_upwards [Lp.coeFn_add u.snd v.snd, hu, hv,
      ae_slobodeckijMeasure_fst_and_snd (s := s) (p := p) (Lp.coeFn_add u.fst v.fst)]
      with z h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, h₃, h₄.1, h₄.2, Pi.add_apply, Pi.add_apply]
    abel
  smul_mem' c u hu := by
    simp only [slobodeckijGraphCarrier, Set.mem_ofPred_eq, WithLp.smul_fst, WithLp.smul_snd] at *
    filter_upwards [Lp.coeFn_smul c u.snd, hu,
      ae_slobodeckijMeasure_fst_and_snd (s := s) (p := p) (Lp.coeFn_smul c u.fst)]
      with z h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, h₃.1, h₃.2, Pi.smul_apply, Pi.smul_apply, smul_sub]
  isClosed' := isClosed_slobodeckijGraphCarrier

/-- A pair lies in the fractional Sobolev graph exactly when its second component is a.e. the
difference field of its first. -/
theorem mem_slobodeckijGraph_iff {u : SlobodeckijGraphLp X μ s p} :
    u ∈ slobodeckijGraph 𝕜 X μ s p ↔
      (u.snd : E × E → X) =ᵐ[slobodeckijMeasure μ s p]
        fun z => (u.fst : E → X) z.1 - u.fst z.2 :=
  Iff.rfl

variable (𝕜 X μ s p) in
/-- The fractional Sobolev space $`W^{s,p}(\mu; X)`: the classes $`f \in L^p(\mu; X)` with finite
Gagliardo–Slobodeckij energy, realized as the closed graph of their difference fields and normed by
$`\|f\|_p + [f]_{s,p}` ({forward}`TauCeti.FractionalSobolev.norm_eq`). It is meaningful for finite
{lean}`p`. -/
abbrev FractionalSobolev :=
  (slobodeckijGraph 𝕜 X μ s p).toSubmodule

namespace FractionalSobolev

/-- The fractional Sobolev space is complete for complete {lean}`X`, as a closed subspace of a
complete space. -/
instance [CompleteSpace X] : CompleteSpace (FractionalSobolev 𝕜 X μ s p) :=
  (slobodeckijGraph 𝕜 X μ s p).isClosed.completeSpace_coe

variable (𝕜 X μ s p) in
/-- The inclusion of the fractional Sobolev space in $`L^p(\mu; X)`. -/
def toLp : FractionalSobolev 𝕜 X μ s p →L[𝕜] Lp X p μ :=
  (WithLp.fstL 1 𝕜 _ _).comp (slobodeckijGraph 𝕜 X μ s p).toSubmodule.subtypeL

/-- The inclusion in $`L^p(\mu; X)` is the first component of the graph. -/
theorem toLp_apply (u : FractionalSobolev 𝕜 X μ s p) :
    toLp 𝕜 X μ s p u = (u : SlobodeckijGraphLp X μ s p).fst :=
  (rfl)

/-- The inclusion in $`L^p(\mu; X)` does not increase norms: $`\|f\|_p \le \|f\|_p + [f]_{s,p}`. -/
theorem norm_toLp_le (u : FractionalSobolev 𝕜 X μ s p) : ‖toLp 𝕜 X μ s p u‖ ≤ ‖u‖ := by
  rw [toLp_apply, ← Submodule.norm_coe]
  exact WithLp.norm_fst_le _ _

/-- The second component of an element is the difference field of its $`L^p` class. -/
theorem snd_ae_eq (u : FractionalSobolev 𝕜 X μ s p) :
    ((u : SlobodeckijGraphLp X μ s p).snd : E × E → X) =ᵐ[slobodeckijMeasure μ s p]
      fun z => (toLp 𝕜 X μ s p u : E → X) z.1 - toLp 𝕜 X μ s p u z.2 := by
  simpa only [toLp_apply] using mem_slobodeckijGraph_iff.1 u.property

/-- An element of the fractional Sobolev space is determined by its $`L^p` class. -/
theorem toLp_injective : Function.Injective (toLp 𝕜 X μ s p) := by
  intro u v h
  have h' : (u : SlobodeckijGraphLp X μ s p).fst = (v : SlobodeckijGraphLp X μ s p).fst := by
    simpa only [toLp_apply] using h
  have hsnd : (u : SlobodeckijGraphLp X μ s p).snd = (v : SlobodeckijGraphLp X μ s p).snd := by
    refine Lp.ext ?_
    filter_upwards [snd_ae_eq u, snd_ae_eq v] with z hu hv
    rw [hu, hv, toLp_apply, toLp_apply, h']
  exact Subtype.ext ((WithLp.ext_iff 1).2 (Prod.ext h' hsnd))

@[ext]
theorem ext {u v : FractionalSobolev 𝕜 X μ s p} (h : toLp 𝕜 X μ s p u = toLp 𝕜 X μ s p v) :
    u = v :=
  toLp_injective h

/-- The element of the fractional Sobolev space given by a class of finite energy. -/
def mk [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) (f : Lp X p μ) (hf : slobodeckijEnergy μ s p f < ∞) :
    FractionalSobolev 𝕜 X μ s p :=
  let hD := (slobodeckijEnergy_lt_top_iff_memLp (zero_lt_one.trans_le Fact.out).ne' hp
    (Lp.aestronglyMeasurable f)).1 hf
  ⟨WithLp.toLp 1 (f, hD.toLp _), hD.coeFn_toLp⟩

@[simp]
theorem toLp_mk [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) (f : Lp X p μ) (hf : slobodeckijEnergy μ s p f < ∞) :
    toLp 𝕜 X μ s p (mk hp f hf) = f :=
  (rfl)

/-- The energy of the $`L^p` class of an element is the {lean}`p`-th power of the norm of its second
component. -/
theorem slobodeckijEnergy_toLp [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) (u : FractionalSobolev 𝕜 X μ s p) :
    slobodeckijEnergy μ s p (toLp 𝕜 X μ s p u) =
      ‖(u : SlobodeckijGraphLp X μ s p).snd‖ₑ ^ p.toReal := by
  rw [slobodeckijEnergy_eq_eLpNorm_rpow (zero_lt_one.trans_le Fact.out).ne' hp
    (Lp.aestronglyMeasurable _), Lp.eNorm_def, eLpNorm_congr_ae (snd_ae_eq u)]

/-- The image of the fractional Sobolev space in $`L^p(\mu; X)` is the subspace of classes of finite
Gagliardo–Slobodeckij energy. -/
theorem mem_range_toLp_iff [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) {f : Lp X p μ} :
    f ∈ LinearMap.range (toLp 𝕜 X μ s p).toLinearMap ↔ slobodeckijEnergy μ s p f < ∞ := by
  refine ⟨?_, fun hf => ⟨mk hp f hf, toLp_mk hp f hf⟩⟩
  rintro ⟨u, rfl⟩
  rw [ContinuousLinearMap.coe_coe, slobodeckijEnergy_toLp hp]
  exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg eNorm_ne_top

/-- The norm of the fractional Sobolev space is $`\|f\|_p + [f]_{s,p}`, where $`[f]_{s,p}` is the
{lean}`p`-th root of the energy. -/
theorem norm_eq [OpensMeasurableSpace E] [SecondCountableTopology E]
    (hp : p ≠ ∞) (u : FractionalSobolev 𝕜 X μ s p) :
    ‖u‖ = ‖toLp 𝕜 X μ s p u‖ +
      (slobodeckijEnergy μ s p (toLp 𝕜 X μ s p u) ^ (1 / p.toReal)).toReal := by
  have hp' : p.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp).ne'
  rw [slobodeckijEnergy_toLp hp, ← ENNReal.rpow_mul, mul_one_div_cancel hp', ENNReal.rpow_one,
    toReal_eNorm, ← Submodule.norm_coe, WithLp.prod_norm_eq_of_L1, toLp_apply]

end FractionalSobolev

end Space

end TauCeti
