/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.Lebesgue
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.LiftSimpleFunc
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex interpolation of Lebesgue spaces: $`L^p \subseteq [L^{p_0}, L^{p_1}]_{\theta}`

For $`1 \le p_0, p_1 \le \infty`, $`0 \le \theta \le 1` and the interpolated exponent
$`1 / p = (1 - \theta) / p_0 + \theta / p_1` with $`p < \infty`, every $`f \in L^p(\mu; E)` lies in
the complex interpolation space $`[L^{p_0}, L^{p_1}]_{\theta}` of the Lebesgue couple, with
$`\|f\|_{[L^{p_0}, L^{p_1}]_{\theta}} \le \|f\|_{L^p}`. This is one of the two inclusions of the
identity $`[L^{p_0}, L^{p_1}]_{\theta} = L^p` (Bergh–Löfström, Theorem 5.1.1), the base case of the
complex interpolation of Bessel-potential spaces
$`[H^{s_0,p_0}, H^{s_1,p_1}]_{\theta} = H^{s_{\theta},p_{\theta}}`.

The coefficients $`E` are an arbitrary complex Banach space.

## Main declarations

* {forward}`TauCeti.CompatibleCouple.lpToLebesgueComplexMethod`: the inclusion
  $`L^p \to [L^{p_0}, L^{p_1}]_{\theta}`, a continuous linear map of norm at most one
  ({forward}`TauCeti.CompatibleCouple.norm_lpToLebesgueComplexMethod_le`). It lies over the
  embedding $`L^p \to L^1 + L^{\infty}`
  ({forward}`TauCeti.CompatibleCouple.sumSpaceEmbed_toSum_lpToLebesgueComplexMethod`), and over
  {name}`TauCeti.CompatibleCouple.lpToLebesgueSum` when $`p_0 \le p \le p_1`.
* {forward}`TauCeti.CompatibleCouple.exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le`: the inclusion
  with its norm bound as an existence statement, which also covers $`p = p_0 = p_1 = \infty`, and
  its $`0 < \theta < 1` form {name}`TauCeti.CompatibleCouple`, valid for every $`p`.

## The argument

For a simple function $`f` with finite-measure support, put $`s = (1/p_1 - 1/p_0) p` and
$`f_z = \|f\|^{(z - \theta) s} f`. Then $`f_{\theta} = f`, and pointwise
$`\|f_z\| = \|f\|^{1 + (re z - \theta) s}`, where the exponent is $`p / p_0` on the line
$`\operatorname{re} z = 0` and $`p / p_1` on the line $`\operatorname{re} z = 1`. Hence
$`\|f_{i t}\|_{p_0} \le \|f\|_p^{p / p_0}` and $`\|f_{1 + i t}\|_{p_1} \le \|f\|_p^{p / p_1}`, and
the geometric mean of these bounds with weights $`1 - \theta`, $`\theta` is $`\|f\|_p`. Since $`f`
takes finitely many values, $`f_z` is a finite sum of entire functions of $`z` times fixed elements
of $`L^{p_0} \cap L^{p_1}`. We let $`\lambda \mapsto \lambda f_z` be a bounded analytic family of
operators from the trivial couple $`(\mathbb{C}, \mathbb{C})` to the Lebesgue couple, and Stein's
interpolation theorem
({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_analyticFamilyMap_le`) applied to
$`1 \in [\mathbb{C}, \mathbb{C}]_{\theta}` bounds $`\|f\|_{\theta}` by $`\|f\|_p`. Simple functions
are dense in $`L^p` for $`p < \infty`, so the inclusion extends by continuity
({name}`ContinuousLinearMap.liftOfSimpleFunc`).

## References

* A.-P. Calderón, _Intermediate spaces and interpolation, the complex method_, Studia Math. 24
  (1964), 113–190.
* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §5.1 (Theorem 5.1.1).
-/

public noncomputable section

open MeasureTheory Complex Complex.HadamardThreeLines Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

open Complex.HadamardThreeLines

/-! ### The analytic family $`\|v\|^{(z - \theta) s} v` -/

section Family

variable {E : Type*} [NormedAddCommGroup E] {θ s : ℝ}

/-- The scalar $`\|v\|^{(z - \theta) s}`, written as an exponential so that it is entire in
{lean}`z` for every {lean}`v`. -/
private def coeff (θ s : ℝ) (v : E) (z : ℂ) : ℂ :=
  exp ((z - θ) * ((s * Real.log ‖v‖ : ℝ) : ℂ))

private theorem coeff_self (v : E) : coeff θ s v θ = 1 := by
  simp [coeff]

private theorem differentiable_coeff (v : E) : Differentiable ℂ (coeff θ s v) := by
  unfold coeff
  fun_prop

private theorem norm_coeff (v : E) (z : ℂ) :
    ‖coeff θ s v z‖ = Real.exp ((z.re - θ) * (s * Real.log ‖v‖)) := by
  simp [coeff, norm_exp]

/-- On the closed strip, $`\|v\|^{(z - \theta) s}` is bounded uniformly in {lean}`z`. -/
private theorem norm_coeff_le (hθ : θ ∈ Icc (0 : ℝ) 1) (v : E) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : ‖coeff θ s v z‖ ≤ Real.exp |s * Real.log ‖v‖| := by
  rw [coeff]
  exact norm_exp_sub_mul_le hθ _ hz

variable [NormedSpace ℂ E]

/-- The member $`\|v\|^{(z - \theta) s} v` of the analytic family through {lean}`v`. -/
private def famSMul (θ s : ℝ) (z : ℂ) (v : E) : E :=
  coeff θ s v z • v

private theorem famSMul_self (v : E) : famSMul θ s θ v = v := by
  simp [famSMul, coeff_self]

private theorem famSMul_zero (z : ℂ) : famSMul θ s z (0 : E) = 0 := by
  simp [famSMul]

/-- The pointwise size of the analytic family:
$`\|\|v\|^{(z - \theta) s} v\| \le \|v\|^{1 + (re z - \theta) s}`, with equality for $`v \ne 0`. -/
private theorem norm_famSMul_le (z : ℂ) (v : E) :
    ‖famSMul θ s z v‖ ≤ ‖v‖ ^ (1 + (z.re - θ) * s) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa [famSMul_zero] using Real.rpow_nonneg le_rfl _
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine le_of_eq ?_
    simp only [famSMul, norm_smul, norm_coeff, Real.rpow_add hpos, Real.rpow_def_of_pos hpos,
      mul_one, Real.exp_log hpos]
    ring_nf

end Family

/-! ### Bounded analytic families out of the trivial couple -/

section SumFamily

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁]
  [NormedSpace ℂ X₁] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  [T1Space V] (C : CompatibleCouple ℂ X₀ X₁ V) {ι : Type*} (S : Finset ι) (φ : ι → ℂ → ℂ)
  (x : ι → C.inter)

/-- The family $`\lambda \mapsto \lambda \sum_i \varphi_i(z) \cdot x_i` of operators from the
trivial couple $`(\mathbb{C}, \mathbb{C})` to {lean}`C`. -/
private def sumFamily (z : ℂ) : (refl ℂ ℂ).SumSpace →L[ℂ] C.SumSpace :=
  (refl ℂ ℂ).sumSpaceEmbed.smulRight (∑ i ∈ S, φ i z • C.fstToSum (C.interFst (x i)))

omit [T1Space V] in
private theorem sumFamily_apply_fstToSum (z : ℂ) (c : ℂ) :
    sumFamily C S φ x z ((refl ℂ ℂ).fstToSum c) =
      c • ∑ i ∈ S, φ i z • C.fstToSum (C.interFst (x i)) := by
  simp [sumFamily, sumSpaceEmbed_fstToSum]

omit [T1Space V] in
/-- If the coefficients $`\varphi i` are entire and bounded on the closed strip, {name}`sumFamily`
is a bounded analytic family, with boundary operators
$`\lambda \mapsto \lambda \sum_i \varphi_i(i t) \cdot x_i` into {lean}`X₀` and
$`\lambda \mapsto \lambda \sum_i \varphi_i(1 + i t) \cdot x_i` into {lean}`X₁`. -/
private theorem isBoundedAnalyticFamily_sumFamily (hφ : ∀ i, Differentiable ℂ (φ i))
    (hb : ∀ i, ∃ K, ∀ z ∈ verticalClosedStrip 0 1, ‖φ i z‖ ≤ K) :
    IsBoundedAnalyticFamily (sumFamily C S φ x)
      (fun t => ContinuousLinearMap.toSpanSingleton ℂ
        (∑ i ∈ S, φ i (t * I) • C.interFst (x i)))
      (fun t => ContinuousLinearMap.toSpanSingleton ℂ
        (∑ i ∈ S, φ i (1 + t * I) • C.interSnd (x i))) := by
  -- the operators `λ ↦ λ x i` combined with the coefficients `φ i`
  have h := IsBoundedAnalyticFamily.sum_smul S hφ hb
    (fun i => (refl ℂ ℂ).sumSpaceEmbed.smulRight (C.fstToSum (C.interFst (x i))))
    (fun i => ContinuousLinearMap.toSpanSingleton ℂ (C.interFst (x i)))
    (fun i => ContinuousLinearMap.toSpanSingleton ℂ (C.interSnd (x i)))
    (fun i c => by simp [sumSpaceEmbed_fstToSum])
    (fun i c => by
      simp only [ContinuousLinearMap.smulRight_apply, sumSpaceEmbed_sndToSum,
        ContinuousLinearMap.toSpanSingleton_apply, map_smul, fstToSum_interFst]
      simp)
  convert h using 1 <;> funext z <;> ext <;> simp [sumFamily, Finset.smul_sum]

end SumFamily

/-! ### Simple functions -/

section SimpleFunc

variable {E : Type*} [NormedAddCommGroup E] {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- The restriction $`c 𝟙_{f = c}` of a simple function {lean}`f` to its fibre over {lean}`c`. -/
private def fiber (f : SimpleFunc α E) (c : E) : SimpleFunc α E :=
  (SimpleFunc.const α c).restrict (f ⁻¹' {c})

variable [NormedSpace ℂ E]

/-- An element of $`L^q` given as a combination of fibres of {lean}`f` agrees almost everywhere with
the analytic family through {lean}`f`. -/
private theorem coeFn_sum_coeff_smul_toLp {θ s : ℝ} (f : SimpleFunc α E) {q : ℝ≥0∞}
    (h : ∀ c, MemLp (fiber f c) q μ) (z : ℂ) :
    ⇑(∑ c ∈ f.range, coeff θ s c z • (h c).toLp (fiber f c)) =ᵐ[μ]
      fun x => famSMul θ s z (f x) :=
  Lp.coeFn_sum_smul_restrict_const f (fun c => coeff θ s c z) (fun c => (h c).toLp (fiber f c))
    fun c => (h c).coeFn_toLp

end SimpleFunc

/-! ### The inclusion $`L^p \to [L^{p_0}, L^{p_1}]_{\theta}` -/

section Inclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

/-- The fibre of a simple function $`f \in L^p`, $`p < \infty`, over {lean}`c` as an element of
$`L^{p_0} \cap L^{p_1}`. -/
private def fiberInter {f : SimpleFunc α E} (hf : MemLp f p μ) (hp_top : p ≠ ∞) (c : E) :
    (lebesgue ℂ E μ p₀ p₁).inter :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have h₀ : MemLp (fiber f c) p₀ μ :=
    SimpleFunc.memLp_restrict_const_fiber eNorm_zero hf hp0 hp_top p₀ c
  have h₁ : MemLp (fiber f c) p₁ μ :=
    SimpleFunc.memLp_restrict_const_fiber eNorm_zero hf hp0 hp_top p₁ c
  ⟨(h₀.toLp _, h₁.toLp _), mem_lebesgue_inter_iff.2 (h₀.coeFn_toLp.trans h₁.coeFn_toLp.symm)⟩

private theorem interFst_fiberInter {f : SimpleFunc α E} (hf : MemLp f p μ) (hp_top : p ≠ ∞)
    (c : E) : (lebesgue ℂ E μ p₀ p₁).interFst (fiberInter hf hp_top c) =
      (SimpleFunc.memLp_restrict_const_fiber eNorm_zero hf (zero_lt_one.trans_le Fact.out).ne'
        hp_top p₀ c).toLp (fiber f c) := by
  rw [interFst_apply]
  rfl

private theorem interSnd_fiberInter {f : SimpleFunc α E} (hf : MemLp f p μ) (hp_top : p ≠ ∞)
    (c : E) : (lebesgue ℂ E μ p₀ p₁).interSnd (fiberInter hf hp_top c) =
      (SimpleFunc.memLp_restrict_const_fiber eNorm_zero hf (zero_lt_one.trans_le Fact.out).ne'
        hp_top p₁ c).toLp (fiber f c) := by
  rw [interSnd_apply]
  rfl

omit [Fact (1 ≤ p)] in
/-- The boundary operators of the analytic family through a simple function {lean}`f`: on a line
where $`1 + (re z - \theta) s = r` and $`1 / q = r / p`, the operator $`\lambda \mapsto \lambda f_z`
into $`L^q` has norm at most $`\|f\|_p^r`. -/
private theorem norm_toSpanSingleton_sum_coeff_smul_le {θ s : ℝ} (f : SimpleFunc α E)
    (hf : MemLp f p μ) {q : ℝ≥0∞} [Fact (1 ≤ q)] (h : ∀ c, MemLp (fiber f c) q μ) {z : ℂ}
    (hr : 0 ≤ 1 + (z.re - θ) * s) (hq : q⁻¹ = ENNReal.ofReal (1 + (z.re - θ) * s) * p⁻¹)
    (c : ℂ) :
    ‖ContinuousLinearMap.toSpanSingleton ℂ
        (∑ e ∈ f.range, coeff θ s e z • (h e).toLp (fiber f e)) c‖ ≤
      (eLpNorm f p μ).toReal ^ (1 + (z.re - θ) * s) * ‖c‖ := by
  rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_sum_coeff_smul_toLp f h z), ENNReal.toReal_rpow]
  refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hr hf.eLpNorm_ne_top)
    (eLpNorm_le_eLpNorm_rpow hr (f.map (famSMul θ s z)).aestronglyMeasurable hq
      (ae_of_all _ fun x => norm_famSMul_le z (f x)))

/-- At $`z = \theta` the analytic family $`\lambda \mapsto \lambda f_z` through a simple function
{lean}`f` sends $`1` to {lean}`f`. -/
private theorem sumSpaceEmbed_sumFamily_self {s : ℝ} (f : SimpleFunc α E) (hf : MemLp f p μ)
    (hp_top : p ≠ ∞) (g : Lp E p μ) (hfg : ⇑g =ᵐ[μ] f) :
    (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (sumFamily (lebesgue ℂ E μ p₀ p₁) f.range (coeff θ s)
      (fiberInter hf hp_top) θ ((refl ℂ ℂ).fstToSum 1)) = L1AddLinfty.ofLp g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have h₀ : ∀ c, MemLp (fiber f c) p₀ μ :=
    SimpleFunc.memLp_restrict_const_fiber eNorm_zero hf hp0 hp_top p₀
  have hG : (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (sumFamily (lebesgue ℂ E μ p₀ p₁) f.range
      (coeff θ s) (fiberInter hf hp_top) θ ((refl ℂ ℂ).fstToSum 1)) =
        L1AddLinfty.ofLp (∑ c ∈ f.range, coeff θ s c θ • (h₀ c).toLp (fiber f c)) := by
    rw [sumFamily_apply_fstToSum, one_smul]
    simp only [interFst_fiberInter]
    simp [map_sum, map_smul, sumSpaceEmbed_fstToSum]
  rw [hG]
  refine L1AddLinfty.ofLp_eq_ofLp_iff.2
    ((coeFn_sum_coeff_smul_toLp f h₀ (θ : ℂ)).trans ?_)
  filter_upwards [hfg] with y hy
  rw [famSMul_self, hy]

/-- *The bound for simple functions.* A simple function $`f \in L^p` lies in
$`[L^{p_0}, L^{p_1}]_{\theta}` with norm at most $`\|f\|_p`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (f : SimpleFunc α E) (g : Lp E p μ) (hfg : ⇑g =ᵐ[μ] f) :
    ∃ v : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ,
      (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) = L1AddLinfty.ofLp g ∧
        ‖v‖ ≤ ‖g‖ := by
  have hf : MemLp f p μ := (Lp.memLp g).ae_eq hfg
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨s, hr₀, hr₁, hq₀, hq₁⟩ := exists_inv_eq_ofReal_mul_inv_of_inv_eq
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne' (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁)).ne'
    hp_top hθ hp
  -- the exponent `1 + (re z - θ) s` on the line `re z = 0`
  have hexp₀ : 1 - θ * s = 1 + (0 - θ) * s := by ring
  rw [hexp₀] at hr₀ hq₀
  -- the bounded analytic family `λ ↦ λ f_z` with `f_z = ‖f‖ ^ ((z - θ) s) f`
  have hT := isBoundedAnalyticFamily_sumFamily (lebesgue ℂ E μ p₀ p₁) f.range (coeff θ s)
    (fiberInter hf hp_top) (fun c => differentiable_coeff c)
    (fun c => ⟨_, fun z hz => norm_coeff_le hθ c hz⟩)
  set N := (eLpNorm f p μ).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hre₀ (t : ℝ) : (t * I : ℂ).re = 0 := by simp
  have hre₁ (t : ℝ) : (1 + t * I : ℂ).re = 1 := by simp
  have h₀ (t : ℝ) := norm_toSpanSingleton_sum_coeff_smul_le (z := t * I) f hf (q := p₀)
    (SimpleFunc.memLp_restrict_const_fiber eNorm_zero hf hp0 hp_top p₀)
    (by rwa [hre₀]) (by rwa [hre₀])
  have h₁ (t : ℝ) := norm_toSpanSingleton_sum_coeff_smul_le (z := 1 + t * I) f hf (q := p₁)
    (SimpleFunc.memLp_restrict_const_fiber eNorm_zero hf hp0 hp_top p₁)
    (by rwa [hre₁]) (by rwa [hre₁])
  simp only [hre₀, hre₁] at h₀ h₁
  -- Stein's theorem applied to `1 ∈ [ℂ, ℂ]_θ`
  set one : (refl ℂ ℂ).inter := ⟨(1, 1), by simp [mem_inter_iff]⟩
  refine ⟨ComplexMethodSpace.analyticFamilyMap θ hT (ComplexMethodSpace.ofInter θ one), ?_, ?_⟩
  · have hone₁ : (refl ℂ ℂ).interFst one = 1 := by rw [interFst_apply]
    rw [ComplexMethodSpace.toSum_analyticFamilyMap, ComplexMethodSpace.toSum_ofInter hθ, hone₁]
    exact sumSpaceEmbed_sumFamily_self f hf hp_top g hfg
  · refine (ComplexMethodSpace.norm_analyticFamilyMap_le hT hθ (M₀ := N ^ (1 + (0 - θ) * s))
      (M₁ := N ^ (1 + (1 - θ) * s)) (by positivity) (by positivity)
      (fun t c => by simpa only [interFst_fiberInter] using h₀ t c)
      (fun t c => by simpa only [interSnd_fiberInter] using h₁ t c) _).trans ?_
    have hone : ‖ComplexMethodSpace.ofInter θ one‖ ≤ 1 :=
      (ComplexMethodSpace.norm_ofInter_le hθ one).trans (by simp [one])
    calc (N ^ (1 + (0 - θ) * s)) ^ (1 - θ) * (N ^ (1 + (1 - θ) * s)) ^ θ *
          ‖ComplexMethodSpace.ofInter θ one‖
        ≤ (N ^ (1 + (0 - θ) * s)) ^ (1 - θ) * (N ^ (1 + (1 - θ) * s)) ^ θ * 1 :=
          mul_le_mul_of_nonneg_left hone (by positivity)
      _ = N := by
          have hexp : (1 + (0 - θ) * s) * (1 - θ) + (1 + (1 - θ) * s) * θ = 1 := by ring
          rw [mul_one, Real.rpow_rpow_mul_rpow_rpow_of_add_eq hN one_ne_zero hexp,
            Real.rpow_one]
      _ = ‖g‖ := by rw [Lp.norm_def, eLpNorm_congr_ae hfg]

/-- {name}`exists_sumSpaceEmbed_toSum_eq_and_norm_le` for the simple functions of $`L^p`. -/
private theorem exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (g : Lp.simpleFunc E p μ) :
    ∃ v : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ,
      (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum v) =
        L1AddLinfty.ofLp (g : Lp E p μ) ∧ ‖v‖ ≤ ‖(g : Lp E p μ)‖ :=
  exists_sumSpaceEmbed_toSum_eq_and_norm_le hθ hp hp_top (Lp.simpleFunc.toSimpleFunc g)
    (g : Lp E p μ) (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm

variable [CompleteSpace E]

/-- *Complex interpolation of Lebesgue spaces, $`L^p \subseteq [L^{p_0}, L^{p_1}]_{\theta}`.* For
$`0 \le \theta \le 1` and the interpolated exponent $`1 / p = (1 - \theta) / p_0 + \theta / p_1`
with $`p < \infty`, the inclusion of $`L^p` into the complex interpolation space of the Lebesgue
couple $`(L^{p_0}, L^{p_1})`. It lies over the embedding of $`L^p` into $`L^1 + L^{\infty}`
({forward}`sumSpaceEmbed_toSum_lpToLebesgueComplexMethod`) and has norm at most one
({forward}`norm_lpToLebesgueComplexMethod_le`). -/
def lpToLebesgueComplexMethod (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞) :
    Lp E p μ →L[ℂ] (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ :=
  L1AddLinfty.ofLp.liftOfSimpleFunc
    ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed.comp ComplexMethodSpace.toSum)
    (by
      rw [ContinuousLinearMap.coe_comp]
      exact (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed_injective.comp ComplexMethodSpace.toSum_injective)
    fun g ↦ by
      simpa only [ContinuousLinearMap.comp_apply] using
        exists_sumSpaceEmbed_toSum_eq_and_norm_le_simpleFunc hθ hp hp_top g

variable (hθ : θ ∈ Icc (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- The inclusion $`L^p \to [L^{p_0}, L^{p_1}]_{\theta}` lies over the embedding of $`L^p` into
$`L^1 + L^{\infty}`: the element of $`[L^{p_0}, L^{p_1}]_{\theta}` it produces is {lean}`f` itself.
-/
@[simp]
theorem sumSpaceEmbed_toSum_lpToLebesgueComplexMethod (f : Lp E p μ) :
    (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum (lpToLebesgueComplexMethod hθ hp hp_top f)) =
      L1AddLinfty.ofLp f :=
  ContinuousLinearMap.apply_liftOfSimpleFunc
    (ι := (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed.comp ComplexMethodSpace.toSum) _ hp_top f

/-- The inclusion $`L^p \to [L^{p_0}, L^{p_1}]_{\theta}` does not increase norms:
$`\|f\|_{[L^{p_0}, L^{p_1}]_{\theta}} \le \|f\|_{L^p}`. -/
theorem norm_lpToLebesgueComplexMethod_le (f : Lp E p μ) :
    ‖lpToLebesgueComplexMethod hθ hp hp_top f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.norm_liftOfSimpleFunc_le _ hp_top f

/-- The inclusion $`L^p \to [L^{p_0}, L^{p_1}]_{\theta}` has operator norm at most one. -/
theorem opNorm_lpToLebesgueComplexMethod_le :
    ‖(lpToLebesgueComplexMethod hθ hp hp_top :
      Lp E p μ →L[ℂ] (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_liftOfSimpleFunc_le _ hp_top

/-- The inclusion $`L^p \to [L^{p_0}, L^{p_1}]_{\theta}` is injective. -/
theorem lpToLebesgueComplexMethod_injective :
    Function.Injective (lpToLebesgueComplexMethod hθ hp hp_top :
      Lp E p μ → (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :=
  ContinuousLinearMap.liftOfSimpleFunc_injective _ hp_top L1AddLinfty.ofLp_injective

/-- For $`p_0 \le p \le p_1`, the inclusion $`L^p \to [L^{p_0}, L^{p_1}]_{\theta}` lies over the
inclusion $`L^p \to L^{p_0} + L^{p_1}`. -/
theorem toSum_lpToLebesgueComplexMethod (h₀ : p₀ ≤ p) (h₁ : p ≤ p₁) (f : Lp E p μ) :
    ComplexMethodSpace.toSum (lpToLebesgueComplexMethod hθ hp hp_top f) =
      lpToLebesgueSum h₀ h₁ f :=
  sumSpace_ext _ (by simp)

/-- *$`L^p` lies in the complex interpolation space of the Lebesgue couple.* Let
$`0 \le \theta \le 1` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`, with $`p < \infty` unless
$`p_0 = p_1 = \infty`. Every $`f \in L^p(\mu; E)` is an element of $`[L^{p_0}, L^{p_1}]_{\theta}`,
of norm at most $`\|f\|_p`: there is $`u \in [L^{p_0}, L^{p_1}]_{\theta}` whose image in
$`L^1 + L^{\infty}` is {lean}`f` and with $`\|u\|_{\theta} \le \|f\|_p`. For $`p < \infty` this is
{name}`lpToLebesgueComplexMethod`; when $`p_0 = p_1 = \infty`, {lean}`f` lies in the intersection.
-/
theorem exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le (hθ : θ ∈ Icc 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hp_top : p = ∞ → p₀ = ∞ ∧ p₁ = ∞) (f : Lp E p μ) :
    ∃ u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ,
      (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) = L1AddLinfty.ofLp f ∧
        ‖u‖ ≤ ‖f‖ := by
  by_cases hp_top' : p = ∞
  · obtain ⟨rfl, rfl⟩ := hp_top hp_top'
    subst hp_top'
    refine ⟨ComplexMethodSpace.ofInter θ ⟨(f, f), mem_lebesgue_inter_iff.2 .rfl⟩, ?_,
      (ComplexMethodSpace.norm_ofInter_le hθ _).trans (by simp)⟩
    simp [ComplexMethodSpace.toSum_ofInter hθ]
  exact ⟨lpToLebesgueComplexMethod hθ hp hp_top' f,
    sumSpaceEmbed_toSum_lpToLebesgueComplexMethod hθ hp hp_top' f,
    norm_lpToLebesgueComplexMethod_le hθ hp hp_top' f⟩

/-- *$`L^p` lies in the complex interpolation space of the Lebesgue couple*, for $`0 < \theta < 1`:
{name}`exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le`, since for $`0 < \theta < 1` the only
infinite {lean}`p` is $`p_0 = p_1 = \infty`. -/
theorem exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le_of_mem_Ioo (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (f : Lp E p μ) :
    ∃ u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ,
      (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) = L1AddLinfty.ofLp f ∧
        ‖u‖ ≤ ‖f‖ :=
  exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le (Ioo_subset_Icc_self hθ) hp
    (eq_top_iff_of_inv_eq hθ hp).1 f

/-- The complex interpolation norm of a common endpoint element is bounded by its intermediate
Lebesgue norm, for $`0 \le \theta \le 1` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`, with
$`p < \infty` unless $`p_0 = p_1 = \infty`. -/
theorem ComplexMethodSpace.norm_ofInter_le_toReal_eLpNorm (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hp_top : p = ∞ → p₀ = ∞ ∧ p₁ = ∞) (x : (lebesgue ℂ E μ p₀ p₁).inter) :
    ‖ComplexMethodSpace.ofInter θ x‖ ≤ (eLpNorm
      ((lebesgue ℂ E μ p₀ p₁).interFst x) p μ).toReal := by
  have he : ((lebesgue ℂ E μ p₀ p₁).interFst x : α → E) =ᵐ[μ]
      (lebesgue ℂ E μ p₀ p₁).interSnd x := by
    simpa only [interFst_apply, interSnd_apply] using mem_lebesgue_inter_iff.1 x.property
  have h₀ := Lp.memLp ((lebesgue ℂ E μ p₀ p₁).interFst x)
  have h₁ := (Lp.memLp ((lebesgue ℂ E μ p₀ p₁).interSnd x)).ae_eq he.symm
  have hx : MemLp ((lebesgue ℂ E μ p₀ p₁).interFst x) p μ := by
    rcases Set.mem_uIcc.1 (mem_uIcc_of_inv_eq hθ hp) with ⟨hp₀, hp₁⟩ | ⟨hp₁, hp₀⟩
    · exact h₀.of_le_of_le h₁ (zero_lt_one.trans_le Fact.out).ne' hp₀ hp₁
    · exact h₁.of_le_of_le h₀ (zero_lt_one.trans_le Fact.out).ne' hp₁ hp₀
  obtain ⟨u, hu, hnorm⟩ :=
    exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le hθ hp hp_top (hx.toLp _)
  have heq : ComplexMethodSpace.ofInter θ x = u := by
    apply ComplexMethodSpace.toSum_injective
    apply (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed_injective
    rw [ComplexMethodSpace.toSum_ofInter hθ, sumSpaceEmbed_fstToSum, lebesgue_embed₀, hu]
    exact (L1AddLinfty.ofLp_eq_ofLp_iff (𝕜 := ℂ)).2 hx.coeFn_toLp.symm
  rw [heq]
  exact hnorm.trans_eq (by rw [Lp.norm_def, eLpNorm_congr_ae hx.coeFn_toLp])

end Inclusion

end TauCeti.CompatibleCouple
