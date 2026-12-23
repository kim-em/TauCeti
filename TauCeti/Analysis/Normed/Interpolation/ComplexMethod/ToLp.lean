/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.Lebesgue
import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex interpolation space of the Lebesgue couple is $`L^p`

Let $`1 \le p_0, p_1 \le \infty`, $`0 \le \theta \le 1` and
$`1 / p = (1 - \theta) / p_0 + \theta / p_1`, on a σ-finite measure space, for functions with values
in a complex normed space $`E`. Every element $`u` of the complex interpolation space
$`[L^{p_0}, L^{p_1}]_{\theta}` is a function of $`L^p`, with $`\|u\|_p \le \|u\|_{\theta}`
({forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_toAEEqFun_le`). This is the inclusion
$`[L^{p_0}, L^{p_1}]_{\theta} \subseteq L^p` of Bergh–Löfström, Theorem 5.1.1, here for an arbitrary
fibre $`E`. {forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.lebesgueToLp` is the resulting
continuous linear map, of norm at most one, lying over the embeddings of both spaces into
$`L^1 + L^{\infty}`. When $`0 < \theta < 1` and $`E` is complete, together with the reverse
inclusion {name}`TauCeti.CompatibleCouple.exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le_of_mem_Ioo`
it gives Calderón's identity $`[L^{p_0}, L^{p_1}]_{\theta} = L^p` with equal norms, as the linear
isometric equivalence {forward}`TauCeti.CompatibleCouple.lebesgueComplexMethodEquiv`; for
$`p < \infty` its inverse is {name}`TauCeti.CompatibleCouple.lpToLebesgueComplexMethod`.

At the endpoints $`\theta = 0` and $`\theta = 1` the inclusion is that of the traces,
$`[L^{p_0}, L^{p_1}]_0 \subseteq L^{p_0}` and $`[L^{p_0}, L^{p_1}]_1 \subseteq L^{p_1}`
({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.toFst` and
{name}`TauCeti.CompatibleCouple.ComplexMethodSpace.toSnd`). For $`0 < \theta < 1` the proof of the
inclusion is by duality. By the Hahn–Banach theorem the dual $`E^{\star}` norms $`E`, so by
{name}`MeasureTheory.AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le` it suffices
to bound the pairing $`\int g u` by $`\|u\|_{\theta} \|g\|_{p'}` for integrable simple functions
$`g` with values in $`E^{\star}`, where $`p'` is the conjugate exponent. Write $`p_0'` and $`p_1'`
for the conjugates of $`p_0` and $`p_1`, so that $`1 / p' = (1 - \theta) / p_0' + \theta / p_1'`.
For an admissible function $`F` with $`F \theta = u` consider the scalar function

$`\Phi(z) = \int \|g\|^{\alpha(z) - 1} g(F(z))`, where $`\alpha z = p' ((1 - z) / p_0' + z / p_1')`,

the integrand being zero where $`g` is zero. Since $`g` is simple, $`\Phi` is a finite combination
of continuous linear functionals of $`F(z)` with entire coefficients, so it is holomorphic in the
strip and bounded on its closure. It equals $`\int g u` at $`\theta`. On the line
$`\operatorname{re} z = j` the test function vanishes where $`g` does and has norm
$`\|g\|^{p' / p_j'}` elsewhere, so its norm is at most $`\|g\|^{p' / p_j'}`. Hölder's inequality
bounds $`\Phi` there by $`\|F\| \|g\|_{p'}^{p' / p_j'}`, and the three-lines theorem gives
$`\|\Phi \theta\| \le \|F\| \|g\|_{p'}`. When $`p = 1`, which for $`0 < \theta < 1` means
$`p_0 = p_1 = 1`, the exponent $`\alpha` is taken to be constantly $`1`.

## Main declarations

* {forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_toAEEqFun_le`: the function of
  $`L^1 + L^{\infty}` represented by $`u \in [L^{p_0}, L^{p_1}]_{\theta}` has $`L^p` norm at most
  $`\|u\|_{\theta}`, and so lies in $`L^p`
  ({forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.memLp_toAEEqFun)}`memLp_toAEEqFun`).
* {forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.lebesgueToLp`: the inclusion
  $`[L^{p_0}, L^{p_1}]_{\theta} \to L^p`, with
  {forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.ofLp_lebesgueToLp)}`ofLp_lebesgueToLp`,
  {forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.norm_lebesgueToLp_le)}`norm_lebesgueToLp_le`,
  {forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.opNorm_lebesgueToLp_le)}`opNorm_lebesgueToLp_le`
  and
  {forward (full := TauCeti.CompatibleCouple.ComplexMethodSpace.lebesgueToLp_injective)}`lebesgueToLp_injective`.
* {forward}`TauCeti.CompatibleCouple.lebesgueComplexMethodEquiv`: the isometric identification
  $`[L^{p_0}, L^{p_1}]_{\theta} \simeq L^p` (a linear isometric equivalence over $`\mathbb{C}`) for
  $`0 < \theta < 1`, whose inverse for $`p < \infty` is
  {name}`TauCeti.CompatibleCouple.lpToLebesgueComplexMethod`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §5.1 (Theorem 5.1.1).
* A.-P. Calderón, _Intermediate spaces and interpolation, the complex method_, Studia Math. 24
  (1964), 113–190.
-/

public noncomputable section

open MeasureTheory Complex Complex.HadamardThreeLines Set
open scoped ENNReal ZeroAtInfty

namespace TauCeti.CompatibleCouple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-! ### Pairing with a simple function -/

section Pairing

/-- Integration against an integrable simple function {lean}`G` with values in $`E^{\star}`,
$`v \mapsto \int G v`, as a continuous linear functional on $`L^1 + L^{\infty}`. -/
private def pairSumCLM (G : SimpleFunc α (StrongDual ℂ E)) (hG : Integrable G μ) :
    L1AddLinfty ℂ E μ →L[ℂ] ℂ :=
  (l1Linfty ℂ E μ).sumLift (bochnerDualMap ℂ E μ 1 ∞ ((G.memLp_top μ).toLp G))
    (bochnerDualMap ℂ E μ ∞ 1 ((memLp_one_iff_integrable.2 hG).toLp G)) fun x => by
      have hx' := (l1Linfty ℂ E μ).mem_inter_iff.1 x.property
      rw [l1Linfty_embed₀, l1Linfty_embed₁] at hx'
      have hx := (L1AddLinfty.lpToAmbient_eq_lpToAmbient_iff ℂ).1 hx'
      rw [interFst_apply, interSnd_apply,
        bochnerDualMap_apply_of_ae_eq (G.memLp_top μ).coeFn_toLp hx,
        bochnerDualMap_apply_of_ae_eq (memLp_one_iff_integrable.2 hG).coeFn_toLp .rfl]

/-- Pairing an integrable simple function with a function of $`L^1 + L^{\infty}` is integrable, and
its integral is {name}`pairSumCLM`. -/
private theorem integrable_apply_and_pairSumCLM_apply (G : SimpleFunc α (StrongDual ℂ E))
    (hG : Integrable G μ) (v : L1AddLinfty ℂ E μ) :
    Integrable (fun x => G x (L1AddLinfty.toAEEqFun ℂ v x)) μ ∧
      pairSumCLM G hG v = ∫ x, G x (L1AddLinfty.toAEEqFun ℂ v x) ∂μ := by
  obtain ⟨g, h, hgh⟩ := (l1Linfty ℂ E μ).exists_fstToSum_add_sndToSum_eq v
  have hae := L1AddLinfty.fstToSum_add_sndToSum_eq_iff.1 hgh
  have hg := (G.memLp_top μ).integrable_apply (q := 1) (Lp.memLp g)
  have hh := (memLp_one_iff_integrable.2 hG).integrable_apply (q := ∞) (Lp.memLp h)
  have hcongr : (fun x => G x (g x) + G x (h x)) =ᵐ[μ]
      fun x => G x (L1AddLinfty.toAEEqFun ℂ v x) :=
    hae.mono fun x hx => by simp only [← hx, Pi.add_apply, map_add]
  refine ⟨(hg.add hh).congr hcongr, ?_⟩
  calc pairSumCLM G hG v
      = pairSumCLM G hG ((l1Linfty ℂ E μ).fstToSum g) +
          pairSumCLM G hG ((l1Linfty ℂ E μ).sndToSum h) := by
        rw [← map_add, hgh]
    _ = ∫ x, G x (g x) ∂μ + ∫ x, G x (h x) ∂μ := by
        rw [pairSumCLM, sumLift_fstToSum, sumLift_sndToSum,
          bochnerDualMap_apply_of_ae_eq (G.memLp_top μ).coeFn_toLp .rfl,
          bochnerDualMap_apply_of_ae_eq (memLp_one_iff_integrable.2 hG).coeFn_toLp .rfl]
    _ = ∫ x, (G x (g x) + G x (h x)) ∂μ := (integral_add hg hh).symm
    _ = ∫ x, G x (L1AddLinfty.toAEEqFun ℂ v x) ∂μ := integral_congr_ae hcongr

/-- Recombining the restrictions of {lean}`g` to its fibres with coefficients $`c(w)`: the
corresponding combination of pairings is the pairing with {lean}`fun x => c (g x) • g x`. -/
private theorem sum_mul_pairSumCLM_restrict {g : SimpleFunc α (StrongDual ℂ E)}
    (hg : Integrable g μ) (c : StrongDual ℂ E → ℂ) (v : L1AddLinfty ℂ E μ) :
    ∑ w ∈ g.range, c w * pairSumCLM (g.restrict (g ⁻¹' {w}))
        (SimpleFunc.integrable_restrict hg (g.measurableSet_fiber w)) v =
      ∫ x, (c (g x) • g x) (L1AddLinfty.toAEEqFun ℂ v x) ∂μ := by
  have hint (w : StrongDual ℂ E) := integrable_apply_and_pairSumCLM_apply _
    (SimpleFunc.integrable_restrict hg (g.measurableSet_fiber w)) v
  simp_rw [(hint _).2, ← integral_const_mul]
  rw [← integral_finsetSum _ fun w _ => (hint w).1.const_mul (c w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  -- On the fibre `g = w`, the restriction of `g` is the restriction of the constant `w`.
  have hfib (w : StrongDual ℂ E) :
      g.restrict (g ⁻¹' {w}) x = (SimpleFunc.const α w).restrict (g ⁻¹' {w}) x := by
    simp only [SimpleFunc.restrict_apply _ (g.measurableSet_fiber w), SimpleFunc.coe_const]
    exact congrFun (Set.indicator_congr fun y hy => hy) x
  rw [← SimpleFunc.sum_smul_restrict_const_apply g c x, _root_.sum_apply]
  exact Finset.sum_congr rfl fun w _ => by rw [hfib, _root_.smul_apply, smul_eq_mul]

end Pairing

/-! ### The analytic family -/

section Family

variable {θ κ : ℝ}

/-- The coefficient of the analytic family: $`a^{(z - \theta) \kappa}` for $`a > 0`, written with
the exponential so that it is entire in {lean}`z`. For $`a = 0` it is $`1`, since
{lean}`Real.log 0 = 0`; it is only used to multiply a test function that vanishes there. -/
private def coeff (θ κ a : ℝ) (z : ℂ) : ℂ :=
  exp ((z - θ) * κ * Real.log a)

private theorem norm_coeff (a : ℝ) (z : ℂ) :
    ‖coeff θ κ a z‖ = Real.exp ((z.re - θ) * κ * Real.log a) := by
  rw [coeff, norm_exp]
  congr 1
  simp

private theorem differentiable_coeff (a : ℝ) : Differentiable ℂ (coeff θ κ a) := by
  unfold coeff
  fun_prop

/-- On the vertical line {forward_lean}`re z = t`, the test function
$`\operatorname{coeff}(\|g x\|, z) \cdot g x` has norm at most $`\|g x\|^{1 + (t - \theta) \kappa}`,
with equality where $`g x \ne 0`. -/
private theorem norm_coeff_smul_le (w : StrongDual ℂ E) (z : ℂ) :
    ‖coeff θ κ ‖w‖ z • w‖ ≤ ‖w‖ ^ (1 + (z.re - θ) * κ) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [norm_smul, norm_zero, mul_zero]
    exact Real.rpow_nonneg le_rfl _
  · rw [norm_smul, norm_coeff, add_comm, Real.rpow_add_one (norm_ne_zero_iff.2 hw),
      Real.rpow_def_of_pos (norm_pos_iff.2 hw), mul_comm (Real.log ‖w‖)]

/-- On the closed strip the coefficients are bounded by $`\exp |\kappa \log a|`. -/
private theorem norm_coeff_le (hθ : θ ∈ Icc (0 : ℝ) 1) (a : ℝ) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) :
    ‖coeff θ κ a z‖ ≤ Real.exp |κ * Real.log a| := by
  rw [coeff, mul_assoc, ← ofReal_mul]
  exact Complex.HadamardThreeLines.norm_exp_sub_mul_le hθ _ hz

/-- The scalar analytic family
$`\Phi(z) = \sum_w \operatorname{coeff}(\theta, \kappa, \|w\|, z) \int g_w(F(z))` over the
restrictions $`g_w` of an integrable simple function {lean}`g` with values in $`E^{\star}` to its
fibres $`g = w`, for a family {name}`F` in $`L^1 + L^{\infty}`. For $`w \ne 0` the coefficient is
$`\|w\|^{(z - \theta) \kappa}`; the fibre $`w = 0` contributes nothing, since $`g_0 = 0`. -/
private def pairingFamily {g : SimpleFunc α (StrongDual ℂ E)} (hg : Integrable g μ) (θ κ : ℝ)
    (F : ℂ → L1AddLinfty ℂ E μ) (z : ℂ) : ℂ :=
  ∑ w ∈ g.range, coeff θ κ ‖w‖ z *
    pairSumCLM (g.restrict (g ⁻¹' {w}))
      (SimpleFunc.integrable_restrict hg (g.measurableSet_fiber w)) (F z)

/-- The family is the pairing of {lean}`F z` with the test function
$`\operatorname{coeff}(\theta, \kappa, \|g\|, z) \cdot g`, which is zero where {lean}`g` is zero and
equals $`\|g\|^{(z - \theta) \kappa} g` elsewhere. -/
private theorem pairingFamily_eq {g : SimpleFunc α (StrongDual ℂ E)} (hg : Integrable g μ)
    (F : ℂ → L1AddLinfty ℂ E μ) (z : ℂ) :
    pairingFamily hg θ κ F z =
      ∫ x, (coeff θ κ ‖g x‖ z • g x) (L1AddLinfty.toAEEqFun ℂ (F z) x) ∂μ :=
  sum_mul_pairSumCLM_restrict hg (fun w => coeff θ κ ‖w‖ z) _

/-- At {lean}`θ` the coefficients are $`1`, so the family is the pairing of {lean}`F θ` with
{lean}`g`. -/
private theorem pairingFamily_ofReal {g : SimpleFunc α (StrongDual ℂ E)} (hg : Integrable g μ)
    (F : ℂ → L1AddLinfty ℂ E μ) :
    pairingFamily hg θ κ F θ = ∫ x, g x (L1AddLinfty.toAEEqFun ℂ (F θ) x) ∂μ := by
  rw [pairingFamily_eq]
  simp [coeff]

/-- For {name}`F` holomorphic in the strip and continuous on its closure, so is the family. -/
private theorem diffContOnCl_pairingFamily {g : SimpleFunc α (StrongDual ℂ E)} (hg : Integrable g μ)
    {F : ℂ → L1AddLinfty ℂ E μ} (hF : DiffContOnCl ℂ F (verticalStrip 0 1)) :
    DiffContOnCl ℂ (pairingFamily hg θ κ F) (verticalStrip 0 1) := by
  have hw (w : StrongDual ℂ E) : DiffContOnCl ℂ (fun z => coeff θ κ ‖w‖ z *
      pairSumCLM (g.restrict (g ⁻¹' {w}))
        (SimpleFunc.integrable_restrict hg (g.measurableSet_fiber w)) (F z))
      (verticalStrip 0 1) :=
    (differentiable_coeff ‖w‖).diffContOnCl.smul
      ((pairSumCLM (g.restrict (g ⁻¹' {w}))
        (SimpleFunc.integrable_restrict hg (g.measurableSet_fiber w))).differentiable
        |>.comp_diffContOnCl hF)
  exact ⟨DifferentiableOn.fun_sum fun w _ => (hw w).differentiableOn,
    continuousOn_finsetSum _ fun w _ => (hw w).continuousOn⟩

/-- For {name}`F` bounded on the closed strip, so is the family. -/
private theorem bddAbove_pairingFamily (hθ : θ ∈ Icc (0 : ℝ) 1)
    {g : SimpleFunc α (StrongDual ℂ E)} (hg : Integrable g μ) {F : ℂ → L1AddLinfty ℂ E μ} {M : ℝ}
    (hM : ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M) :
    BddAbove ((norm ∘ pairingFamily hg θ κ F) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ w ∈ g.range, Real.exp |κ * Real.log ‖w‖| *
    (‖pairSumCLM (g.restrict (g ⁻¹' {w}))
      (SimpleFunc.integrable_restrict hg (g.measurableSet_fiber w))‖ * M), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_coeff_le hθ ‖w‖ hz)
    (((pairSumCLM _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)))
    (norm_nonneg _) (Real.exp_pos _).le

/-- *The family on a boundary line.* Let $`1 / r' = \beta / q` for the conjugate exponent $`r'` of
$`r \ge 1`, with $`\beta = 1 + (re z - \theta) \kappa \ge 0`. If {lean}`F z` is a function
$`f \in L^r` with $`\|f\|_r \le M`, then Hölder's inequality bounds the family at {lean}`z` by
$`M \|g\|_q^{\beta}`. -/
private theorem norm_pairingFamily_le {g : SimpleFunc α (StrongDual ℂ E)} (hg : Integrable g μ)
    {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hgq : eLpNorm g q μ ≠ ∞) {β : ℝ} (hβ : 0 ≤ β)
    (hr : r.conjExponent⁻¹ = ENNReal.ofReal β * q⁻¹) {F : ℂ → L1AddLinfty ℂ E μ} {z : ℂ}
    (hzβ : 1 + (z.re - θ) * κ = β) {f : Lp E r μ} {M : ℝ} (hfM : ‖f‖ ≤ M)
    (hFz : F z = L1AddLinfty.ofLp f) :
    ‖pairingFamily hg θ κ F z‖ ≤ M * (eLpNorm g q μ).toReal ^ β := by
  have : r.HolderConjugate r.conjExponent := .conjExponent Fact.out
  set u : α → StrongDual ℂ E := fun x => coeff θ κ ‖g x‖ z • g x
  have hu : AEStronglyMeasurable u μ :=
    (g.map fun w => coeff θ κ ‖w‖ z • w).aestronglyMeasurable
  have hule : eLpNorm u r.conjExponent μ ≤ eLpNorm g q μ ^ β :=
    eLpNorm_le_eLpNorm_rpow hβ hu hr (ae_of_all _ fun x => by
      simpa [u, hzβ] using norm_coeff_smul_le (θ := θ) (κ := κ) (g x) z)
  have hΦz : ‖pairingFamily hg θ κ F z‖ₑ ≤ eLpNorm g q μ ^ β * eLpNorm f r μ := by
    rw [pairingFamily_eq, hFz, L1AddLinfty.toAEEqFun_ofLp]
    exact enorm_integral_clm_apply_le.trans (mul_le_mul_left hule _)
  have hfin : eLpNorm g q μ ^ β * eLpNorm f r μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hβ hgq) (Lp.eLpNorm_ne_top f)
  calc ‖pairingFamily hg θ κ F z‖ ≤ (eLpNorm g q μ ^ β * eLpNorm f r μ).toReal := by
        rw [← toReal_eNorm]
        exact ENNReal.toReal_mono hfin hΦz
    _ = ‖f‖ * (eLpNorm g q μ).toReal ^ β := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Lp.norm_def, mul_comm]
    _ ≤ M * (eLpNorm g q μ).toReal ^ β :=
        mul_le_mul_of_nonneg_right hfM (Real.rpow_nonneg ENNReal.toReal_nonneg _)

end Family

/-! ### The three-lines bound -/

section ThreeLines

variable {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ κ : ℝ}

/-- *The three-lines bound for the pairing.* Let {lean}`g` be an integrable simple function and
{name}`F` an admissible function for the Lebesgue couple with boundary traces {lean}`g'`. If the
factors $`\beta t = 1 + (t - \theta) \kappa` are nonnegative and
$`\beta t / q = (1 - t) / p_0' + t / p_1'` for $`0 \le t \le 1`, where $`p_j'` are the conjugate
exponents, then $`\|\int g(F(\theta))\| \le \|g'\| \|g\|_q`. -/
private theorem norm_integral_apply_le_of_isStripFunction {q : ℝ≥0∞} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hκ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + (t - θ) * κ ∧ ENNReal.ofReal (1 + (t - θ) * κ) * q⁻¹ =
      ENNReal.ofReal (1 - t) * p₀.conjExponent⁻¹ + ENNReal.ofReal t * p₁.conjExponent⁻¹)
    {g : SimpleFunc α (StrongDual ℂ E)} (hg : Integrable g μ) (hgq : eLpNorm g q μ ≠ ∞)
    {F : ℂ → (lebesgue ℂ E μ p₀ p₁).SumSpace} {g' : C₀(ℝ, Lp E p₀ μ) × C₀(ℝ, Lp E p₁ μ)}
    (hF : (lebesgue ℂ E μ p₀ p₁).IsStripFunction F g') :
    ‖∫ x, g x (L1AddLinfty.toAEEqFun ℂ ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (F θ)) x) ∂μ‖ ≤
      ‖g'‖ * (eLpNorm g q μ).toReal := by
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
  set F' := fun z => (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (F z)
  have hd := diffContOnCl_pairingFamily (θ := θ) (κ := κ) hg (F := F')
    ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed.differentiable.comp_diffContOnCl hF.diffContOnCl)
  obtain ⟨M, hM⟩ := hF.exists_norm_le
  have hB := bddAbove_pairingFamily (κ := κ) hθ' hg (F := F') fun z hz =>
    ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
  -- On the boundary lines, `F` takes values in `L^{p₀}` and `L^{p₁}` of norm at most `‖g'‖`.
  obtain ⟨hβ₀, hq₀⟩ := hκ 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hβ₁, hq₁⟩ := hκ 1 ⟨zero_le_one, le_rfl⟩
  have ha (z : ℂ) (hz : z ∈ re ⁻¹' {0}) : ‖pairingFamily hg θ κ F' z‖ ≤
      ‖g'‖ * (eLpNorm g q μ).toReal ^ (1 + (0 - θ) * κ) := by
    have hz : z.re = 0 := by simpa using hz
    have hFz : F z = (lebesgue ℂ E μ p₀ p₁).fstToSum (g'.1 z.im) := by
      conv_lhs => rw [← re_add_im z, hz, ofReal_zero, zero_add]
      exact hF.apply_mul_I z.im
    refine norm_pairingFamily_le hg hgq hβ₀ (by rw [hq₀]; simp) (by rw [hz])
      ((ZeroAtInftyContinuousMap.norm_coe_le_norm g'.1 z.im).trans (norm_fst_le g')) ?_
    simp only [F']
    rw [hFz, sumSpaceEmbed_fstToSum, lebesgue_embed₀]
  have hb (z : ℂ) (hz : z ∈ re ⁻¹' {1}) : ‖pairingFamily hg θ κ F' z‖ ≤
      ‖g'‖ * (eLpNorm g q μ).toReal ^ (1 + (1 - θ) * κ) := by
    have hz : z.re = 1 := by simpa using hz
    have hFz : F z = (lebesgue ℂ E μ p₀ p₁).sndToSum (g'.2 z.im) := by
      conv_lhs => rw [← re_add_im z, hz, ofReal_one]
      exact hF.apply_one_add_mul_I z.im
    refine norm_pairingFamily_le hg hgq hβ₁ (by rw [hq₁]; simp) (by rw [hz])
      ((ZeroAtInftyContinuousMap.norm_coe_le_norm g'.2 z.im).trans (norm_snd_le g')) ?_
    simp only [F']
    rw [hFz, sumSpaceEmbed_sndToSum, lebesgue_embed₁]
  -- The three-lines theorem at `θ`.
  have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁' _ (z := θ)
    (by simpa [verticalClosedStrip] using hθ') hd hB ha hb
  -- The boundary exponents `βⱼ = 1 + (j - θ) κ` interpolate to `(1 - θ) β₀ + θ β₁ = 1`.
  have hβ : (1 + (0 - θ) * κ) * (1 - θ) + (1 + (1 - θ) * κ) * θ = 1 := by ring
  rw [pairingFamily_ofReal, ofReal_re,
    Real.mul_rpow_mul_mul_rpow_of_add_eq_one (norm_nonneg _) (sub_add_cancel 1 θ),
    Real.rpow_rpow_mul_rpow_rpow_of_add_eq ENNReal.toReal_nonneg one_ne_zero hβ,
    Real.rpow_one] at h3
  exact h3

end ThreeLines

/-! ### The inclusion into $`L^p` -/

namespace ComplexMethodSpace

variable {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}

/-- The pairing of $`u \in [L^{p_0}, L^{p_1}]_{\theta}` with an integrable simple function {lean}`g`
is bounded by $`\|u\|_{\theta} \|g\|_q`, under the exponent relations of
{name}`norm_integral_apply_le_of_isStripFunction`. -/
private theorem norm_integral_apply_le {q : ℝ≥0∞} {κ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hκ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + (t - θ) * κ ∧ ENNReal.ofReal (1 + (t - θ) * κ) * q⁻¹ =
      ENNReal.ofReal (1 - t) * p₀.conjExponent⁻¹ + ENNReal.ofReal t * p₁.conjExponent⁻¹)
    {g : SimpleFunc α (StrongDual ℂ E)} (hg : Integrable g μ) (hgq : eLpNorm g q μ ≠ ∞)
    (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    ‖∫ x, g x (L1AddLinfty.toAEEqFun ℂ
      ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (toSum u)) x) ∂μ‖ ≤
      ‖u‖ * (eLpNorm g q μ).toReal := by
  set N := (eLpNorm g q μ).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  -- Choose an admissible representative of `u` with traces of norm close to `‖u‖`.
  have hδ : 0 < ε / (N + 1) := by positivity
  obtain ⟨g', hu, hg'⟩ := norm_lt_iff.1 (lt_add_of_pos_right (‖u‖) hδ)
  have hθF : toSum u = (lebesgue ℂ E μ p₀ p₁).stripFunction g' θ := by
    rw [← hu, toSum_mk, stripEval_apply]
  have h3 := norm_integral_apply_le_of_isStripFunction hθ hκ hg hgq
    ((lebesgue ℂ E μ p₀ p₁).isStripFunction_stripFunction g')
  rw [← hθF] at h3
  have hεN : ε / (N + 1) * N < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ ‖(g' : C₀(ℝ, Lp E p₀ μ) × C₀(ℝ, Lp E p₁ μ))‖ * N := h3
    _ ≤ (‖u‖ + ε / (N + 1)) * N := mul_le_mul_of_nonneg_right hg'.le hN
    _ < ‖u‖ * N + ε := by linarith

/-- {forward}`eLpNorm_toAEEqFun_le` for $`0 < \theta < 1`, by duality and the three-lines theorem.
-/
private theorem eLpNorm_toAEEqFun_le_of_mem_Ioo [SigmaFinite μ] (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    eLpNorm (L1AddLinfty.toAEEqFun ℂ ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (toSum u))) p μ ≤
      ENNReal.ofReal ‖u‖ := by
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
  have hp₁ : 1 ≤ p := one_le_of_inv_eq Fact.out Fact.out hθ' hp
  have : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  -- The conjugate exponents interpolate along the strip with some slope `κ`.
  obtain ⟨κ, hκ⟩ := exists_slope_of_inv_eq
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p₀)).symm.ne_zero
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p₁)).symm.ne_zero hθ
    (inv_conjExponent_eq_of_inv_eq Fact.out Fact.out hθ' hp)
  -- By duality (Hahn–Banach) it suffices to bound the pairings with integrable simple functions
  -- with values in `E⋆`.
  refine (AEEqFun.aestronglyMeasurable _).eLpNorm_le_of_forall_enorm_integral_apply_le (𝕜 := ℂ)
    (Y := ⊤) (fun x r hr => ?_) (q' := p.conjExponent) fun g _ hg => ?_
  · obtain ⟨y, hy, hyx⟩ := exists_dual_vector'' ℂ x
    exact ⟨y, Submodule.mem_top, hy, by rwa [hyx, RCLike.norm_ofReal, abs_norm]⟩
  have hgq : eLpNorm g p.conjExponent μ ≠ ∞ := (SimpleFunc.memLp_of_finite_measure_preimage _
    (SimpleFunc.finMeasSupp_iff.1 (SimpleFunc.integrable_iff_finMeasSupp.1 hg))).eLpNorm_ne_top
  have hbound := norm_integral_apply_le hθ hκ hg hgq u
  generalize hN : (eLpNorm g p.conjExponent μ).toReal = N at hbound
  calc _ = ENNReal.ofReal ‖∫ x, g x (L1AddLinfty.toAEEqFun ℂ
        ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (toSum u)) x) ∂μ‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖u‖ * N) := ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal ‖u‖ * eLpNorm g p.conjExponent μ := by
      rw [ENNReal.ofReal_mul (norm_nonneg _), ← hN, ENNReal.ofReal_toReal hgq]

/-- *$`[L^{p_0}, L^{p_1}]_{\theta} \subseteq L^p`.* On a σ-finite measure space, let
$`0 \le \theta \le 1` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`. For functions with values in
any complex normed space, the function of $`L^1 + L^{\infty}` represented by an element {lean}`u` of
the complex interpolation space $`[L^{p_0}, L^{p_1}]_{\theta}` has $`L^p` norm at most
$`\|u\|_{\theta}`. This is one half of Bergh–Löfström, Theorem 5.1.1. At the endpoints $`\theta = 0`
and $`\theta = 1` it is the contractive inclusions $`[L^{p_0}, L^{p_1}]_0 \subseteq L^{p_0}` and
$`[L^{p_0}, L^{p_1}]_1 \subseteq L^{p_1}` ({name}`toFst` and {name}`toSnd`). -/
theorem eLpNorm_toAEEqFun_le [SigmaFinite μ] (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    eLpNorm (L1AddLinfty.toAEEqFun ℂ ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (toSum u))) p μ ≤
      ENNReal.ofReal ‖u‖ := by
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · obtain rfl : p = p₀ := by simpa using hp
    rw [← fstToSum_toFst, sumSpaceEmbed_fstToSum, lebesgue_embed₀, L1AddLinfty.toAEEqFun_ofLp]
    exact ((Lp.eNorm_def _).symm.trans (ofReal_norm _).symm).trans_le
      (ENNReal.ofReal_le_ofReal (norm_toFst_le u))
  rcases hθ.2.eq_or_lt with rfl | hθ₁
  · obtain rfl : p = p₁ := by simpa using hp
    rw [← sndToSum_toSnd, sumSpaceEmbed_sndToSum, lebesgue_embed₁, L1AddLinfty.toAEEqFun_ofLp]
    exact ((Lp.eNorm_def _).symm.trans (ofReal_norm _).symm).trans_le
      (ENNReal.ofReal_le_ofReal (norm_toSnd_le u))
  exact eLpNorm_toAEEqFun_le_of_mem_Ioo ⟨hθ₀, hθ₁⟩ hp u

/-- An element of $`[L^{p_0}, L^{p_1}]_{\theta}` is a function of $`L^p`. -/
theorem memLp_toAEEqFun [SigmaFinite μ] (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    MemLp (L1AddLinfty.toAEEqFun ℂ ((lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (toSum u))) p μ := by
  have hp0 : p ≠ 0 := by
    have h₀ : p₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
    have h₁ : p₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
    rw [← ENNReal.inv_ne_top, hp]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₀,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁⟩
  exact (memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((eLpNorm_toAEEqFun_le hθ hp u).trans_lt ENNReal.ofReal_lt_top)

variable [SigmaFinite μ] (hθ : θ ∈ Icc (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)

private theorem toLp_add (u v : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    (memLp_toAEEqFun hθ hp (u + v)).toLp _ =
      (memLp_toAEEqFun hθ hp u).toLp _ + (memLp_toAEEqFun hθ hp v).toLp _ := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  simp only [map_add]
  exact AEEqFun.coeFn_add _ _

private theorem toLp_smul (c : ℂ) (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    (memLp_toAEEqFun hθ hp (c • u)).toLp _ =
      c • (memLp_toAEEqFun hθ hp u).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ ?_
  simp only [map_smul]
  exact AEEqFun.coeFn_smul _ _

private theorem norm_toLp_le (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    ‖(memLp_toAEEqFun hθ hp u).toLp _‖ ≤ 1 * ‖u‖ := by
  rw [one_mul, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg u) (eLpNorm_toAEEqFun_le hθ hp u)

variable [Fact (1 ≤ p)]

/-- *The inclusion $`[L^{p_0}, L^{p_1}]_{\theta} \to L^p`.* On a σ-finite measure space, for
$`0 \le \theta \le 1` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`, every element of the complex
interpolation space of the Lebesgue couple is a function of $`L^p`. The inclusion does not increase
norms ({forward}`norm_lebesgueToLp_le`) and lies over the embeddings of both spaces into
$`L^1 + L^{\infty}` ({forward}`ofLp_lebesgueToLp`). -/
def lebesgueToLp : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ →L[ℂ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun u := (memLp_toAEEqFun hθ hp u).toLp _
      map_add' := toLp_add hθ hp
      map_smul' := toLp_smul hθ hp }
    1 (norm_toLp_le hθ hp)

/-- The inclusion sends {lean}`u` to the class in $`L^p` of the function of $`L^1 + L^{\infty}` it
represents. -/
theorem lebesgueToLp_apply (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    lebesgueToLp hθ hp u = (memLp_toAEEqFun hθ hp u).toLp _ :=
  (rfl)

/-- The inclusion $`[L^{p_0}, L^{p_1}]_{\theta} \to L^p` is compatible with the embeddings of both
spaces into $`L^1 + L^{\infty}`. -/
@[simp]
theorem ofLp_lebesgueToLp (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    (L1AddLinfty.ofLp (lebesgueToLp hθ hp u) : L1AddLinfty ℂ E μ) =
      (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed (toSum u) := by
  refine L1AddLinfty.toAEEqFun_injective ?_
  rw [L1AddLinfty.toAEEqFun_ofLp, lebesgueToLp_apply]
  exact AEEqFun.ext (MemLp.coeFn_toLp _)

/-- *$`\|u\|_p \le \|u\|_{\theta}`* for $`u \in [L^{p_0}, L^{p_1}]_{\theta}`. -/
theorem norm_lebesgueToLp_le (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    ‖lebesgueToLp hθ hp u‖ ≤ ‖u‖ := by
  rw [lebesgueToLp_apply, ← one_mul ‖u‖]
  exact norm_toLp_le hθ hp u

/-- The inclusion $`[L^{p_0}, L^{p_1}]_{\theta} \to L^p` has operator norm at most one. -/
theorem opNorm_lebesgueToLp_le : ‖lebesgueToLp (E := E) (μ := μ) hθ hp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The inclusion $`[L^{p_0}, L^{p_1}]_{\theta} \to L^p` is injective. -/
theorem lebesgueToLp_injective :
    Function.Injective (lebesgueToLp (E := E) (μ := μ) hθ hp) := fun u v huv =>
  toSum_injective <| (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed_injective <| by
    rw [← ofLp_lebesgueToLp hθ hp, huv, ofLp_lebesgueToLp]

end ComplexMethodSpace

/-! ### The identification $`[L^{p_0}, L^{p_1}]_{\theta} = L^p` -/

section Equiv

variable [CompleteSpace E] [SigmaFinite μ] {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  [Fact (1 ≤ p)] {θ : ℝ}

/-- The inclusion $`[L^{p_0}, L^{p_1}]_{\theta} \to L^p` is a left inverse of the inclusion
$`L^p \to [L^{p_0}, L^{p_1}]_{\theta}`. -/
@[simp]
theorem ComplexMethodSpace.lebesgueToLp_lpToLebesgueComplexMethod (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (f : Lp E p μ) :
    ComplexMethodSpace.lebesgueToLp hθ hp (lpToLebesgueComplexMethod hθ hp hp_top f) = f :=
  L1AddLinfty.ofLp_injective (by
    rw [ComplexMethodSpace.ofLp_lebesgueToLp, sumSpaceEmbed_toSum_lpToLebesgueComplexMethod])

/-- The inclusion $`L^p \to [L^{p_0}, L^{p_1}]_{\theta}` is a left inverse of the inclusion
$`[L^{p_0}, L^{p_1}]_{\theta} \to L^p`. -/
@[simp]
theorem lpToLebesgueComplexMethod_lebesgueToLp (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    lpToLebesgueComplexMethod hθ hp hp_top (ComplexMethodSpace.lebesgueToLp hθ hp u) = u :=
  ComplexMethodSpace.toSum_injective <| (lebesgue ℂ E μ p₀ p₁).sumSpace_ext <| by
    rw [sumSpaceEmbed_toSum_lpToLebesgueComplexMethod, ComplexMethodSpace.ofLp_lebesgueToLp]

variable (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)

/-- For $`0 < \theta < 1`, every $`f \in L^p`, including $`p = \infty`, is the image under the
inclusion $`[L^{p_0}, L^{p_1}]_{\theta} \to L^p` of an element of norm at most $`\|f\|_p`. -/
private theorem exists_lebesgueToLp_eq_and_norm_le (f : Lp E p μ) :
    ∃ u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ,
      ComplexMethodSpace.lebesgueToLp (Ioo_subset_Icc_self hθ) hp u = f ∧ ‖u‖ ≤ ‖f‖ := by
  obtain ⟨u, hu, hle⟩ := exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le_of_mem_Ioo hθ hp f
  exact ⟨u, L1AddLinfty.ofLp_injective (by rw [ComplexMethodSpace.ofLp_lebesgueToLp, hu]), hle⟩

/-- For $`0 < \theta < 1`, the inclusion $`[L^{p_0}, L^{p_1}]_{\theta} \to L^p` is bijective. -/
private theorem bijective_lebesgueToLp :
    Function.Bijective ((ComplexMethodSpace.lebesgueToLp (Ioo_subset_Icc_self hθ) hp :
      (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ →L[ℂ] Lp E p μ) :
        (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ →ₗ[ℂ] Lp E p μ) :=
  ⟨ComplexMethodSpace.lebesgueToLp_injective (Ioo_subset_Icc_self hθ) hp,
    fun f => (exists_lebesgueToLp_eq_and_norm_le hθ hp f).imp fun _ hu => hu.1⟩

/-- *Complex interpolation of Lebesgue spaces* (Calderón; Bergh–Löfström, Theorem 5.1.1). On a
σ-finite measure space, for $`1 \le p_0, p_1 \le \infty`, $`0 < \theta < 1` and the interpolated
exponent $`1 / p = (1 - \theta) / p_0 + \theta / p_1`, the complex interpolation space of the
Lebesgue couple of functions with values in a complex Banach space is $`L^p`, with equal norms:
$`[L^{p_0}, L^{p_1}]_{\theta} \simeq L^p` (a linear isometric equivalence over $`\mathbb{C}`). The
identification is the inclusion {name}`ComplexMethodSpace.lebesgueToLp`, which lies over the
embeddings of both spaces into $`L^1 + L^{\infty}`; for $`p < \infty` its inverse is
{name}`lpToLebesgueComplexMethod` ({forward}`lebesgueComplexMethodEquiv_symm_apply`). The case
$`p = \infty` is that of $`p_0 = p_1 = \infty`. -/
def lebesgueComplexMethodEquiv :
    (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ ≃ₗᵢ[ℂ] Lp E p μ where
  toLinearEquiv := LinearEquiv.ofBijective
    (ComplexMethodSpace.lebesgueToLp (Ioo_subset_Icc_self hθ) hp : _ →L[ℂ] Lp E p μ).toLinearMap
    (bijective_lebesgueToLp hθ hp)
  norm_map' u := by
    rw [LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe]
    refine le_antisymm (ComplexMethodSpace.norm_lebesgueToLp_le _ hp u) ?_
    obtain ⟨v, hv, hle⟩ := exists_lebesgueToLp_eq_and_norm_le hθ hp
      (ComplexMethodSpace.lebesgueToLp (Ioo_subset_Icc_self hθ) hp u)
    rwa [ComplexMethodSpace.lebesgueToLp_injective (Ioo_subset_Icc_self hθ) hp hv] at hle

@[simp]
theorem lebesgueComplexMethodEquiv_apply (u : (lebesgue ℂ E μ p₀ p₁).ComplexMethodSpace θ) :
    lebesgueComplexMethodEquiv hθ hp u =
      ComplexMethodSpace.lebesgueToLp (Ioo_subset_Icc_self hθ) hp u := by
  rw [lebesgueComplexMethodEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.ofBijective_apply,
    ContinuousLinearMap.coe_coe]

/-- The inverse of {name}`lebesgueComplexMethodEquiv` lies over the embedding of $`L^p` into
$`L^1 + L^{\infty}`: the element of $`[L^{p_0}, L^{p_1}]_{\theta}` it produces from {lean}`f` is
{lean}`f` itself. -/
@[simp]
theorem sumSpaceEmbed_toSum_lebesgueComplexMethodEquiv_symm_apply (f : Lp E p μ) :
    (lebesgue ℂ E μ p₀ p₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum ((lebesgueComplexMethodEquiv hθ hp).symm f)) =
      L1AddLinfty.ofLp f := by
  rw [← ComplexMethodSpace.ofLp_lebesgueToLp (Ioo_subset_Icc_self hθ) hp,
    ← lebesgueComplexMethodEquiv_apply hθ hp, LinearIsometryEquiv.apply_symm_apply]

/-- For $`p < \infty`, the inverse of {name}`lebesgueComplexMethodEquiv` is
{name}`lpToLebesgueComplexMethod`. -/
@[simp]
theorem lebesgueComplexMethodEquiv_symm_apply (f : Lp E p μ) :
    (lebesgueComplexMethodEquiv hθ hp).symm f =
      lpToLebesgueComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top f :=
  (lebesgueComplexMethodEquiv hθ hp).symm_apply_eq.2
    (ComplexMethodSpace.lebesgueToLp_lpToLebesgueComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top
      f).symm

end Equiv

end TauCeti.CompatibleCouple
