/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import scripts.DocRoles

set_option doc.verso true

/-!
# The real interpolation method

For a compatible couple $`(X_0, X_1)`, a real $`\theta` and $`q \in [1, \infty]`, the real
interpolation space $`(X_0, X_1)_{\theta,q}` of the $`K`-method consists of the elements $`u` of the
sum space $`X_0 + X_1` for which $`t \mapsto t^{-\theta} K(t, u)` lies in $`L^q(dt / t)` on
$`(0, \infty)`, with the norm

$`\|u\|_{\theta,q} = \|t \mapsto t^{-\theta} K(t, u)\|_{L^q(dt / t)}`.

Here $`K` is Peetre's $`K`-functional
{name (full := TauCeti.CompatibleCouple.kFunctional)}`CompatibleCouple.kFunctional` and $`dt / t` is
{name}`TauCeti.multHaar`. The case $`q = \infty`, where the norm is the essential supremum of
$`t^{-\theta} K(t, u)`, is included. The interesting range is $`0 < \theta < 1`, where the
intersection $`X_0 \cap X_1` embeds into $`(X_0, X_1)_{\theta,q}`; the other constructions need no
condition on $`\theta`.

## Main declarations

* {forward (full := TauCeti.CompatibleCouple.kMethodENorm)}`CompatibleCouple.kMethodENorm` at
  $`\theta`, $`q`, $`u`: the norm $`\|t^{-\theta} K(t, u)\|_{L^q(dt / t)}` in
  $`[0, \infty]` of an element of the sum space. For finite $`q \ne 0`, its $`q`-th power is the
  Lebesgue integral of $`(e^{-\theta v} K(e^v, u))^q`
  ({forward (full := TauCeti.CompatibleCouple.kMethodENorm_rpow_eq_lintegral)}`CompatibleCouple.kMethodENorm_rpow_eq_lintegral`).
* {forward (full := TauCeti.CompatibleCouple.kMethod)}`CompatibleCouple.kMethod` at $`\theta`,
  $`q`: the space $`(X_0, X_1)_{\theta,q}` as a submodule of the sum
  space.
* {forward (full := TauCeti.CompatibleCouple.KMethodSpace)}`CompatibleCouple.KMethodSpace` at
  $`\theta`, $`q`: the same space as a type, normed by $`\|\cdot\|_{\theta,q}`.
  It is a normed space for $`1 \le q` and a $`T_1` ambient space, and a Banach space when $`X_0` and
  $`X_1` are.
* {forward (full := TauCeti.CompatibleCouple.KMethodSpace.toSum)}`KMethodSpace.toSum`: the
  continuous inclusion into the sum space, with $`\|u\| \le c_{\theta,q}^{-1} \|u\|_{\theta,q}`
  ({forward (full := TauCeti.CompatibleCouple.KMethodSpace.norm_toSumₗ_le)}`KMethodSpace.norm_toSumₗ_le`),
  from the lower bound $`c_{\theta,q} \|u\| \le \|u\|_{\theta,q}`
  ({forward (full := TauCeti.CompatibleCouple.kMethodConst_mul_enorm_le_kMethodENorm)}`CompatibleCouple.kMethodConst_mul_enorm_le_kMethodENorm`).
* {forward (full := TauCeti.CompatibleCouple.KMethodSpace.ofInter)}`KMethodSpace.ofInter`: for
  $`0 < \theta < 1`, the continuous inclusion of the intersection, with
  $`\|x\|_{\theta,q} \le c_{\theta,q} \|x\|`, where
  $`c_{\theta,q} = \|t^{-\theta} \min 1 t\|_{L^q(dt / t)}` is
  {forward_lean (ns := TauCeti.CompatibleCouple.KMethodSpace)}`CompatibleCouple.kMethodConst θ q`.
* {forward (full := TauCeti.CompatibleCouple.kMethodENorm_fstToSum_le_rpow_mul_rpow)}`CompatibleCouple.kMethodENorm_fstToSum_le_rpow_mul_rpow`:
  the interpolation inequality
  $`\|x\|_{\theta,q} \le c_{\theta,q} \|x\|_{X_0}^{1 - \theta} \|x\|_{X_1}^{\theta}` for
  $`x \in X_0 \cap X_1`
  ({forward (full := TauCeti.CompatibleCouple.KMethodSpace.norm_ofInter_le_rpow_mul_rpow)}`KMethodSpace.norm_ofInter_le_rpow_mul_rpow`
  in {forward (full := TauCeti.CompatibleCouple.KMethodSpace)}`KMethodSpace`).
* {forward (full := TauCeti.CompatibleCouple.KMethodSpace.map)}`KMethodSpace.map`: over a
  nontrivially normed field, a linear map $`T` of sum spaces restricting to continuous linear maps
  over $`\Bbbk` from $`X_0` to $`Y_0` and from $`X_1` to $`Y_1` induces a continuous linear map of
  the real interpolation spaces. For any endpoint bounds $`M_0`, $`M_1` it multiplies the norm by at
  most $`M_0^{1 - \theta} \cdot M_1^{\theta}`
  ({forward (full := TauCeti.CompatibleCouple.KMethodSpace.norm_map_le)}`KMethodSpace.norm_map_le`,
  {forward (full := TauCeti.CompatibleCouple.KMethodSpace.opNorm_map_le)}`KMethodSpace.opNorm_map_le`;
  the underlying estimate
  {forward (full := TauCeti.CompatibleCouple.kMethodENorm_map_le)}`CompatibleCouple.kMethodENorm_map_le`
  holds over any normed field, and for additive maps between couples over different fields, such as
  real-linear maps between a real and a complex couple). It respects identities and composition
  ({forward (full := TauCeti.CompatibleCouple.KMethodSpace.map_id)}`KMethodSpace.map_id`,
  {forward (full := TauCeti.CompatibleCouple.KMethodSpace.map_comp)}`KMethodSpace.map_comp`). Thus
  the real method is an exact interpolation functor of exponent $`\theta`. Endpoint contractions
  induce a contraction
  ({forward (full := TauCeti.CompatibleCouple.KMethodSpace.norm_map_le_of_norm_le)}`KMethodSpace.norm_map_le_of_norm_le`).
* {forward (full := TauCeti.CompatibleCouple.kMethod_eq_comap_of_leftInverse)}`CompatibleCouple.kMethod_eq_comap_of_leftInverse`,
  {forward (full := TauCeti.CompatibleCouple.kMethod_eq_map_of_leftInverse)}`CompatibleCouple.kMethod_eq_map_of_leftInverse`:
  if $`(X_0, X_1)` is a retract of $`(Y_0, Y_1)`, with morphisms of couples $`I` and $`P` such that
  $`P \circ I = id`, then $`u \in (X_0, X_1)_{\theta,q}` exactly when
  $`I u \in (Y_0, Y_1)_{\theta,q}`, and $`(X_0, X_1)_{\theta,q} = P ((Y_0, Y_1)_{\theta,q})`. The
  norms of $`u` and $`I u` are equivalent
  ({forward (full := TauCeti.CompatibleCouple.kMethodENorm_le_of_leftInverse)}`CompatibleCouple.kMethodENorm_le_of_leftInverse`,
  {forward (full := TauCeti.CompatibleCouple.KMethodSpace.norm_le_mul_norm_map_of_leftInverse)}`KMethodSpace.norm_le_mul_norm_map_of_leftInverse`),
  and the induced map of $`P` is a left inverse of that of $`I`
  ({forward (full := TauCeti.CompatibleCouple.KMethodSpace.leftInverse_map)}`KMethodSpace.leftInverse_map`).
* {forward (full := TauCeti.CompatibleCouple.KMethodSpace.mapEquiv)}`KMethodSpace.mapEquiv`:
  isomorphisms of the endpoints, compatible on the sum spaces, induce an isomorphism of the real
  interpolation spaces, isometric when the endpoint isomorphisms are
  ({forward (full := TauCeti.CompatibleCouple.KMethodSpace.norm_mapEquiv)}`KMethodSpace.norm_mapEquiv`).
* {forward (full := TauCeti.CompatibleCouple.kMethodConst_eq)}`CompatibleCouple.kMethodConst_eq`:
  $`c_{\theta,q} = (\theta (1 - \theta) q)^{-1 / q}` for $`0 < \theta < 1` and finite $`q \ne 0`,
  and $`c_{\theta,\infty} = 1` for $`0 \le \theta \le 1`
  ({forward (full := TauCeti.CompatibleCouple.kMethodConst_top)}`CompatibleCouple.kMethodConst_top`);
  by
  {forward (full := TauCeti.CompatibleCouple.kMethodENorm_refl)}`CompatibleCouple.kMethodENorm_refl`,
  for the couple $`(X, X)` the norm is $`\|u\|_{\theta,q} = c_{\theta,q} \|u\|`, and more generally
  $`\|u\|_{\theta,q} = c_{\theta,q} \|a\|` whenever $`K(t, u) = \min(1, t) \cdot a`
  ({forward (full := TauCeti.CompatibleCouple.kMethodENorm_eq_of_kFunctional_eq)}`CompatibleCouple.kMethodENorm_eq_of_kFunctional_eq`).
  For instance $`c_{1/2,2} = \sqrt{2}`
  ({forward (full := TauCeti.CompatibleCouple.kMethodConst_half_two)}`CompatibleCouple.kMethodConst_half_two`)
  and $`c_{1/2,\infty} = 1`.
* {forward (full := TauCeti.CompatibleCouple.ofReal_mul_tsum_le_kMethodENorm)}`CompatibleCouple.ofReal_mul_tsum_le_kMethodENorm`:
  dyadic discretization of the norm $`\|x\|_{\theta,1}`,
  $`\log 2 \cdot 2^{-\theta} \cdot \sum_n (2^n)^{-\theta} K(2^n, x) \le \|x\|_{\theta,1}` for
  $`0 \le \theta`; for $`x \in (X_0, X_1)_{\theta,1}` the dyadic samples are summable
  ({forward (full := TauCeti.CompatibleCouple.summable_rpow_neg_mul_kFunctional)}`CompatibleCouple.summable_rpow_neg_mul_kFunctional`,
  {forward (full := TauCeti.CompatibleCouple.mul_tsum_rpow_neg_mul_kFunctional_le)}`CompatibleCouple.mul_tsum_rpow_neg_mul_kFunctional_le`).
* {forward (full := TauCeti.CompatibleCouple.lintegral_rpow_neg_mul_min)}`CompatibleCouple.lintegral_rpow_neg_mul_min`:
  by dilation, $`\int t^{-\theta} \min(A, t B) \, dt / t = A^{1 - \theta} B^{\theta} c_{\theta,1}`
  for $`A, B > 0`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §3.1 (Theorem 3.1.2), §3.4 (Theorem 3.4.2(a)) and, for retracts, §6.4
  (Theorem 6.4.2).
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

namespace CompatibleCouple

/-! ### The constant $`c_{\theta,q}` -/

/-- The constant $`c_{\theta,q} = \|t \mapsto t^{-\theta} \min 1 t\|_{L^q(dt / t)}`. It is the
$`K`-method norm of a unit vector for the couple $`(X, X)` ({forward}`kMethodENorm_refl`), and
bounds the norm of the inclusion of the intersection into the real interpolation space. It is finite
for $`0 < \theta < 1` ({forward}`kMethodConst_lt_top`), with the value
$`(\theta (1 - \theta) q)^{-1 / q}` for finite $`q \ne 0` ({forward}`kMethodConst_eq`) and the value
$`1` for $`q = \infty` ({forward}`kMethodConst_top`). -/
def kMethodConst (θ : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  eLpNorm (fun t : ℝ => t ^ (-θ) * min 1 t) q multHaar

theorem kMethodConst_def (θ : ℝ) (q : ℝ≥0∞) :
    kMethodConst θ q = eLpNorm (fun t : ℝ => t ^ (-θ) * min 1 t) q multHaar :=
  (rfl)

/-- $`c_{\theta,1}` is invariant under dilation:
$`\int (t \rho)^{-\theta} \min(1, t \rho) \, dt / t = c_{\theta,1}` for $`\rho > 0`. -/
theorem lintegral_mul_rpow_neg_mul_min_one_mul (θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ t, ENNReal.ofReal ((t * ρ) ^ (-θ) * min 1 (t * ρ)) ∂multHaar = kMethodConst θ 1 := by
  have hmp : MeasurePreserving (ρ * ·) multHaar multHaar :=
    ⟨measurable_const_mul ρ, map_multHaar_mul_left hρ⟩
  have hm : Measurable fun t : ℝ => t ^ (-θ) * min 1 t := by fun_prop
  simp_rw [mul_comm _ ρ]
  rw [hmp.lintegral_comp hm.ennreal_ofReal, kMethodConst_def,
    eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_multHaar] with t ht
  rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (le_min zero_le_one ht.le))]

/-- For $`A, B > 0`,
$`\int t^{-\theta} \min(A, t B) \, dt / t = A^{1 - \theta} B^{\theta} c_{\theta,1}`, by the dilation
$`t \mapsto (B / A) t`. -/
theorem lintegral_rpow_neg_mul_min (θ : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-θ) * min A (t * B)) ∂multHaar =
      ENNReal.ofReal (A ^ (1 - θ) * B ^ θ) * kMethodConst θ 1 := by
  rw [← lintegral_mul_rpow_neg_mul_min_one_mul θ (div_pos hB hA),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_multHaar] with t ht
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg_mul_min_eq θ hA hB ht]

private theorem continuousOn_rpow_neg_mul_min (θ : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ (-θ) * min 1 t) (Ioi 0) :=
  (continuousOn_id.rpow_const fun _ ht => Or.inl (ne_of_gt ht)).mul
    (continuous_const.min continuous_id).continuousOn

/-- The integrand of $`c_{\theta,q}^q` in the variable $`t = e^s`. -/
private theorem enorm_rpow_neg_mul_min_exp_rpow (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    ‖Real.exp s ^ (-θ) * min 1 (Real.exp s)‖ₑ ^ r =
      (Iic 0).indicator (fun s => ENNReal.ofReal (Real.exp ((1 - θ) * r * s))) s +
        (Iic 0)ᶜ.indicator (fun s => ENNReal.ofReal (Real.exp (-(θ * r) * s))) s := by
  rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hr]
  by_cases hs : s ≤ 0
  · rw [indicator_of_mem (mem_Iic.2 hs), indicator_of_notMem (by simpa using hs), add_zero,
      min_eq_right (Real.exp_le_one_iff.2 hs)]
    simp only [← Real.exp_mul, ← Real.exp_add]
    ring_nf
  · rw [indicator_of_notMem (by simpa using hs), indicator_of_mem (by simpa using hs), zero_add,
      min_eq_left (Real.one_le_exp (le_of_not_ge hs)), mul_one]
    simp only [← Real.exp_mul]
    ring_nf

/-- For finite $`q \ne 0` and $`0 < \theta < 1`, $`c_{\theta,q} = (\theta (1 - \theta) q)^{-1 / q}`.
-/
theorem kMethodConst_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    kMethodConst θ q = ENNReal.ofReal ((θ * (1 - θ) * q.toReal) ^ (-q.toReal⁻¹)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  set r := q.toReal with hr_def
  have hr : 0 < r := ENNReal.toReal_pos hq0 hq
  -- in the variable `t = e^s`, `c_{θ,q} ^ q` is
  -- `∫_{s ≤ 0} e^{(1 - θ) q s} ds + ∫_{s > 0} e^{-θ q s} ds`
  have hg : AEStronglyMeasurable (fun t : ℝ => t ^ (-θ) * min 1 t) (volume.map Real.exp) :=
    map_volume_exp ▸ (continuousOn_rpow_neg_mul_min θ).aestronglyMeasurable_multHaar
  rw [kMethodConst, ← map_volume_exp, eLpNorm_map_measure hg Real.measurable_exp.aemeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq
      (hg.comp_aemeasurable Real.measurable_exp.aemeasurable)]
  simp only [Function.comp_apply, ← hr_def, enorm_rpow_neg_mul_min_exp_rpow θ hr.le]
  rw [lintegral_add_left ((by fun_prop : Measurable fun s : ℝ =>
      ENNReal.ofReal (Real.exp ((1 - θ) * r * s))).indicator measurableSet_Iic),
    lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Iic.compl, compl_Iic,
    lintegral_Iic_ofReal_exp_mul (by positivity), lintegral_Ioi_ofReal_exp_neg_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  have hsum : ((1 - θ) * r)⁻¹ + (θ * r)⁻¹ = (θ * (1 - θ) * r)⁻¹ := by
    field_simp
    ring
  rw [hsum, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), one_div]

/-- $`c_{\theta,q}` is nonzero for $`q \ne 0`. -/
theorem kMethodConst_ne_zero (θ : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) : kMethodConst θ q ≠ 0 := by
  rw [kMethodConst, Ne, eLpNorm_eq_zero_iff hq]
  intro h
  have : (ae multHaar).NeBot :=
    ae_neBot.2 fun h0 => by simpa [h0] using multHaar_Icc_one_exp_one
  obtain ⟨t, ht, hft⟩ := (ae_pos_multHaar.and h).exists
  exact (mul_pos (Real.rpow_pos_of_pos ht _) (lt_min one_pos ht)).ne' hft

/-- For $`0 \le \theta \le 1`, $`c_{\theta,\infty} = 1`, so for the couple $`(X, X)` the $`K`-method
norm with $`q = \infty` is the norm of $`X` ({forward}`kMethodENorm_refl`). -/
theorem kMethodConst_top {θ : ℝ} (hθ : θ ∈ Icc 0 1) : kMethodConst θ ∞ = 1 := by
  have hg : AEStronglyMeasurable (fun t : ℝ => t ^ (-θ) * min 1 t) (volume.map Real.exp) :=
    map_volume_exp ▸ (continuousOn_rpow_neg_mul_min θ).aestronglyMeasurable_multHaar
  have hcont : Continuous fun s : ℝ => ‖Real.exp s ^ (-θ) * min 1 (Real.exp s)‖ₑ :=
    ((Real.continuous_exp.rpow_const fun s => Or.inl (Real.exp_pos s).ne').mul
      (continuous_const.min Real.continuous_exp)).eNorm
  rw [kMethodConst, ← map_volume_exp, eLpNorm_map_measure hg Real.measurable_exp.aemeasurable,
    eLpNorm_exponent_top (hg.comp_aemeasurable Real.measurable_exp.aemeasurable), eLpNormEssSup,
    Function.comp_def, ← iSup_eq_essSup fun s _ hs =>
      (isOpen_lt continuous_const hcont).measure_ne_zero volume ⟨s, hs⟩]
  refine le_antisymm (iSup_le fun s => ?_) (le_iSup_of_le 0 (by simp))
  have ht := Real.exp_pos s
  rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
  rcases le_total (Real.exp s) 1 with h | h
  · rw [min_eq_right h, ← Real.rpow_add_one ht.ne']
    exact Real.rpow_le_one ht.le h (by linarith [hθ.2])
  · rw [min_eq_left h, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos h (by linarith [hθ.1])

/-- $`c_{1/2,2} = \sqrt{2}`, so for the couple $`(X, X)` the $`K`-method norm with $`\theta = 1 / 2`
and $`q = 2` is $`\sqrt{2}` times the norm of $`X` ({forward}`kMethodENorm_refl`). -/
theorem kMethodConst_half_two : kMethodConst (1 / 2) 2 = ENNReal.ofReal √2 := by
  rw [kMethodConst_eq (by norm_num) (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow, show (1 / 2 : ℝ) * (1 - 1 / 2) * 2 = 2⁻¹ by norm_num,
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  norm_num

/-- $`c_{\theta,q}` is finite for $`0 < \theta < 1`, so the intersection embeds into the real
interpolation space. -/
theorem kMethodConst_lt_top {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (q : ℝ≥0∞) : kMethodConst θ q < ∞ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [kMethodConst, eLpNorm_exponent_zero
      ((continuousOn_rpow_neg_mul_min θ).aestronglyMeasurable_multHaar)]
    exact ENNReal.zero_lt_top
  rcases eq_or_ne q ∞ with rfl | hq
  · rw [kMethodConst_top (Ioo_subset_Icc_self hθ)]
    exact ENNReal.one_lt_top
  · rw [kMethodConst_eq hθ hq0 hq]
    exact ENNReal.ofReal_lt_top

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V)

/-! ### The $`K`-method norm on the sum space -/

/-- The $`K`-method norm $`\|t \mapsto t^{-\theta} K(t, u)\|_{L^q(dt / t)}` of an element {lean}`u`
of the sum space, with values in $`[0, \infty]`. -/
def kMethodENorm (θ : ℝ) (q : ℝ≥0∞) (u : C.SumSpace) : ℝ≥0∞ :=
  eLpNorm (fun t => t ^ (-θ) * C.kFunctional t u) q multHaar

theorem kMethodENorm_def (θ : ℝ) (q : ℝ≥0∞) (u : C.SumSpace) :
    C.kMethodENorm θ q u = eLpNorm (fun t => t ^ (-θ) * C.kFunctional t u) q multHaar :=
  (rfl)

variable {C} {θ : ℝ} {q : ℝ≥0∞}

/-- The integrand $`t \mapsto t^{-\theta} K(t, u)` of the $`K`-method norm is continuous on
$`(0, \infty)`, hence almost everywhere strongly measurable for $`dt / t`. -/
theorem aestronglyMeasurable_rpow_neg_mul_kFunctional (θ : ℝ) (u : C.SumSpace) :
    AEStronglyMeasurable (fun t => t ^ (-θ) * C.kFunctional t u) multHaar :=
  ContinuousOn.aestronglyMeasurable_multHaar <|
    (continuousOn_id.rpow_const fun _ ht => Or.inl (ne_of_gt ht)).mul (continuousOn_kFunctional u)

@[simp]
theorem kMethodENorm_zero : C.kMethodENorm θ q 0 = 0 := by
  rw [kMethodENorm, eLpNorm_congr_ae (g := 0), eLpNorm_zero]
  filter_upwards [ae_pos_multHaar] with t ht
  simp [kFunctional_zero ht.le]

/-- A pointwise bound $`t^{-\theta} K(t, u) \le g t` for $`t > 0` bounds the $`K`-method norm of
{lean}`u` by the $`L^q(dt / t)` norm of {lean}`g`. -/
theorem kMethodENorm_le_eLpNorm_of_le {u : C.SumSpace} {g : ℝ → ℝ}
    (h : ∀ t > 0, t ^ (-θ) * C.kFunctional t u ≤ g t) :
    C.kMethodENorm θ q u ≤ eLpNorm g q multHaar := by
  refine eLpNorm_mono_ae_real (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u) ?_
  filter_upwards [ae_pos_multHaar] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le))]
  exact h t ht

/-- For a finite nonzero exponent {lean}`q`, the {lean}`q`-th power of the $`K`-method norm in
logarithmic variables $`t = e^v`: $`\|u\|_{\theta,q}^q = \int (e^{-\theta v} K(e^v, u))^q \, dv`. -/
theorem kMethodENorm_rpow_eq_lintegral (hq0 : q ≠ 0) (hq : q ≠ ∞) (u : C.SumSpace) :
    C.kMethodENorm θ q u ^ q.toReal =
      ∫⁻ v, ENNReal.ofReal ((Real.exp v ^ (-θ) * C.kFunctional (Real.exp v) u) ^ q.toReal) := by
  rw [kMethodENorm_def,
    eLpNorm_eq_eLpNorm' hq0 hq (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u),
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hq0 hq),
    lintegral_multHaar_eq_lintegral_exp]
  refine lintegral_congr fun v => ?_
  have h0 : 0 ≤ Real.exp v ^ (-θ) * C.kFunctional (Real.exp v) u :=
    mul_nonneg (Real.rpow_nonneg (Real.exp_pos v).le _) (kFunctional_nonneg (Real.exp_pos v).le)
  rw [Real.eNorm_of_nonneg h0, ENNReal.ofReal_rpow_of_nonneg h0 ENNReal.toReal_nonneg]

private theorem kMethodENorm_add_le_eLpNorm (u v : C.SumSpace) :
    C.kMethodENorm θ q (u + v) ≤
      eLpNorm ((fun t => t ^ (-θ) * C.kFunctional t u) + fun t => t ^ (-θ) * C.kFunctional t v)
        q multHaar :=
  kMethodENorm_le_eLpNorm_of_le fun t ht => by
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (kFunctional_add_le ht.le u v) (Real.rpow_nonneg ht.le _)

/-- For $`1 \le q` the $`K`-method norm satisfies the triangle inequality. -/
theorem kMethodENorm_add_le (hq : 1 ≤ q) (u v : C.SumSpace) :
    C.kMethodENorm θ q (u + v) ≤ C.kMethodENorm θ q u + C.kMethodENorm θ q v :=
  (kMethodENorm_add_le_eLpNorm u v).trans (eLpNorm_add_le hq)

/-- The $`K`-method norm is absolutely homogeneous:
$`\|c \cdot u\|_{\theta,q} = \|c\| \|u\|_{\theta,q}`. -/
theorem kMethodENorm_smul (c : 𝕜) (u : C.SumSpace) :
    C.kMethodENorm θ q (c • u) = ‖c‖ₑ * C.kMethodENorm θ q u := by
  have h : (fun t => t ^ (-θ) * C.kFunctional t (c • u)) =ᵐ[multHaar]
      ‖c‖ • fun t => t ^ (-θ) * C.kFunctional t u := by
    filter_upwards [ae_pos_multHaar] with t ht
    rw [kFunctional_smul ht.le, Pi.smul_apply, smul_eq_mul]
    ring
  rw [kMethodENorm, eLpNorm_congr_ae h, eLpNorm_const_smul, eNorm_norm, kMethodENorm]

@[simp]
theorem kMethodENorm_neg (u : C.SumSpace) : C.kMethodENorm θ q (-u) = C.kMethodENorm θ q u := by
  rw [← neg_one_smul 𝕜 u, kMethodENorm_smul, eNorm_neg, eNorm_one, one_mul]

/-- The $`K`-method norm dominates the sum norm: $`c_{\theta,q} \|u\| \le \|u\|_{\theta,q}`, with
equality for the couple $`(X, X)` ({forward}`kMethodENorm_refl`). -/
theorem kMethodConst_mul_enorm_le_kMethodENorm (u : C.SumSpace) :
    kMethodConst θ q * ‖u‖ₑ ≤ C.kMethodENorm θ q u := by
  calc kMethodConst θ q * ‖u‖ₑ = eLpNorm (‖u‖ • fun t : ℝ => t ^ (-θ) * min 1 t) q multHaar := by
        rw [eLpNorm_const_smul, eNorm_norm, mul_comm, kMethodConst]
    _ ≤ C.kMethodENorm θ q u := by
        refine eLpNorm_mono_ae_real
          ((continuousOn_rpow_neg_mul_min θ).aestronglyMeasurable_multHaar.const_smul _) ?_
        filter_upwards [ae_pos_multHaar] with t ht
        have h0 := Real.rpow_nonneg ht.le (-θ)
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg
          (mul_nonneg (norm_nonneg u) (mul_nonneg h0 (le_min zero_le_one ht.le)))]
        calc ‖u‖ * (t ^ (-θ) * min 1 t) = t ^ (-θ) * (min 1 t * ‖u‖) := by ring
          _ ≤ t ^ (-θ) * C.kFunctional t u := by
              gcongr
              exact min_one_mul_norm_le_kFunctional ht.le u

/-- For $`q \ne 0` and a $`T_1` ambient space, the $`K`-method norm is definite:
$`\|u\|_{\theta,q} = 0` only for $`u = 0`. -/
theorem kMethodENorm_eq_zero_iff [T1Space V] (hq : q ≠ 0) {u : C.SumSpace} :
    C.kMethodENorm θ q u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ kMethodENorm_zero⟩
  have h' := kMethodConst_mul_enorm_le_kMethodENorm (θ := θ) (q := q) u
  rw [h, nonpos_iff_eq_zero, mul_eq_zero, or_iff_right (kMethodConst_ne_zero θ hq)] at h'
  exact norm_eq_zero.1 (by rw [← toReal_eNorm, h', ENNReal.toReal_zero])

/-- Exchanging the endpoints and replacing {lean}`θ` by $`1 - \theta` preserves the $`K`-method
norm. -/
@[simp]
theorem kMethodENorm_swap [T1Space V] (θ : ℝ) (q : ℝ≥0∞) (u : C.SumSpace) :
    C.swap.kMethodENorm (1 - θ) q (C.sumSwap u) = C.kMethodENorm θ q u := by
  rw [kMethodENorm_def, kMethodENorm_def,
    ← eLpNorm_rpow_mul_comp_inv_multHaar (a := θ) fun t ↦ C.kFunctional t u]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_pos_multHaar] with t ht
  rw [kFunctional_swap ht, ← mul_assoc, ← Real.rpow_add_one ht.ne']
  ring_nf

/-- On the intersection, $`\|x\|_{\theta,q} \le c_{\theta,q} \|x\|`. -/
theorem kMethodENorm_fstToSum_interFst_le (x : C.inter) :
    C.kMethodENorm θ q (C.fstToSum (C.interFst x)) ≤ kMethodConst θ q * ‖x‖ₑ := by
  calc C.kMethodENorm θ q (C.fstToSum (C.interFst x)) ≤
        eLpNorm (‖x‖ • fun t : ℝ => t ^ (-θ) * min 1 t) q multHaar :=
        kMethodENorm_le_eLpNorm_of_le fun t ht => by
        rw [Pi.smul_apply, smul_eq_mul]
        calc t ^ (-θ) * C.kFunctional t (C.fstToSum (C.interFst x)) ≤
              t ^ (-θ) * (min 1 t * ‖x‖) := by
              gcongr
              exact kFunctional_fstToSum_interFst_le ht.le x
          _ = ‖x‖ * (t ^ (-θ) * min 1 t) := by ring
    _ = kMethodConst θ q * ‖x‖ₑ := by
        rw [eLpNorm_const_smul, eNorm_norm, mul_comm, kMethodConst]

/-- *The interpolation inequality.* If $`x_0 \in X_0` and $`x_1 \in X_1` are the same element of the
sum space, then $`\|x_0\|_{\theta,q} \le c_{\theta,q} \|x_0\|^{1 - \theta} \|x_1\|^{\theta}`. -/
theorem kMethodENorm_fstToSum_le_rpow_mul_rpow {x₀ : X₀} {x₁ : X₁}
    (h : C.fstToSum x₀ = C.sndToSum x₁) :
    C.kMethodENorm θ q (C.fstToSum x₀) ≤
      kMethodConst θ q * ENNReal.ofReal (‖x₀‖ ^ (1 - θ) * ‖x₁‖ ^ θ) := by
  rcases (norm_nonneg x₀).eq_or_lt with hA | hA
  · rw [norm_eq_zero.1 hA.symm, map_zero, kMethodENorm_zero]
    exact zero_le
  rcases (norm_nonneg x₁).eq_or_lt with hB | hB
  · rw [h, norm_eq_zero.1 hB.symm, map_zero, kMethodENorm_zero]
    exact zero_le
  -- `K(t, x₀) ≤ min ‖x₀‖ (t ‖x₁‖)`, whose weighted norm is computed by the dilation `t ↦ ρ t`
  set ρ := ‖x₁‖ / ‖x₀‖
  have hmp : MeasurePreserving (ρ * ·) multHaar multHaar :=
    ⟨measurable_const_mul ρ, map_multHaar_mul_left (div_pos hB hA)⟩
  calc C.kMethodENorm θ q (C.fstToSum x₀) ≤ eLpNorm ((‖x₀‖ ^ (1 - θ) * ‖x₁‖ ^ θ) •
        ((fun s : ℝ => s ^ (-θ) * min 1 s) ∘ (ρ * ·))) q multHaar :=
        kMethodENorm_le_eLpNorm_of_le fun t ht => by
          rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_comm ρ,
            ← Real.rpow_neg_mul_min_eq θ hA hB ht]
          gcongr
          refine le_min (C.kFunctional_fstToSum_le ht.le x₀) ?_
          rw [h]
          exact C.kFunctional_sndToSum_le ht.le x₁
    _ = kMethodConst θ q * ENNReal.ofReal (‖x₀‖ ^ (1 - θ) * ‖x₁‖ ^ θ) := by
        rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving
          (continuousOn_rpow_neg_mul_min θ).aestronglyMeasurable_multHaar hmp,
          ← kMethodConst_def, Real.eNorm_of_nonneg (by positivity), mul_comm]

/-- If $`K(t, u) = \min(1, t) \cdot a` for all $`t > 0`, as for the couple $`(X, X)`, then
$`\|u\|_{\theta,q} = c_{\theta,q} \|a\|`. -/
theorem kMethodENorm_eq_of_kFunctional_eq {u : C.SumSpace} {a : ℝ}
    (hK : ∀ t, 0 < t → C.kFunctional t u = min 1 t * a) :
    C.kMethodENorm θ q u = kMethodConst θ q * ‖a‖ₑ := by
  have h : (fun t => t ^ (-θ) * C.kFunctional t u) =ᵐ[multHaar]
      a • fun t : ℝ => t ^ (-θ) * min 1 t := by
    filter_upwards [ae_pos_multHaar] with t ht
    rw [hK t ht, Pi.smul_apply, smul_eq_mul]
    ring
  rw [kMethodENorm, eLpNorm_congr_ae h, eLpNorm_const_smul, mul_comm, kMethodConst]

/-- For the couple $`(X, X)`, $`\|u\|_{\theta,q} = c_{\theta,q} \|u\|`. -/
theorem kMethodENorm_refl {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (u : (refl 𝕜 X).SumSpace) : (refl 𝕜 X).kMethodENorm θ q u = kMethodConst θ q * ‖u‖ₑ := by
  rw [kMethodENorm_eq_of_kFunctional_eq fun t ht => kFunctional_refl ht.le u, eNorm_norm]

/-! ### The real interpolation space -/

variable (C) in
/-- The real interpolation space $`(X_0, X_1)_{\theta,q}` of the $`K`-method, as a submodule of the
sum space: the $`u` for which $`t \mapsto t^{-\theta} K(t, u)` lies in $`L^q(dt / t)`. -/
def kMethod (θ : ℝ) (q : ℝ≥0∞) : Submodule 𝕜 C.SumSpace where
  carrier := {u | C.kMethodENorm θ q u < ∞}
  zero_mem' := by simp
  add_mem' {u v} hu hv := (kMethodENorm_add_le_eLpNorm u v).trans_lt <|
    eLpNorm_add_lt_top hu hv
  smul_mem' c u hu := by
    simp only [mem_ofPred_eq, kMethodENorm_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hu

theorem mem_kMethod_iff {u : C.SumSpace} : u ∈ C.kMethod θ q ↔ C.kMethodENorm θ q u < ∞ :=
  Iff.rfl

theorem mem_kMethod_iff_memLp {u : C.SumSpace} (hq : q ≠ 0) :
    u ∈ C.kMethod θ q ↔ MemLp (fun t => t ^ (-θ) * C.kFunctional t u) q multHaar := by
  rw [mem_kMethod_iff, kMethodENorm_def, memLp_iff_eLpNorm_of_ne_zero hq]

/-- For $`0 < \theta < 1` the intersection lies in the real interpolation space. -/
theorem fstToSum_interFst_mem_kMethod (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    C.fstToSum (C.interFst x) ∈ C.kMethod θ q :=
  (kMethodENorm_fstToSum_interFst_le x).trans_lt
    (ENNReal.mul_lt_top (kMethodConst_lt_top hθ q) eNorm_lt_top)

/-- For $`0 < \theta < 1`, the real interpolation space of the couple $`(X, X)` is all of {lean}`X`.
-/
theorem kMethod_refl_eq_top {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hθ : θ ∈ Ioo 0 1) : (refl 𝕜 X).kMethod θ q = ⊤ :=
  Submodule.eq_top_iff'.2 fun u => by
    rw [mem_kMethod_iff, kMethodENorm_refl]
    exact ENNReal.mul_lt_top (kMethodConst_lt_top hθ q) eNorm_lt_top

variable (C) in
/-- The real interpolation space $`(X_0, X_1)_{\theta,q}` of the $`K`-method, as a type: the
elements of {lean}`C.kMethod θ q`, normed by the $`K`-method norm
$`\|u\|_{\theta,q} = \|t \mapsto t^{-\theta} K(t, u)\|_{L^q(dt / t)}` instead of the sum norm. It is
a normed space for $`1 \le q` and a $`T_1` ambient space, and a Banach space when {lean}`X₀` and
{lean}`X₁` are. -/
def KMethodSpace (θ : ℝ) (q : ℝ≥0∞) : Type _ :=
  ↥(C.kMethod θ q)

namespace KMethodSpace

instance : AddCommGroup (C.KMethodSpace θ q) :=
  inferInstanceAs (AddCommGroup (C.kMethod θ q))

instance : Module 𝕜 (C.KMethodSpace θ q) :=
  inferInstanceAs (Module 𝕜 (C.kMethod θ q))

/-- The element of the real interpolation space given by an element of the sum space with
finite $`K`-method norm. -/
def mk (u : C.SumSpace) (hu : u ∈ C.kMethod θ q) : C.KMethodSpace θ q :=
  (⟨u, hu⟩ : ↥(C.kMethod θ q))

/-- The inclusion of the real interpolation space into the sum space, as a linear map.
{forward}`toSum` is its continuous version. -/
def toSumₗ : C.KMethodSpace θ q →ₗ[𝕜] C.SumSpace :=
  (C.kMethod θ q).subtype

@[simp]
theorem toSumₗ_mk (u : C.SumSpace) (hu : u ∈ C.kMethod θ q) : toSumₗ (mk u hu) = u :=
  (rfl)

theorem toSumₗ_mem (u : C.KMethodSpace θ q) : toSumₗ u ∈ C.kMethod θ q :=
  -- `KMethodSpace` is by definition the subtype `↥(C.kMethod θ q)`
  (C.kMethod θ q).coe_mem u

@[simp]
theorem mk_toSumₗ (u : C.KMethodSpace θ q) : mk (toSumₗ u) (toSumₗ_mem u) = u :=
  (rfl)

theorem toSumₗ_injective : Function.Injective (toSumₗ : C.KMethodSpace θ q → C.SumSpace) :=
  Subtype.val_injective

@[ext]
theorem ext {u v : C.KMethodSpace θ q} (h : toSumₗ u = toSumₗ v) : u = v :=
  toSumₗ_injective h

private theorem kMethodENorm_toSumₗ_lt_top (u : C.KMethodSpace θ q) :
    C.kMethodENorm θ q (toSumₗ u) < ∞ :=
  toSumₗ_mem u

variable [T1Space V] [hq : Fact (1 ≤ q)]

private theorem q_ne_zero : q ≠ 0 :=
  (zero_lt_one.trans_le hq.out).ne'

instance : NormedAddCommGroup (C.KMethodSpace θ q) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun u := (C.kMethodENorm θ q (toSumₗ u)).toReal
      map_zero' := by simp
      add_le' u v := by
        rw [map_add, ← ENNReal.toReal_add (kMethodENorm_toSumₗ_lt_top u).ne
          (kMethodENorm_toSumₗ_lt_top v).ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(kMethodENorm_toSumₗ_lt_top u).ne,
          (kMethodENorm_toSumₗ_lt_top v).ne⟩) (kMethodENorm_add_le hq.out _ _)
      neg' u := by simp
      eq_zero_of_map_eq_zero' u hu := by
        rw [ENNReal.toReal_eq_zero_iff, or_iff_left (kMethodENorm_toSumₗ_lt_top u).ne,
          kMethodENorm_eq_zero_iff q_ne_zero] at hu
        exact toSumₗ_injective (hu.trans (map_zero _).symm) }

theorem norm_def (u : C.KMethodSpace θ q) : ‖u‖ = (C.kMethodENorm θ q (toSumₗ u)).toReal :=
  (rfl)

theorem ofReal_norm (u : C.KMethodSpace θ q) :
    ENNReal.ofReal ‖u‖ = C.kMethodENorm θ q (toSumₗ u) :=
  ENNReal.ofReal_toReal (kMethodENorm_toSumₗ_lt_top u).ne

/-- The extended norm of a bundled element is its extended K-method norm in the sum space. -/
theorem eNorm_eq_kMethodENorm (u : C.KMethodSpace θ q) :
    ‖u‖ₑ = C.kMethodENorm θ q (toSumₗ u) := by
  rw [← _root_.ofReal_norm, ofReal_norm]

theorem norm_mk (u : C.SumSpace) (hu : u ∈ C.kMethod θ q) :
    ‖mk u hu‖ = (C.kMethodENorm θ q u).toReal :=
  (rfl)

instance : NormedSpace 𝕜 (C.KMethodSpace θ q) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, map_smul, kMethodENorm_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- The inclusion into the sum space is bounded: $`\|u\| \le c_{\theta,q}^{-1} \|u\|_{\theta,q}`. -/
theorem norm_toSumₗ_le (u : C.KMethodSpace θ q) :
    ‖toSumₗ u‖ ≤ (kMethodConst θ q).toReal⁻¹ * ‖u‖ := by
  have h := kMethodConst_mul_enorm_le_kMethodENorm (θ := θ) (q := q) (toSumₗ u)
  rw [← ofReal_norm] at h
  rcases eq_or_ne (kMethodConst θ q) ∞ with hc | hc
  · -- an infinite constant forces `u = 0`
    have h0 : ‖toSumₗ u‖ₑ = 0 := by
      by_contra h0
      rw [hc, ENNReal.top_mul h0] at h
      exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
    rw [← toReal_eNorm, h0, ENNReal.toReal_zero]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (norm_nonneg u)
  · rw [le_inv_mul_iff₀ (ENNReal.toReal_pos (kMethodConst_ne_zero θ q_ne_zero) hc),
      ← toReal_eNorm (toSumₗ u), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg u) h

/-- The continuous inclusion of the real interpolation space into the sum space. -/
def toSum : C.KMethodSpace θ q →L[𝕜] C.SumSpace :=
  LinearMap.mkContinuous (toSumₗ (C := C) (θ := θ) (q := q)) (kMethodConst θ q).toReal⁻¹
    norm_toSumₗ_le

@[simp]
theorem toSum_apply (u : C.KMethodSpace θ q) : toSum u = toSumₗ u :=
  (rfl)

/-- The real interpolation space of a couple of Banach spaces is a Banach space. -/
instance [CompleteSpace X₀] [CompleteSpace X₁] : CompleteSpace (C.KMethodSpace θ q) := by
  -- a Cauchy sequence converges in the sum space, and Fatou's lemma bounds the `K`-method norm
  -- of the difference with the limit
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (toSum.uniformContinuous.comp_cauchySeq hu)
  have key (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N,
      C.kMethodENorm θ q (w - toSumₗ (u n)) ≤ ENNReal.ofReal ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    calc C.kMethodENorm θ q (w - toSumₗ (u n)) ≤
          liminf (fun m => C.kMethodENorm θ q (toSumₗ (u m) - toSumₗ (u n))) atTop := by
          refine Lp.eLpNorm_lim_le_liminf_eLpNorm
            (fun m => aestronglyMeasurable_rpow_neg_mul_kFunctional θ _) _
            (aestronglyMeasurable_rpow_neg_mul_kFunctional θ _) ?_
          filter_upwards [ae_pos_multHaar] with t ht
          exact (((continuous_kFunctional ht.le).tendsto _).comp
            (hw.sub_const (toSumₗ (u n)))).const_mul _
      _ ≤ ENNReal.ofReal ε := by
          refine liminf_le_of_frequently_le' ((eventually_ge_atTop N).frequently.mono
            fun m hm => ?_)
          rw [← map_sub, ← ofReal_norm, ← dist_eq_norm]
          exact ENNReal.ofReal_le_ofReal (hN m hm n hn).le
  obtain ⟨N, hN⟩ := key 1 one_pos
  have hw : w ∈ C.kMethod θ q := by
    rw [← sub_add_cancel w (toSumₗ (u N))]
    exact Submodule.add_mem _ ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top) (toSumₗ_mem _)
  refine ⟨mk w hw, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := key (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def, map_sub, toSumₗ_mk]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hN n hn)).trans_lt (half_lt_self hε)

/-! ### The inclusion of the intersection -/

private theorem norm_mk_fstToSum_interFst_le (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    ‖mk (q := q) (C.fstToSum (C.interFst x)) (fstToSum_interFst_mem_kMethod hθ x)‖ ≤
      (kMethodConst θ q).toReal * ‖x‖ := by
  rw [norm_mk, ← toReal_eNorm x, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (kMethodConst_lt_top hθ q).ne eNorm_ne_top)
    (kMethodENorm_fstToSum_interFst_le x)

variable (θ q) in
/-- For $`0 < \theta < 1`, the continuous inclusion $`X_0 \cap X_1 \to (X_0, X_1)_{\theta,q}`, of
norm at most $`c_{\theta,q}`. -/
def ofInter (hθ : θ ∈ Ioo 0 1) : C.inter →L[𝕜] C.KMethodSpace θ q :=
  LinearMap.mkContinuous
    { toFun x := mk (C.fstToSum (C.interFst x)) (fstToSum_interFst_mem_kMethod hθ x)
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp }
    (kMethodConst θ q).toReal (norm_mk_fstToSum_interFst_le hθ)

@[simp]
theorem toSumₗ_ofInter (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    toSumₗ (ofInter θ q hθ x) = C.fstToSum (C.interFst x) :=
  (rfl)

/-- The norm of $`x \in X_0 \cap X_1` in the real interpolation space is at most
$`c_{\theta,q} \|x\|`. -/
theorem norm_ofInter_le (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    ‖ofInter θ q hθ x‖ ≤ (kMethodConst θ q).toReal * ‖x‖ :=
  norm_mk_fstToSum_interFst_le hθ x

/-- *The interpolation inequality on the intersection.* The norm of $`x \in X_0 \cap X_1` in the
real interpolation space is at most $`c_{\theta,q} \|x\|_{X_0}^{1 - \theta} \|x\|_{X_1}^{\theta}`.
-/
theorem norm_ofInter_le_rpow_mul_rpow (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    ‖ofInter θ q hθ x‖ ≤
      (kMethodConst θ q).toReal * (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) := by
  rw [norm_def, toSumₗ_ofInter, ← ENNReal.toReal_ofReal (by positivity :
    0 ≤ ‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (kMethodConst_lt_top hθ q).ne ENNReal.ofReal_ne_top)
    (kMethodENorm_fstToSum_le_rpow_mul_rpow (C.fstToSum_interFst x))

/-- For the couple $`(X, X)`, $`\|u\|_{\theta,q} = c_{\theta,q} \|u\|`. -/
theorem norm_refl {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (u : (refl 𝕜 X).KMethodSpace θ q) : ‖u‖ = (kMethodConst θ q).toReal * ‖toSumₗ u‖ := by
  rw [norm_def, kMethodENorm_refl, ENNReal.toReal_mul, toReal_eNorm]

end KMethodSpace

/-! ### Functoriality -/

section Map

variable {𝕜' Y₀ Y₁ W : Type*} [NormedField 𝕜'] [NormedAddCommGroup Y₀] [NormedSpace 𝕜' Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜' Y₁] [AddCommGroup W] [Module 𝕜' W] [TopologicalSpace W]
  [ContinuousAdd W] {D : CompatibleCouple 𝕜' Y₀ Y₁ W}

/-- An additive map {lean}`T` between the sum spaces of two couples, possibly over different scalar
fields, that restricts to maps $`T_0 : X_0 \to Y_0` and $`T_1 : X_1 \to Y_1` with
$`\|T_0 x\| \le M_0 \|x\|` and $`\|T_1 x\| \le M_1 \|x\|`, where {lean}`M₀`, {lean}`M₁` are
positive, multiplies the $`K`-method norm by at most $`M_0^{1 - \theta} \cdot M_1^{\theta}`. -/
theorem kMethodENorm_map_le (T : C.SumSpace →+ D.SumSpace) {T₀ : X₀ → Y₀} {T₁ : X₁ → Y₁}
    (hT₀ : ∀ x, T (C.fstToSum x) = D.fstToSum (T₀ x))
    (hT₁ : ∀ x, T (C.sndToSum x) = D.sndToSum (T₁ x)) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) (u : C.SumSpace) :
    D.kMethodENorm θ q (T u) ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * C.kMethodENorm θ q u := by
  set c := M₁ / M₀ with hc_def
  have hc : 0 < c := div_pos hM₁ hM₀
  have hmp : MeasurePreserving (c * ·) multHaar multHaar :=
    ⟨measurable_const_mul c, map_multHaar_mul_left hc⟩
  -- the constant `M₀` is `M₀ ^ (1 - θ) * M₁ ^ θ * c ^ (-θ)`
  have hconst : M₀ ^ (1 - θ) * M₁ ^ θ * c ^ (-θ) = M₀ := by
    rw [hc_def, Real.div_rpow hM₁.le hM₀.le, Real.rpow_sub hM₀, Real.rpow_one, Real.rpow_neg hM₁.le,
      Real.rpow_neg hM₀.le]
    have h₀' := (Real.rpow_pos_of_pos hM₀ θ).ne'
    have h₁' := (Real.rpow_pos_of_pos hM₁ θ).ne'
    field_simp
  have hct (t : ℝ) : t * M₁ / M₀ = c * t := by
    rw [hc_def]
    ring
  calc D.kMethodENorm θ q (T u) ≤ eLpNorm ((M₀ ^ (1 - θ) * M₁ ^ θ) •
        ((fun t => t ^ (-θ) * C.kFunctional t u) ∘ (c * ·))) q multHaar :=
        kMethodENorm_le_eLpNorm_of_le fun t ht => by
        rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        calc t ^ (-θ) * D.kFunctional t (T u) ≤
              t ^ (-θ) * (M₀ * C.kFunctional (t * M₁ / M₀) u) := by
              gcongr
              exact kFunctional_map_le T hT₀ hT₁ hM₀ h₀ h₁ ht.le u
          _ = M₀ ^ (1 - θ) * M₁ ^ θ * ((c * t) ^ (-θ) * C.kFunctional (c * t) u) := by
              rw [hct, Real.mul_rpow hc.le ht.le]
              linear_combination (-(t ^ (-θ) * C.kFunctional (c * t) u)) * hconst
    _ = ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * C.kMethodENorm θ q u := by
        rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving
          (aestronglyMeasurable_rpow_neg_mul_kFunctional θ u) hmp,
          Real.eNorm_of_nonneg (by positivity), kMethodENorm]

/-- *Retracts.* Let {lean}`P` be an additive map of sum spaces restricting to maps
$`P_0 : Y_0 \to X_0` and $`P_1 : Y_1 \to X_1` with $`\|P_0 y\| \le N_0 \|y\|` and
$`\|P_1 y\| \le N_1 \|y\|`, where {lean}`N₀`, {lean}`N₁` are positive. If {lean}`P` is a left
inverse of an additive map {lean}`I` of sum spaces, then the $`K`-method norm of {lean}`u` is at
most $`N_0^{1 - \theta} \cdot N_1^{\theta}` times that of {lean}`I u`. When {lean}`I` is a morphism
of couples as well, {name}`kMethodENorm_map_le` gives the reverse estimate, so the two norms are
equivalent. -/
theorem kMethodENorm_le_of_leftInverse {I : C.SumSpace →+ D.SumSpace}
    (P : D.SumSpace →+ C.SumSpace) {P₀ : Y₀ → X₀} {P₁ : Y₁ → X₁}
    (hP₀ : ∀ y, P (D.fstToSum y) = C.fstToSum (P₀ y))
    (hP₁ : ∀ y, P (D.sndToSum y) = C.sndToSum (P₁ y)) (hPI : Function.LeftInverse P I)
    {N₀ N₁ : ℝ} (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) (h₀ : ∀ y, ‖P₀ y‖ ≤ N₀ * ‖y‖)
    (h₁ : ∀ y, ‖P₁ y‖ ≤ N₁ * ‖y‖) (u : C.SumSpace) :
    C.kMethodENorm θ q u ≤ ENNReal.ofReal (N₀ ^ (1 - θ) * N₁ ^ θ) * D.kMethodENorm θ q (I u) := by
  have h := kMethodENorm_map_le P hP₀ hP₁ hN₀ hN₁ h₀ h₁ (θ := θ) (q := q) (I u)
  rwa [hPI u] at h

end Map

/-! ### Dyadic discretization of the norm $`\|\cdot\|_{\theta,1}` -/

/-- The dyadic samples $`(2^n)^{-\theta} K(2^n, x)` are nonnegative. -/
private theorem rpow_neg_mul_kFunctional_two_rpow_nonneg (θ : ℝ) (x : C.SumSpace) (n : ℤ) :
    0 ≤ ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x :=
  mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg zero_le_two _) _)
    (kFunctional_nonneg (Real.rpow_nonneg zero_le_two _))

/-- Discretization of the $`K`-method norm with second exponent $`1` at the dyadic points: on
$`[2^n, 2^{n + 1})`, which has $`dt / t`-measure $`\log 2`, the integrand $`t^{-\theta} K(t, x)` is
at least $`2^{-\theta} (2^n)^{-\theta} K(2^n, x)`. -/
theorem ofReal_mul_tsum_le_kMethodENorm (hθ : 0 ≤ θ) (x : C.SumSpace) :
    ENNReal.ofReal (Real.log 2 * 2 ^ (-θ)) *
        ∑' n : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x) ≤
      C.kMethodENorm θ 1 x := by
  rw [kMethodENorm_def,
    eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x),
    ENNReal.ofReal_mul (Real.log_nonneg one_le_two), mul_assoc, ← ENNReal.tsum_mul_left]
  have h := ofReal_mul_tsum_int_le_lintegral_multHaar (b := 2) (c := 1) (μ := 1) one_le_two one_pos
    (f := fun r => ‖r ^ (-θ) * C.kFunctional r x‖ₑ)
    (g := fun n : ℤ => ENNReal.ofReal (2 ^ (-θ)) *
      ENNReal.ofReal (((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x)) ?_
  · simpa using h
  intro j r hr
  simp only [one_mul, abs_one] at hr
  have hs : 0 < (2 : ℝ) ^ (j : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hr0 : 0 < r := hs.trans_le hr.1
  have hr2 : r ≤ 2 * 2 ^ (j : ℝ) := by
    rw [Real.rpow_add_one two_ne_zero, mul_comm] at hr
    exact hr.2.le
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (kFunctional_nonneg hr0.le)),
    ← mul_assoc, ← Real.mul_rpow zero_le_two hs.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul
    (Real.rpow_le_rpow_of_nonpos hr0 hr2 (neg_nonpos.2 hθ)) (kFunctional_mono hs.le hr.1 x)
    (kFunctional_nonneg hs.le) (Real.rpow_nonneg hr0.le _))

/-- For $`x \in (X_0, X_1)_{\theta,1}`, the dyadic samples $`(2^n)^{-\theta} K(2^n, x)` are summable
over $`n \in \mathbb{Z}`. -/
theorem summable_rpow_neg_mul_kFunctional (hθ : 0 ≤ θ) {x : C.SumSpace}
    (hx : x ∈ C.kMethod θ 1) :
    Summable fun n : ℤ => ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x := by
  have hc : 0 < Real.log 2 * 2 ^ (-θ) := mul_pos (Real.log_pos one_lt_two) (by positivity)
  have hle := ofReal_mul_tsum_le_kMethodENorm hθ x
  refine ENNReal.summable_toReal (fun h => ?_) |>.congr fun n =>
    ENNReal.toReal_ofReal (rpow_neg_mul_kFunctional_two_rpow_nonneg θ x n)
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hle
  exact (mem_kMethod_iff.1 hx).ne (top_le_iff.1 hle)

/-- For $`x \in (X_0, X_1)_{\theta,1}`, $`\log 2 \cdot 2^{-\theta}` times the sum of the dyadic
samples $`(2^n)^{-\theta} K(2^n, x)` over $`n \in \mathbb{Z}` is at most $`\|x\|_{\theta,1}`. -/
theorem mul_tsum_rpow_neg_mul_kFunctional_le (hθ : 0 ≤ θ) {x : C.SumSpace}
    (hx : x ∈ C.kMethod θ 1) :
    Real.log 2 * 2 ^ (-θ) *
        ∑' n : ℤ, ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x ≤
      (C.kMethodENorm θ 1 x).toReal := by
  have hc : 0 ≤ Real.log 2 * 2 ^ (-θ) := mul_nonneg (Real.log_nonneg one_le_two) (by positivity)
  refine (ENNReal.ofReal_le_iff_le_toReal (mem_kMethod_iff.1 hx).ne).1 ?_
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_tsum_of_nonneg
    (rpow_neg_mul_kFunctional_two_rpow_nonneg θ x) (summable_rpow_neg_mul_kFunctional hθ hx)]
  exact ofReal_mul_tsum_le_kMethodENorm hθ x

end CompatibleCouple

/-! ### Operator norms and functoriality -/

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V Y₀ Y₁ W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {D : CompatibleCouple 𝕜 Y₀ Y₁ W} {θ : ℝ} {q : ℝ≥0∞}
  [Fact (1 ≤ q)]

omit [T1Space V] [T1Space W] [Fact (1 ≤ q)] in
/-- A linear map {lean}`T` of sum spaces that restricts to continuous linear maps
{lean}`T₀ : X₀ →L[𝕜] Y₀` and {lean}`T₁ : X₁ →L[𝕜] Y₁` maps $`(X_0, X_1)_{\theta,q}` into
$`(Y_0, Y_1)_{\theta,q}`. -/
theorem map_mem_kMethod (T : C.SumSpace →ₗ[𝕜] D.SumSpace) {T₀ : X₀ →L[𝕜] Y₀}
    {T₁ : X₁ →L[𝕜] Y₁} (hT₀ : ∀ x, T (C.fstToSum x) = D.fstToSum (T₀ x))
    (hT₁ : ∀ x, T (C.sndToSum x) = D.sndToSum (T₁ x)) {u : C.SumSpace}
    (hu : u ∈ C.kMethod θ q) : T u ∈ D.kMethod θ q := by
  obtain ⟨M₀, hM₀, h₀⟩ := T₀.bound
  obtain ⟨M₁, hM₁, h₁⟩ := T₁.bound
  exact (kMethodENorm_map_le T.toAddMonoidHom hT₀ hT₁ hM₀ hM₁ h₀ h₁ u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_kMethod_iff.1 hu))

namespace KMethodSpace

/-- The inclusion into the sum space has norm at most $`c_{\theta,q}^{-1}`. -/
theorem opNorm_toSum_le :
    ‖(toSum : C.KMethodSpace θ q →L[𝕜] C.SumSpace)‖ ≤ (kMethodConst θ q).toReal⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 ENNReal.toReal_nonneg) _

/-- For $`0 < \theta < 1`, the inclusion of the intersection has norm at most $`c_{\theta,q}`. -/
theorem opNorm_ofInter_le (hθ : θ ∈ Ioo 0 1) :
    ‖ofInter (C := C) θ q hθ‖ ≤ (kMethodConst θ q).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-! ### The induced maps -/

section Map

variable (T : C.SumSpace →ₗ[𝕜] D.SumSpace) {T₀ : X₀ →L[𝕜] Y₀} {T₁ : X₁ →L[𝕜] Y₁}
  (hT₀ : ∀ x, T (C.fstToSum x) = D.fstToSum (T₀ x))
  (hT₁ : ∀ x, T (C.sndToSum x) = D.sndToSum (T₁ x))
include hT₀ hT₁

private theorem norm_mk_map_toSumₗ_le {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) (u : C.KMethodSpace θ q) :
    ‖mk (T (toSumₗ u)) (map_mem_kMethod T hT₀ hT₁ (toSumₗ_mem u))‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ := by
  rw [norm_mk, norm_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ M₀ ^ (1 - θ) * M₁ ^ θ),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (kMethodENorm_toSumₗ_lt_top u).ne)
    (kMethodENorm_map_le T.toAddMonoidHom hT₀ hT₁ hM₀ hM₁ h₀ h₁ _)

/-- The continuous linear map $`(X_0, X_1)_{\theta,q} \to (Y_0, Y_1)_{\theta,q}` induced by a linear
map {lean}`T` of sum spaces that restricts to continuous linear maps {lean}`T₀ : X₀ →L[𝕜] Y₀` and
{lean}`T₁ : X₁ →L[𝕜] Y₁`. If $`\|T_0 x\| \le M_0 \|x\|` and $`\|T_1 x\| \le M_1 \|x\|` for positive
$`M_0`, $`M_1`, it multiplies the norm by at most $`M_0^{1 - \theta} \cdot M_1^{\theta}`
({forward}`KMethodSpace.norm_map_le`). -/
def map : C.KMethodSpace θ q →L[𝕜] D.KMethodSpace θ q :=
  LinearMap.mkContinuous
    { toFun u := mk (T (toSumₗ u)) (map_mem_kMethod T hT₀ hT₁ (toSumₗ_mem u))
      map_add' u v := by ext; simp
      map_smul' c u := by ext; simp }
    (T₀.bound.choose ^ (1 - θ) * T₁.bound.choose ^ θ)
    (norm_mk_map_toSumₗ_le T hT₀ hT₁ T₀.bound.choose_spec.1 T₁.bound.choose_spec.1
      T₀.bound.choose_spec.2 T₁.bound.choose_spec.2)

@[simp]
theorem toSumₗ_map (u : C.KMethodSpace θ q) : toSumₗ (map T hT₀ hT₁ u) = T (toSumₗ u) :=
  (rfl)

/-- *Exactness of the real method.* If $`\|T_0 x\| \le M_0 \|x\|` and $`\|T_1 x\| \le M_1 \|x\|` for
positive {lean}`M₀`, {lean}`M₁`, the induced map multiplies the norm by at most
$`M_0^{1 - \theta} \cdot M_1^{\theta}`. -/
theorem norm_map_le {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖)
    (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) (u : C.KMethodSpace θ q) :
    ‖map T hT₀ hT₁ u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ :=
  norm_mk_map_toSumₗ_le T hT₀ hT₁ hM₀ hM₁ h₀ h₁ u

/-- *Exactness of the real method.* If $`\|T_0 x\| \le M_0 \|x\|` and $`\|T_1 x\| \le M_1 \|x\|` for
positive {lean}`M₀`, {lean}`M₁`, the induced map has norm at most
$`M_0^{1 - \theta} \cdot M_1^{\theta}`. -/
theorem opNorm_map_le {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖)
    (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) :
    ‖(map T hT₀ hT₁ : C.KMethodSpace θ q →L[𝕜] D.KMethodSpace θ q)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_map_le T hT₀ hT₁ hM₀ hM₁ h₀ h₁)

/-- *Exactness of the real method* for contractions: if {lean}`T₀` and {lean}`T₁` do not increase
norms, neither does the induced map. -/
theorem norm_map_le_of_norm_le (h₀ : ∀ x, ‖T₀ x‖ ≤ ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ ‖x‖)
    (u : C.KMethodSpace θ q) : ‖map T hT₀ hT₁ u‖ ≤ ‖u‖ := by
  simpa using norm_map_le T hT₀ hT₁ one_pos one_pos (fun x => by simpa using h₀ x)
    (fun x => by simpa using h₁ x) u

end Map

/-- The identity of the couple induces the identity of the real interpolation space. -/
theorem map_id :
    map (θ := θ) (q := q) (LinearMap.id : C.SumSpace →ₗ[𝕜] C.SumSpace)
      (T₀ := ContinuousLinearMap.id 𝕜 X₀) (T₁ := ContinuousLinearMap.id 𝕜 X₁)
      (fun _ => rfl) (fun _ => rfl) = ContinuousLinearMap.id 𝕜 _ := by
  ext u
  rfl

variable {Z₀ Z₁ U : Type*} [NormedAddCommGroup Z₀] [NormedSpace 𝕜 Z₀] [NormedAddCommGroup Z₁]
  [NormedSpace 𝕜 Z₁] [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U] [ContinuousAdd U]
  [T1Space U] {E : CompatibleCouple 𝕜 Z₀ Z₁ U} in
/-- The map induced by a composite of morphisms of couples is the composite of the induced
maps. -/
theorem map_comp (S : D.SumSpace →ₗ[𝕜] E.SumSpace) (T : C.SumSpace →ₗ[𝕜] D.SumSpace)
    {S₀ : Y₀ →L[𝕜] Z₀} {S₁ : Y₁ →L[𝕜] Z₁} {T₀ : X₀ →L[𝕜] Y₀} {T₁ : X₁ →L[𝕜] Y₁}
    (hS₀ : ∀ y, S (D.fstToSum y) = E.fstToSum (S₀ y))
    (hS₁ : ∀ y, S (D.sndToSum y) = E.sndToSum (S₁ y))
    (hT₀ : ∀ x, T (C.fstToSum x) = D.fstToSum (T₀ x))
    (hT₁ : ∀ x, T (C.sndToSum x) = D.sndToSum (T₁ x)) :
    map (θ := θ) (q := q) (S ∘ₗ T) (T₀ := S₀.comp T₀) (T₁ := S₁.comp T₁)
        (fun x => by simp [hT₀, hS₀]) (fun x => by simp [hT₁, hS₁]) =
      (map S hS₀ hS₁).comp (map T hT₀ hT₁) := by
  ext u
  rfl

end KMethodSpace

/-! ### Retracts and isomorphisms of couples -/

section Retract

variable (I : C.SumSpace →ₗ[𝕜] D.SumSpace) {I₀ : X₀ →L[𝕜] Y₀} {I₁ : X₁ →L[𝕜] Y₁}
  (hI₀ : ∀ x, I (C.fstToSum x) = D.fstToSum (I₀ x))
  (hI₁ : ∀ x, I (C.sndToSum x) = D.sndToSum (I₁ x))
  (P : D.SumSpace →ₗ[𝕜] C.SumSpace) {P₀ : Y₀ →L[𝕜] X₀} {P₁ : Y₁ →L[𝕜] X₁}
  (hP₀ : ∀ y, P (D.fstToSum y) = C.fstToSum (P₀ y))
  (hP₁ : ∀ y, P (D.sndToSum y) = C.sndToSum (P₁ y))

omit [T1Space V] [T1Space W] [Fact (1 ≤ q)] in
include hI₀ hI₁ hP₀ hP₁ in
/-- *Retracts.* If $`(X_0, X_1)` is a retract of $`(Y_0, Y_1)`, that is, a morphism of couples
{lean}`P` is a left inverse of a morphism of couples {lean}`I`, then $`u` lies in
$`(X_0, X_1)_{\theta,q}` exactly when $`I u` lies in $`(Y_0, Y_1)_{\theta,q}`. -/
theorem kMethod_eq_comap_of_leftInverse (hPI : Function.LeftInverse P I) :
    C.kMethod θ q = (D.kMethod θ q).comap I := by
  ext u
  refine ⟨map_mem_kMethod I hI₀ hI₁, fun hu => ?_⟩
  rw [← hPI u]
  exact map_mem_kMethod P hP₀ hP₁ hu

omit [T1Space V] [T1Space W] [Fact (1 ≤ q)] in
include hI₀ hI₁ hP₀ hP₁ in
/-- *Retracts.* If a morphism of couples {lean}`P` is a left inverse of a morphism of couples
{lean}`I`, then $`(X_0, X_1)_{\theta,q}` is the image of $`(Y_0, Y_1)_{\theta,q}` under {lean}`P`.
-/
theorem kMethod_eq_map_of_leftInverse (hPI : Function.LeftInverse P I) :
    C.kMethod θ q = (D.kMethod θ q).map P := by
  ext u
  refine ⟨fun hu => ⟨I u, map_mem_kMethod I hI₀ hI₁ hu, hPI u⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩
  exact map_mem_kMethod P hP₀ hP₁ hv

namespace KMethodSpace

/-- *Retracts.* If a morphism of couples {lean}`P` is a left inverse of a morphism of couples
{lean}`I`, then the induced map of {lean}`P` is a left inverse of the induced map of {lean}`I`. -/
theorem leftInverse_map (hPI : Function.LeftInverse P I) :
    Function.LeftInverse (map P hP₀ hP₁ : D.KMethodSpace θ q →L[𝕜] C.KMethodSpace θ q)
      (map I hI₀ hI₁) := fun u => by
  ext
  simp only [toSumₗ_map]
  exact hPI _

include hP₀ hP₁ in
/-- *Retracts.* If a morphism of couples {lean}`P` is a left inverse of a morphism of couples
{lean}`I`, and $`\|P_0 y\| \le N_0 \|y\|`, $`\|P_1 y\| \le N_1 \|y\|` for positive {lean}`N₀`,
{lean}`N₁`, then
$`\|u\|_{\theta,q} \le N_0^{1 - \theta} \cdot N_1^{\theta} \cdot \|I u\|_{\theta,q}`. With
{name}`norm_map_le` for {lean}`I`, the norm of the retract $`(X_0, X_1)_{\theta,q}` is equivalent to
the norm of its image in $`(Y_0, Y_1)_{\theta,q}`. -/
theorem norm_le_mul_norm_map_of_leftInverse (hPI : Function.LeftInverse P I) {N₀ N₁ : ℝ}
    (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) (h₀ : ∀ y, ‖P₀ y‖ ≤ N₀ * ‖y‖) (h₁ : ∀ y, ‖P₁ y‖ ≤ N₁ * ‖y‖)
    (u : C.KMethodSpace θ q) : ‖u‖ ≤ N₀ ^ (1 - θ) * N₁ ^ θ * ‖map I hI₀ hI₁ u‖ := by
  conv_lhs => rw [← leftInverse_map I hI₀ hI₁ P hP₀ hP₁ hPI u]
  exact norm_map_le P hP₀ hP₁ hN₀ hN₁ h₀ h₁ _

end KMethodSpace

end Retract

section Equiv

variable {e : C.SumSpace ≃ₗ[𝕜] D.SumSpace} {e₀ : X₀ ≃L[𝕜] Y₀} {e₁ : X₁ ≃L[𝕜] Y₁}

variable (e)

namespace KMethodSpace

variable (he₀ : ∀ x, e (C.fstToSum x) = D.fstToSum (e₀ x))
  (he₁ : ∀ x, e (C.sndToSum x) = D.sndToSum (e₁ x))

/-- *Invariance under endpoint isomorphisms.* A linear equivalence {lean}`e` of sum spaces that
restricts to isomorphisms {lean}`e₀ : X₀ ≃L[𝕜] Y₀` and {lean}`e₁ : X₁ ≃L[𝕜] Y₁` induces an
isomorphism between $`(X_0, X_1)_{\theta,q}` and $`(Y_0, Y_1)_{\theta,q}` (a continuous
$`\Bbbk`-linear equivalence), acting as {lean}`e` on the sum spaces ({forward}`toSumₗ_mapEquiv`).
The norms of the endpoint isomorphisms and of their inverses bound its norm and the norm of its
inverse by {name}`norm_map_le`; if {lean}`e₀` and {lean}`e₁` preserve norms, so does it
({forward}`norm_mapEquiv`). -/
def mapEquiv : C.KMethodSpace θ q ≃L[𝕜] D.KMethodSpace θ q :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (map e.toLinearMap (T₀ := e₀.toContinuousLinearMap) (T₁ := e₁.toContinuousLinearMap) he₀ he₁)
    (map e.symm.toLinearMap (T₀ := e₀.symm.toContinuousLinearMap)
      (T₁ := e₁.symm.toContinuousLinearMap) (symm_apply_fstToSum he₀) (symm_apply_sndToSum he₁))
    (ContinuousLinearMap.ext fun x ↦ by
      simpa using leftInverse_map _ _ _ _ _ _ e.apply_symm_apply x)
    (ContinuousLinearMap.ext fun x ↦ by
      simpa using leftInverse_map _ _ _ _ _ _ e.symm_apply_apply x)

theorem mapEquiv_apply (u : C.KMethodSpace θ q) :
    mapEquiv e he₀ he₁ u =
      map e.toLinearMap (T₀ := e₀.toContinuousLinearMap) (T₁ := e₁.toContinuousLinearMap)
        he₀ he₁ u :=
  (rfl)

theorem mapEquiv_symm_apply (v : D.KMethodSpace θ q) :
    (mapEquiv e he₀ he₁).symm v =
      map e.symm.toLinearMap (T₀ := e₀.symm.toContinuousLinearMap)
        (T₁ := e₁.symm.toContinuousLinearMap) (symm_apply_fstToSum he₀)
        (symm_apply_sndToSum he₁) v :=
  (rfl)

@[simp]
theorem toSumₗ_mapEquiv (u : C.KMethodSpace θ q) :
    toSumₗ (mapEquiv e he₀ he₁ u) = e (toSumₗ u) :=
  (rfl)

@[simp]
theorem toSumₗ_mapEquiv_symm (v : D.KMethodSpace θ q) :
    toSumₗ ((mapEquiv e he₀ he₁).symm v) = e.symm (toSumₗ v) :=
  (rfl)

/-- If the endpoint isomorphisms {lean}`e₀` and {lean}`e₁` preserve norms, then so does the induced
isomorphism of real interpolation spaces. -/
theorem norm_mapEquiv (h₀ : ∀ x, ‖e₀ x‖ = ‖x‖) (h₁ : ∀ x, ‖e₁ x‖ = ‖x‖)
    (u : C.KMethodSpace θ q) : ‖mapEquiv e he₀ he₁ u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · rw [mapEquiv_apply]
    exact norm_map_le_of_norm_le _ he₀ he₁ (fun x => (h₀ x).le) (fun x => (h₁ x).le) u
  · conv_lhs => rw [← (mapEquiv e he₀ he₁).symm_apply_apply u, mapEquiv_symm_apply]
    refine norm_map_le_of_norm_le _ _ _ (fun y => ?_) (fun y => ?_) _
    · rw [ContinuousLinearEquiv.coe_coe, ← h₀ (e₀.symm y), ContinuousLinearEquiv.apply_symm_apply]
    · rw [ContinuousLinearEquiv.coe_coe, ← h₁ (e₁.symm y), ContinuousLinearEquiv.apply_symm_apply]

end KMethodSpace

end Equiv

end CompatibleCouple

end TauCeti
