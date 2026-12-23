/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Similarity.Transported
public import TauCeti.Analysis.Sobolev.Local.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Analytic.Order
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Complex.Wirtinger.Radial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples for the similarity principle

Four examples calibrating the similarity principle for
$`\partial_s \xi + J \partial_t \xi + C \xi = 0`. With the convention
$`\bar\partial\xi = (\partial_s \xi + i \partial_t \xi) / 2` of {name}`TauCeti.conjWirtingerDeriv`,
the case $`J = i` reads $`2 \bar\partial\xi + C \xi = 0`.

* The factor $`\Phi` need not be holomorphic. $`\xi(z) = z e^{-\operatorname{conj}(z)}` solves
  $`\bar\partial\xi = -\xi`, that is $`\partial_s \xi + i \partial_t \xi + 2 \xi = 0`, and factors
  as $`\xi = \Phi \sigma` with $`\Phi(z) = e^{-\operatorname{conj}(z)}` smooth, nowhere zero and
  commuting with $`i` (it acts by a complex scalar), and $`\sigma z = z` with a simple zero
  (Mathlib's {name}`analyticOrderAt_id`). $`\Phi` is not holomorphic anywhere, and $`\xi` admits no
  factorization near $`0` into two holomorphic factors at all, since $`\xi` is not holomorphic at
  any nonzero point.
* The coefficient hypothesis is used. $`\xi(z) = \exp(-1 / \|z\|^2)`, with $`\xi 0 = 0`, is smooth,
  is $`o(\|z\|^n)` at $`0` for every $`n`, and vanishes nowhere else. Away from the origin it solves
  $`2 \bar\partial\xi + C \xi = 0` exactly for $`C(z) = -2 z / \|z\|^4`; at the origin both $`\xi`
  and $`\bar\partial\xi` vanish, and the chosen extension is $`C(0) = 0`. This coefficient has size
  $`2 \|z\|^{-3}` and is not locally $`L^p` near $`0` for any $`p \ge 1`. So unique continuation
  fails without a coefficient in $`L^p_{\mathrm{loc}}`.
* $`J` need not be constant. For a family $`\Phi` of real-linear automorphisms, every $`\Phi \sigma`
  with $`\sigma` holomorphic solves the equation for $`J = \Phi i \Phi^{-1}` and
  $`C = -(\partial_s \Phi + J \partial_t \Phi) \Phi^{-1}`. This construction lives in
  {module}`TauCeti.Analysis.Complex.Wirtinger.Similarity.Transported`, which this file imports.
* Orders of zeros. $`z^2` has an isolated zero of order $`2` at $`0`, and by
  {name}`ContinuousAt.eq_of_eventually_smul_eq_sub_zpow_smul` the exponent of every local
  factorization $`e^{-\operatorname{conj}(z)} z^2 = z^m v`, with $`v` continuous and nonzero at
  $`0`, is $`2`.

## Main declarations

* {forward}`TauCeti.fderiv_mul_cexp_neg_conj_add_eq_zero`: $`z e^{-\operatorname{conj}(z)}` solves
  $`\partial_s \xi + i \partial_t \xi + 2 \xi = 0`.
* {forward}`TauCeti.not_differentiableAt_cexp_neg_conj`,
  {forward}`TauCeti.not_exists_eventually_differentiableAt_mul_cexp_neg_conj_eq`: the factor
  $`e^{-\operatorname{conj}(z)}` is nowhere holomorphic, and no holomorphic factorization of
  $`z e^{-\operatorname{conj}(z)}` exists near $`0`.
* {forward}`TauCeti.expNegInvNormSq_isLittleO_pow`, {forward}`TauCeti.expNegInvNormSq_ne_zero`: the
  flat function vanishes to infinite order at $`0` and nowhere else.
* {forward}`TauCeti.two_mul_conjWirtingerDeriv_expNegInvNormSq_add_eq_zero_iff`: the coefficient is
  forced away from the origin.
* {forward}`TauCeti.not_memLpLoc_expNegInvNormSqCoeff`: it is locally $`L^p` near $`0` for no
  $`p \ge 1`.
* {forward}`TauCeti.eq_two_of_eventually_cexp_neg_conj_mul_sq_eq`:
  $`e^{-\operatorname{conj}(z)} z^2` has a zero of order $`2`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 2.3 (Theorem 2.3.5, the Carleman similarity principle).
-/

public noncomputable section

open Complex ComplexConjugate Filter Metric Set Topology MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace TauCeti

/-! ### A similarity factor that is not holomorphic -/

/-- The real derivative of $`z \mapsto e^{-\operatorname{conj}(z)}` is
$`v \mapsto -e^{-\operatorname{conj}(z)} \operatorname{conj}(v)`. -/
theorem hasFDerivAt_cexp_neg_conj (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ cexp (-conj w))
      (cexp (-conj z) • -conjCLE.toContinuousLinearMap) z :=
  (conjCLE.hasFDerivAt.neg).cexp

/-- $`\bar\partial e^{-\operatorname{conj}(z)} = -e^{-\operatorname{conj}(z)}`. -/
theorem conjWirtingerDeriv_cexp_neg_conj (z : ℂ) :
    conjWirtingerDeriv (fun w : ℂ ↦ cexp (-conj w)) z 1 = -cexp (-conj z) := by
  rw [conjWirtingerDeriv_apply, (hasFDerivAt_cexp_neg_conj z).fderiv]
  simp only [smul_apply, neg_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one,
    smul_eq_mul, mul_one, conj_I]
  linear_combination cexp (-conj z) / 2 * I_sq

/-- $`\xi(z) = z e^{-\operatorname{conj}(z)}` solves $`\bar\partial\xi = -\xi`. -/
theorem conjWirtingerDeriv_mul_cexp_neg_conj (z : ℂ) :
    conjWirtingerDeriv (fun w : ℂ ↦ w * cexp (-conj w)) z 1 = -(z * cexp (-conj z)) := by
  rw [conjWirtingerDeriv_fun_mul (f := fun w ↦ w)
    ((differentiableAt_fun_id (𝕜 := ℂ) (x := z)).restrictScalars ℝ)
    (hasFDerivAt_cexp_neg_conj z).differentiableAt]
  simp [conjWirtingerDeriv_cexp_neg_conj]

/-- $`\xi = z e^{-\operatorname{conj}(z)}` solves $`\partial_s \xi + i \partial_t \xi + 2 \xi = 0`.
-/
theorem fderiv_mul_cexp_neg_conj_add_eq_zero (z : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ w * cexp (-conj w)) z 1 +
        I * fderiv ℝ (fun w : ℂ ↦ w * cexp (-conj w)) z I + 2 * (z * cexp (-conj z)) = 0 := by
  have h := conjWirtingerDeriv_mul_cexp_neg_conj z
  simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one] at h
  linear_combination 2 * h

/-- The factor $`e^{-\operatorname{conj}(z)}` is holomorphic at no point. -/
theorem not_differentiableAt_cexp_neg_conj (z : ℂ) :
    ¬ DifferentiableAt ℂ (fun w : ℂ ↦ cexp (-conj w)) z := fun h ↦ by
  have := conjWirtingerDeriv_cexp_neg_conj z
  rw [h.conjWirtingerDeriv_eq_zero, zero_apply, eq_comm, neg_eq_zero] at this
  exact exp_ne_zero _ this

/-- $`z e^{-\operatorname{conj}(z)}` is not holomorphic at any nonzero point. -/
theorem not_differentiableAt_mul_cexp_neg_conj {z : ℂ} (hz : z ≠ 0) :
    ¬ DifferentiableAt ℂ (fun w : ℂ ↦ w * cexp (-conj w)) z := fun h ↦ by
  have := conjWirtingerDeriv_mul_cexp_neg_conj z
  rw [h.conjWirtingerDeriv_eq_zero, zero_apply, eq_comm, neg_eq_zero] at this
  exact mul_ne_zero hz (exp_ne_zero _) this

/-- A similarity principle demanding a holomorphic factor fails for
$`z e^{-\operatorname{conj}(z)}`: it has no factorization near $`0` into two holomorphic factors. -/
theorem not_exists_eventually_differentiableAt_mul_cexp_neg_conj_eq :
    ¬ ∃ Φ σ : ℂ → ℂ, ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ Φ w ∧ DifferentiableAt ℂ σ w ∧
      w * cexp (-conj w) = Φ w * σ w := by
  rintro ⟨Φ, σ, h⟩
  obtain ⟨w, hw, hw0⟩ := ((h.eventually_nhds.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {w : ℂ | w ≠ 0} ∈ 𝓝[≠] 0)).exists
  refine not_differentiableAt_mul_cexp_neg_conj hw0 ?_
  exact (hw.self_of_nhds.1.mul hw.self_of_nhds.2.1).congr_of_eventuallyEq
    (hw.mono fun y hy ↦ hy.2.2)

/-- The factor $`e^{-\operatorname{conj}(z)}` is locally $`W^{k,p}` on every set, for every
{lean}`k` and {lean}`p`. -/
theorem memWkpLoc_cexp_neg_conj (p : ENNReal) (U : Set ℂ) (k : ℕ) :
    MemWkpLoc p U k (fun w : ℂ ↦ cexp (-conj w)) :=
  ContDiffOn.memWkpLoc (Ω := ⊤)
    ((contDiff_neg.comp conjCLE.contDiff).cexp.contDiffOn) (subset_univ U)

/-! ### Order of zeros -/

/-- `z²` has an isolated zero of order `2` at `0`. -/
example : analyticOrderAt (fun w : ℂ ↦ w ^ 2) 0 = 2 ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ^ 2 ≠ 0 :=
  ⟨by simpa [Pi.pow_def] using analyticOrderAt_centeredMonomial (z₀ := (0 : ℂ)) (n := 2),
    eventually_mem_nhdsWithin.mono fun _ hw ↦ pow_ne_zero 2 hw⟩

/-- $`e^{-\operatorname{conj}(z)} z^2` has a zero of order $`2` at $`0`: the exponent of every local
factorization $`w^m v w`, with {lean}`v` continuous and nonzero at $`0`, is $`2`. -/
theorem eq_two_of_eventually_cexp_neg_conj_mul_sq_eq {v : ℂ → ℂ} {m : ℕ} (hv : ContinuousAt v 0)
    (hv₀ : v 0 ≠ 0) (h : ∀ᶠ w in 𝓝 0, cexp (-conj w) * w ^ 2 = w ^ m * v w) : m = 2 :=
  Int.ofNat_inj.mp <| ContinuousAt.eq_of_eventually_smul_eq_sub_zpow_smul
    (Φ := fun w ↦ cexp (-conj w)) (σ := fun w ↦ w ^ 2) (by fun_prop) (exp_ne_zero _)
    (analyticAt_id.pow 2)
    (by simpa [Pi.pow_def] using analyticOrderAt_centeredMonomial (z₀ := (0 : ℂ)) (n := 2))
    hv hv₀ (by simpa using h.filter_mono nhdsWithin_le_nhds)

/-! ### A flat solution with a non-integrable coefficient -/

/-- $`\exp(-1 / \|z\|^2)`, extended by $`0` at the origin. -/
def expNegInvNormSq (z : ℂ) : ℂ := expNegInvGlue (‖z‖ ^ 2)

/-- {name}`expNegInvNormSq` is Mathlib's {name}`expNegInvGlue` evaluated at $`\|z\|^2`. -/
theorem expNegInvNormSq_def (z : ℂ) : expNegInvNormSq z = expNegInvGlue (‖z‖ ^ 2) := (rfl)

/-- Away from the origin, $`\operatorname{expNegInvNormSq}(z) = \exp(-1 / \|z\|^2)`. -/
theorem expNegInvNormSq_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    expNegInvNormSq z = cexp (-1 / (‖z‖ : ℂ) ^ 2) := by
  rw [expNegInvNormSq_def, expNegInvGlue,
    ite_eq_right (not_le.mpr (pow_pos (norm_pos_iff.mpr hz) 2)), ofReal_exp]
  push_cast
  ring_nf

/-- $`\exp(-1 / \|z\|^2)` is smooth, across the origin. -/
theorem contDiff_expNegInvNormSq : ContDiff ℝ ∞ expNegInvNormSq :=
  ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (contDiff_norm_sq ℝ))

/-- $`\exp(-1 / \|z\|^2)` vanishes exactly at the origin. -/
@[simp]
theorem expNegInvNormSq_eq_zero_iff {z : ℂ} : expNegInvNormSq z = 0 ↔ z = 0 := by
  simp [expNegInvNormSq_def]

/-- $`\exp(-1 / \|z\|^2)` vanishes at the origin. -/
theorem expNegInvNormSq_zero : expNegInvNormSq 0 = 0 :=
  expNegInvNormSq_eq_zero_iff.mpr rfl

/-- $`\exp(-1 / \|z\|^2)` vanishes nowhere except at the origin. -/
theorem expNegInvNormSq_ne_zero {z : ℂ} (hz : z ≠ 0) : expNegInvNormSq z ≠ 0 :=
  mt expNegInvNormSq_eq_zero_iff.mp hz

/-- $`\exp(-1 / \|z\|^2)` vanishes to infinite order at the origin. -/
theorem expNegInvNormSq_isLittleO_pow (n : ℕ) :
    expNegInvNormSq =o[𝓝 0] fun z ↦ ‖z‖ ^ n := by
  have hN : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2) (𝓝 0) (𝓝 0) := by
    exact (show Continuous fun z : ℂ ↦ ‖z‖ ^ 2 by fun_prop).tendsto' 0 0 (by simp)
  have hlim : Tendsto (fun z : ℂ ↦ ((‖z‖ ^ 2) ^ n)⁻¹ * expNegInvGlue (‖z‖ ^ 2)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ n)).comp hN
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [hlim (ge_mem_nhds hc), closedBall_mem_nhds (0 : ℂ) one_pos] with z hz hz1
  rw [mem_closedBall_zero_iff] at hz1
  rw [expNegInvNormSq_def, norm_real, Real.norm_of_nonneg (expNegInvGlue.nonneg _), norm_pow,
    norm_norm]
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa [expNegInvGlue.zero] using mul_nonneg hc.le (pow_nonneg le_rfl n)
  have hpos : 0 < (‖z‖ ^ 2) ^ n := by positivity
  rw [mem_preimage, mem_ofPred_eq, inv_mul_le_iff₀ hpos] at hz
  calc expNegInvGlue (‖z‖ ^ 2) ≤ (‖z‖ ^ 2) ^ n * c := hz
    _ ≤ ‖z‖ ^ n * c := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg z) hz1 (by omega)) hc.le
    _ = c * ‖z‖ ^ n := mul_comm _ _

/-- $`\bar\partial \exp(-1 / \|z\|^2) = z / \|z\|^4 \cdot \exp(-1 / \|z\|^2)`, both sides vanishing
at $`0`. -/
theorem conjWirtingerDeriv_expNegInvNormSq (z : ℂ) :
    conjWirtingerDeriv expNegInvNormSq z 1 = z / (‖z‖ : ℂ) ^ 4 * expNegInvNormSq z := by
  rw [funext expNegInvNormSq_def,
    conjWirtingerDeriv_ofReal_comp_norm_sq_apply_one (expNegInvGlue.hasDerivAt _)]
  push_cast
  field_simp

/-- The coefficient $`C(z) = -2 z / \|z\|^4` forced away from the origin by
$`2 \bar\partial\xi + C \xi = 0` for $`\xi = \exp(-1 / \|z\|^2)`. Any value at the origin solves the
equation there; the chosen extension is $`C(0) = 0`. -/
def expNegInvNormSqCoeff (z : ℂ) : ℂ := -2 * z / (‖z‖ : ℂ) ^ 4

/-- The defining formula $`C(z) = -2 z / \|z\|^4`; division by zero gives $`C(0) = 0`. -/
theorem expNegInvNormSqCoeff_def (z : ℂ) : expNegInvNormSqCoeff z = -2 * z / (‖z‖ : ℂ) ^ 4 :=
  (rfl)

/-- The coefficient vanishes at the origin. -/
@[simp]
theorem expNegInvNormSqCoeff_zero : expNegInvNormSqCoeff 0 = 0 := by
  simp [expNegInvNormSqCoeff_def]

/-- $`\xi = \exp(-1 / \|z\|^2)` solves $`2 \bar\partial\xi + C \xi = 0` for
$`C(z) = -2 z / \|z\|^4`. -/
theorem two_mul_conjWirtingerDeriv_expNegInvNormSq_add_eq_zero (z : ℂ) :
    2 * conjWirtingerDeriv expNegInvNormSq z 1 + expNegInvNormSqCoeff z * expNegInvNormSq z =
      0 := by
  rw [conjWirtingerDeriv_expNegInvNormSq, expNegInvNormSqCoeff_def]
  ring

/-- Away from the origin, $`-2 z / \|z\|^4` is the only value of the coefficient for which
$`\xi = \exp(-1 / \|z\|^2)` solves $`2 \bar\partial\xi + C \xi = 0`. -/
theorem two_mul_conjWirtingerDeriv_expNegInvNormSq_add_eq_zero_iff {z : ℂ} (hz : z ≠ 0) {c : ℂ} :
    2 * conjWirtingerDeriv expNegInvNormSq z 1 + c * expNegInvNormSq z = 0 ↔
      c = expNegInvNormSqCoeff z := by
  have h := two_mul_conjWirtingerDeriv_expNegInvNormSq_add_eq_zero z
  refine ⟨fun hc ↦ mul_right_cancel₀ (expNegInvNormSq_ne_zero hz) ?_, fun hc ↦ hc ▸ h⟩
  linear_combination hc - h

/-- The coefficient $`-2 z / \|z\|^4` has size $`2 \|z\|^{-3}`; both sides vanish at $`0`. -/
theorem norm_expNegInvNormSqCoeff (z : ℂ) : ‖expNegInvNormSqCoeff z‖ = 2 * ‖z‖ ^ (-3 : ℝ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [expNegInvNormSqCoeff_def, norm_div, norm_mul, norm_neg, norm_pow, norm_real, norm_norm,
    Real.rpow_neg h.le, Real.rpow_ofNat, Complex.norm_two]
  field_simp

/-- The coefficient $`-2 z / \|z\|^4` is not locally $`L^p` on any neighbourhood of $`0`, for any
$`p \ge 1`. -/
theorem not_memLpLoc_expNegInvNormSqCoeff {p : ENNReal} (hp : 1 ≤ p) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ¬ MemLpLoc p U expNegInvNormSqCoeff := by
  intro h
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp hU
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) r)) :=
    ⟨by simpa using (isCompact_closedBall (0 : ℂ) r).measure_lt_top⟩
  have h0 : IntegrableOn expNegInvNormSqCoeff (closedBall 0 r) :=
    memLp_one_iff_integrable.mp
      ((memLpLoc_iff.mp h _ hrU (isCompact_closedBall 0 r)).mono_exponent hp)
  have h1 : IntegrableOn expNegInvNormSqCoeff (ball 0 r) := h0.mono_set ball_subset_closedBall
  have h3 : IntegrableOn (fun z ↦ 1 / 2 * ‖expNegInvNormSqCoeff z‖) (ball 0 r) :=
    h1.norm.const_mul (1 / 2)
  have h2 : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-3 : ℝ)) (ball 0 r) :=
    h3.congr_fun (fun z _ ↦ by simp only [norm_expNegInvNormSqCoeff]; ring)
      measurableSet_ball
  have := (integrableOn_norm_rpow_ball_iff (mu := volume) hr).mp h2
  rw [Complex.finrank_real_complex] at this
  norm_num at this

end TauCeti
