/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.ExpSmul
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm
import scripts.DocRoles

set_option doc.verso true

/-!
# The weighted semi-Fredholm estimate of the linearized Floer operator on a cylinder

Let $`(V, \omega)` be a finite-dimensional symplectic vector space and $`D_u` the linearized Floer
operator ({name}`TauCeti.SymplecticForm.floerLinearization`) along a map
$`u : \mathbb{R} \times \mathbb{R} \to V` of period one in $`t`. The Fredholm theory used for gluing
and for index computations works in the Sobolev spaces with an exponential weight $`e^{\kappa(s)}`,
where $`\kappa` is a smooth function of the longitudinal coordinate with small slope, for instance
$`\kappa(s) = \delta s`, or a function equal to $`\delta_+ s` near $`+\infty` and to $`\delta_- s`
near $`-\infty`. The weighted form of the semi-Fredholm estimate is

$`\int e^{2\kappa} (\|\partial s \eta\|^2 + \|\partial t \eta\|^2 + \|\eta\|^2) \le C \left(\int e^{2\kappa} \|D_u \eta\|^2 + \int_{[-T, T] \times S^1} e^{2\kappa} \|\eta\|^2\right)`

for sections $`\eta` of compact support, with $`C` and $`T` independent of $`\eta` and of the
weight.

The weighted estimate follows from the unweighted one for every weight of small enough slope, with
no further input on the ends. The map $`\xi = e^{\kappa(s)} \eta` has
$`D_u \xi = e^{\kappa} D_u \eta + \kappa' \xi`
({name}`TauCeti.SymplecticForm.floerLinearization_smul_fst`) and
$`\partial s \xi = e^{\kappa} (\partial s \eta + \kappa' \eta)`,
$`\partial t \xi = e^{\kappa} \partial t \eta`. So the weighted norms of $`\eta` and $`D_u \eta` are
the unweighted norms of $`\xi` and of $`D_u \xi - \kappa' \xi`, up to the bounded multiplication by
$`\kappa'`. If $`|\kappa'| \le \varepsilon` with $`C_1 \varepsilon^2` small, the unweighted estimate
$`W(\xi) \le C_1 (\|D_u \xi\|^2 + \|\xi\|^2_{[-T, T]})` absorbs the error
$`\varepsilon^2 \|\xi\|^2 \le \varepsilon^2 W(\xi)`.

* {forward (full := TauCeti.SymplecticForm.setIntegral_exp_mul_le_mul_setIntegral_floerLinearization_add)}`SymplecticForm.setIntegral_exp_mul_le_mul_setIntegral_floerLinearization_add`
  derives the weighted estimate, with constant $`8 C_1`, for every $`C^2` weight $`\kappa` with
  $`|\kappa'| \le (2 (C_1 + 1))^{-1}`, from any unweighted semi-Fredholm estimate with constant
  $`C_1` for data $`J`, $`K_s`, $`K_t` that are regular along $`u`.
* {forward (full := TauCeti.SymplecticForm.exists_pos_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization_add)}`SymplecticForm.exists_pos_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization_add`
  is the weighted estimate along a Floer trajectory between nondegenerate orbits, from the
  unweighted estimate
  {name (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add`.
* {forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add)}`SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add`
  is the weighted estimate along a Floer trajectory for weights of any slope, read as the estimate
  of $`D_u - \kappa'(s)` on $`\xi = e^{\kappa} \eta`, when $`\kappa'` equals constants $`\delta\pm`
  near $`\pm\infty` for which the shifted fields $`dX_{H_t}(x\pm(t)) - \delta\pm J_t(x\pm(t))` have
  nondegenerate return maps; for one-periodic data this says that $`\delta\pm` are not eigenvalues
  of the asymptotic operators at the ends. It is a case of
  {name (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical`,
  in {module}`TauCeti.Geometry.Symplectic.Floer.SemiFredholm`.

Sections are $`C^2` maps $`\eta : \mathbb{R} \times \mathbb{R} \to V` of period one in $`t` that
vanish outside a strip $`(a, b) \times \mathbb{R}`, and the integrals are over the fundamental
domain $`[a, b] \times [0, 1]`. The Sobolev completion and the Fredholm property itself are not
treated here.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm property of $`\partial s + J \partial t + S(s, t)`
  in weighted Sobolev spaces.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Chapter 10, on the semi-Fredholm estimate and exponential weights on cylindrical ends.
-/

public section

open Set Function MeasureTheory
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Since $`D_u (e^{\kappa} \eta) = e^{\kappa} D_u \eta + \kappa' e^{\kappa} \eta`, the square of
its norm is at most $`2 e^{2\kappa} \|D_u \eta\|^2 + 2 \varepsilon^2 \|e^{\kappa} \eta\|^2` when
$`|\kappa'| \le \varepsilon`. -/
private theorem norm_floerLinearization_exp_smul_sq_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {κ : ℝ → ℝ}
    {κ' ε : ℝ} {η : ℝ × ℝ → V} {z : ℝ × ℝ} (hκ : HasDerivAt κ κ' z.1)
    (hη : DifferentiableAt ℝ η z) (hκ' : |κ'| ≤ ε) :
    ‖ω.floerLinearization J Ks Kt u (fun w ↦ Real.exp (κ w.1) • η w) z‖ ^ 2 ≤
      2 * (Real.exp (2 * κ z.1) * ‖ω.floerLinearization J Ks Kt u η z‖ ^ 2) +
        2 * ε ^ 2 * ‖Real.exp (κ z.1) • η z‖ ^ 2 := by
  rw [ω.floerLinearization_smul_fst J Ks Kt u η hκ.exp hη, mul_comm (Real.exp (κ z.1)),
    ← smul_smul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans ?_)
  rw [norm_exp_smul_sq, norm_smul _ (Real.exp (κ z.1) • η z), Real.norm_eq_abs, mul_pow, sq_abs]
  have : κ' ^ 2 ≤ ε ^ 2 := sq_le_sq' (neg_le_of_abs_le hκ') (le_of_abs_le hκ')
  have : 0 ≤ ‖Real.exp (κ z.1) • η z‖ ^ 2 := by positivity
  nlinarith

omit [FiniteDimensional ℝ V] in
/-- With $`\xi = e^{\kappa(s)} \eta` and $`|\kappa'| \le 1 / 2`, $`e^{2\kappa}` times the $`W^{1,2}`
energy density of {lean}`η` is at most twice the energy density of $`\xi`, since
$`e^{\kappa} \partial s \eta = \partial s \xi - \kappa' \xi` and
$`e^{\kappa} \partial t \eta = \partial t \xi`. -/
private theorem exp_mul_sobolev_le {κ : ℝ → ℝ} {κ' : ℝ} {η : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hκ : HasDerivAt κ κ' z.1) (hη : DifferentiableAt ℝ η z) (hκ' : |κ'| ≤ 1 / 2) :
    Real.exp (2 * κ z.1) *
        (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 +
          ‖η z‖ ^ 2) ≤
      2 * (‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineReal‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineImag‖ ^ 2 +
          ‖Real.exp (κ z.1) • η z‖ ^ 2) := by
  simp only [fderiv_exp_smul_apply (φ := fun w ↦ κ w.1) (hκ.hasFDerivAt.comp z hasFDerivAt_fst)
      hη, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', stdComplexLineReal_fst,
    stdComplexLineImag_fst, map_zero, zero_smul, add_zero, norm_exp_smul_sq,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have h := norm_sub_le (fderiv ℝ η z stdComplexLineReal + κ' • η z) (κ' • η z)
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at h
  have hκη : |κ'| * ‖η z‖ ≤ ‖η z‖ / 2 := by nlinarith [norm_nonneg (η z)]
  have h₂ : ‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 ≤
      2 * ‖fderiv ℝ η z stdComplexLineReal + κ' • η z‖ ^ 2 + ‖η z‖ ^ 2 := by
    have := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le
    nlinarith [pow_le_pow_left₀ (by positivity) hκη 2]
  have : 0 ≤ Real.exp (2 * κ z.1) * ‖η z‖ ^ 2 := by positivity
  have : 0 ≤ Real.exp (2 * κ z.1) * ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (2 * κ z.1)).le]

/-- *Absorption of the weight.* Under the hypotheses of
{forward}`setIntegral_exp_mul_le_mul_setIntegral_floerLinearization_add`, the unweighted $`W^{1,2}`
energy $`W` of $`\xi = e^{\kappa(s)} \eta` satisfies $`W \le 4 C_1 X + 2 C_1 Y`, where $`X` and $`Y`
are the weighted $`L^2` norms of $`D_u \eta` over $`[a, b] \times [0, 1]` and of {lean}`η` over
$`[-T, T] \times [0, 1]`. The error $`2 C_1 \varepsilon^2 W \le W / 2` of
$`D_u \xi - e^{\kappa} D_u \eta = \kappa' \xi` is absorbed into the left side. -/
private theorem setIntegral_sobolev_exp_smul_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u) {C₁ T : ℝ}
    (hC₁ : 0 ≤ C₁)
    (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C₁ * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) +
            ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2))
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) (hκ' : ∀ s, |deriv κ s| ≤ (2 * (C₁ + 1))⁻¹)
    {η : ℝ × ℝ → V} (hη : ContDiff ℝ 2 η) (hper : ∀ s t, η (s, t + 1) = η (s, t)) {a b : ℝ}
    (hab : a ≤ b) (hη₀ : ∀ s t, s ∉ Ioo a b → η (s, t) = 0) :
    ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineImag‖ ^ 2 +
            ‖Real.exp (κ z.1) • η z‖ ^ 2) ≤
      4 * C₁ * (∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
          Real.exp (2 * κ z.1) * ‖ω.floerLinearization J Ks Kt u η z‖ ^ 2) +
        2 * C₁ * ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, Real.exp (2 * κ z.1) * ‖η z‖ ^ 2 := by
  set ε := (2 * (C₁ + 1))⁻¹
  have hεC : 2 * C₁ * ε ^ 2 ≤ 1 / 2 := by
    have hε : 2 * (C₁ + 1) * ε = 1 := mul_inv_cancel₀ (by positivity)
    have : 0 ≤ ε := by positivity
    nlinarith [mul_nonneg (mul_nonneg hC₁ this) this]
  have hξ : ContDiff ℝ 2 fun w : ℝ × ℝ ↦ Real.exp (κ w.1) • η w :=
    ((Real.contDiff_exp.comp hκ).comp contDiff_fst).smul hη
  have hI {f : ℝ × ℝ → ℝ} (hf : Continuous f) (p q : ℝ) :
      IntegrableOn f (Icc p q ×ˢ Icc (0 : ℝ) 1) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hrect : MeasurableSet (Icc a b ×ˢ Icc (0 : ℝ) 1) := measurableSet_Icc.prod measurableSet_Icc
  have : Continuous fun z : ℝ × ℝ ↦ Real.exp (2 * κ z.1) := by
    have := hκ.continuous
    fun_prop
  have hDη := ω.continuous_floerLinearization hJ hKs hKt hu (hη.of_le one_le_two)
  have hDξ := ω.continuous_floerLinearization hJ hKs hKt hu (hξ.of_le one_le_two)
  have := hξ.continuous
  have hdξ := hξ.continuous_fderiv two_ne_zero
  have := hη.continuous
  have := hκ.continuous
  -- `∫ ‖ξ‖² ≤ W` for the energy `W` of `ξ = e^{κ} η`.
  have hN : ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖Real.exp (κ z.1) • η z‖ ^ 2 ≤
      ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineImag‖ ^ 2 +
            ‖Real.exp (κ z.1) • η z‖ ^ 2) :=
    setIntegral_mono_on (hI (by fun_prop) _ _) (hI (by fun_prop) _ _) hrect fun z _ ↦ by
      have : 0 ≤ ‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineReal‖ ^ 2 := by
        positivity
      have : 0 ≤ ‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineImag‖ ^ 2 := by
        positivity
      linarith
  -- `∫ ‖D_u ξ‖² ≤ 2 X + 2 ε² ∫ ‖ξ‖²`.
  have hDX := (setIntegral_mono_on (hI (by fun_prop) _ _) (hI (by fun_prop) _ _) hrect
    fun z _ ↦ norm_floerLinearization_exp_smul_sq_le ω J Ks Kt u
      (hκ.differentiable two_ne_zero z.1).hasDerivAt (hη.differentiable two_ne_zero z)
      (hκ' z.1)).trans_eq (by
    rw [integral_add (hI (by fun_prop) _ _) (hI (by fun_prop) _ _), integral_const_mul,
      integral_const_mul])
  -- The unweighted estimate for `ξ`, whose `[-T, T]` term is the weighted one of `η`.
  have hWest := hest hξ (fun s t ↦ by simp only [hper]) hab fun s t hs ↦ by
    simp only [hη₀ s t hs, smul_zero]
  beta_reduce at hWest
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    fun z _ ↦ norm_exp_smul_sq (κ z.1) (η z)] at hWest
  have hW₀ := le_trans (setIntegral_nonneg hrect fun _ _ ↦ by positivity) hN
  have : 0 ≤ ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, Real.exp (2 * κ z.1) * ‖η z‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity
  -- Absorb `2 C₁ ε² W ≤ W / 2`.
  nlinarith [mul_le_mul_of_nonneg_left hDX hC₁, mul_le_mul_of_nonneg_left hN
    (by positivity : (0 : ℝ) ≤ C₁ * (2 * ε ^ 2)), mul_le_mul_of_nonneg_right hεC hW₀]

/-- *The weighted semi-Fredholm estimate from the unweighted one.* Let {lean}`J`, $`K_s`, $`K_t` be
$`C^1`, $`C^2`, $`C^2` at the points $`(z, u(z))` along a $`C^1` map {lean}`u`, and suppose that the
linearized Floer operator $`D_u` satisfies the semi-Fredholm estimate

$`\int (\|\partial s \xi\|^2 + \|\partial t \xi\|^2 + \|\xi\|^2) \le C_1 \left(\int \|D_u \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

over $`[a, b] \times [0, 1]` for every $`C^2` map $`\xi` of period one in $`t` vanishing for
$`s \notin (a, b)`. Then for every $`C^2` weight $`\kappa(s)` with
$`|\kappa'| \le (2 (C_1 + 1))^{-1}`, every such {lean}`η` satisfies

$`\int e^{2\kappa} (\|\partial s \eta\|^2 + \|\partial t \eta\|^2 + \|\eta\|^2) \le 8 C_1 \left(\int e^{2\kappa} \|D_u \eta\|^2 + \int_{[-T, T] \times [0, 1]} e^{2\kappa} \|\eta\|^2\right)`.
-/
theorem setIntegral_exp_mul_le_mul_setIntegral_floerLinearization_add (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u) {C₁ T : ℝ}
    (hC₁ : 0 ≤ C₁)
    (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C₁ * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) +
            ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2))
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) (hκ' : ∀ s, |deriv κ s| ≤ (2 * (C₁ + 1))⁻¹)
    {η : ℝ × ℝ → V} (hη : ContDiff ℝ 2 η) (hper : ∀ s t, η (s, t + 1) = η (s, t)) {a b : ℝ}
    (hab : a ≤ b) (hη₀ : ∀ s t, s ∉ Ioo a b → η (s, t) = 0) :
    ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, Real.exp (2 * κ z.1) *
        (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 +
          ‖η z‖ ^ 2) ≤
      8 * C₁ * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
          Real.exp (2 * κ z.1) * ‖ω.floerLinearization J Ks Kt u η z‖ ^ 2) +
        ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, Real.exp (2 * κ z.1) * ‖η z‖ ^ 2) := by
  have hε₂ : (2 * (C₁ + 1))⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hI {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      IntegrableOn f (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hξ : ContDiff ℝ 2 fun w : ℝ × ℝ ↦ Real.exp (κ w.1) • η w :=
    ((Real.contDiff_exp.comp hκ).comp contDiff_fst).smul hη
  have : Continuous fun z : ℝ × ℝ ↦ Real.exp (2 * κ z.1) := by
    have := hκ.continuous
    fun_prop
  have hηc := hη.continuous
  have hdη := hη.continuous_fderiv two_ne_zero
  have := hξ.continuous
  have hdξ := hξ.continuous_fderiv two_ne_zero
  have : 0 ≤ ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
      Real.exp (2 * κ z.1) * ‖ω.floerLinearization J Ks Kt u η z‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity
  have hY : 0 ≤ ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, Real.exp (2 * κ z.1) * ‖η z‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity
  have hW := setIntegral_sobolev_exp_smul_le ω hJ hKs hKt hu hC₁ hest hκ hκ' hη hper hab hη₀
  -- `e^{2κ}` times the energy density of `η` is at most twice that of `ξ = e^{κ} η`.
  calc _ ≤ ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
        2 * (‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Real.exp (κ w.1) • η w) z stdComplexLineImag‖ ^ 2 +
            ‖Real.exp (κ z.1) • η z‖ ^ 2) :=
        setIntegral_mono_on (hI (by fun_prop)) (hI (by fun_prop))
          (measurableSet_Icc.prod measurableSet_Icc) fun z _ ↦
            exp_mul_sobolev_le (hκ.differentiable two_ne_zero z.1).hasDerivAt
              (hη.differentiable two_ne_zero z) ((hκ' z.1).trans hε₂)
    _ ≤ _ := by
        rw [integral_const_mul]
        nlinarith [mul_nonneg hC₁ hY]

/-- *The weighted semi-Fredholm estimate along a Floer trajectory.* Let {lean}`H` be a jointly
$`C^2` Hamiltonian whose suspended vector field is globally Lipschitz, and let $`J_t(y)` be a $`C^1`
family of almost complex structures. Let $`u : \mathbb{R} \times \mathbb{R} \to V` be a $`C^1` map
along which $`J_t` is {lean}`ω`-compatible, whose loops converge uniformly to orbits {lean}`xm` at
$`-\infty` and {lean}`xp` at $`+\infty` starting at nondegenerate fixed points of the time-one map,
with $`J_t` compatible along them, while its slice defect $`\partial t u - X_{H_t}(u)` tends
uniformly to zero at both ends, as for a Floer trajectory from {lean}`xm` to {lean}`xp`. Then there
are $`\varepsilon > 0`, $`C \ge 0` and $`T` such that for every $`C^2` weight $`\kappa(s)` with
$`|\kappa'| \le \varepsilon`, every $`C^2` map $`\eta` of period one in $`t` that vanishes for
$`s \notin (a, b)` satisfies

$`\int e^{2\kappa} (\|\partial s \eta\|^2 + \|\partial t \eta\|^2 + \|\eta\|^2) \le C \left(\int e^{2\kappa} \|D_u \eta\|^2 + \int_{[-T, T] \times [0, 1]} e^{2\kappa} \|\eta\|^2\right)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`.
-/
theorem exists_pos_forall_setIntegral_exp_mul_le_mul_setIntegral_floerLinearization_add
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm Filter.atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp Filter.atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 Filter.atBot
        (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 Filter.atTop
        (Icc 0 1)) :
    ∃ ε > 0, ∃ C, 0 ≤ C ∧ ∃ T, ∀ ⦃κ : ℝ → ℝ⦄, ContDiff ℝ 2 κ → (∀ s, |deriv κ s| ≤ ε) →
      ∀ ⦃η : ℝ × ℝ → V⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, Real.exp (2 * κ z.1) *
            (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 +
              ‖η z‖ ^ 2) ≤
          C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, Real.exp (2 * κ z.1) * ‖ω.floerLinearization
            (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u η z‖ ^ 2) +
            ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, Real.exp (2 * κ z.1) * ‖η z‖ ^ 2) := by
  obtain ⟨C₁, hC₁, T, hest⟩ :=
    ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add hX hH hxm hndm hxp hndp
      hJ hJxm hJxp hu hJu huxm huxp hδm hδp
  exact ⟨(2 * (C₁ + 1))⁻¹, by positivity, 8 * C₁, by positivity, T,
    fun κ hκ hκ' η hη hper a b hab hη₀ ↦
      ω.setIntegral_exp_mul_le_mul_setIntegral_floerLinearization_add
        (J := fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
        (Kt := fun w ↦ H w.2)
        (fun _ ↦ (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
        (fun _ ↦ contDiffAt_const)
        (fun _ ↦ (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt) hu hC₁ hest hκ hκ'
        hη hper hab hη₀⟩

/-- *The weighted semi-Fredholm estimate along a Floer trajectory.* Let {lean}`H` be a jointly
$`C^2` Hamiltonian, $`J_t(y)` a $`C^1` family of almost complex structures and
$`u : \mathbb{R} \times \mathbb{R} \to V` a $`C^1` map along which $`J_t` is {lean}`ω`-compatible,
whose loops converge uniformly to continuous loops {lean}`xm` at $`-\infty` and {lean}`xp` at
$`+\infty`, with $`J_t` compatible along them, while its slice defect $`\partial t u - X_{H_t}(u)`
tends uniformly to zero at both ends, as for a Floer trajectory from {lean}`xm` to {lean}`xp`. Let
$`c : \mathbb{R} \to \mathbb{R}` be continuous, equal to {lean}`δm` for $`s \le -R` and to
{lean}`δp` for $`s \ge R`, where the end weights are such that $`S\pm_t - \delta\pm J_t(x\pm(t))`
have nondegenerate return maps, for $`S\pm_t = dX_{H_t}(x\pm(t))`; when {lean}`H`, {lean}`J` and
$`x\pm` are one-periodic in $`t`, this says that $`\delta\pm` is not an eigenvalue of the asymptotic
operator at $`x\pm`. Then there are $`C \ge 0` and $`T` such that every $`C^2` map $`\xi` of period
one in $`t` that vanishes for $`s \notin (a, b)` satisfies

$`\int (\|\partial s \xi\|^2 + \|\partial t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|D_u \xi - c(s) \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`.
For $`c = \kappa'` the operator $`D_u - \kappa'` is $`D_u` conjugated by the weight $`e^{\kappa(s)}`
({name}`floerLinearization_exp_neg_smul`), so this is the semi-Fredholm estimate of $`D_u` between
the Sobolev spaces with weight $`e^{\kappa(s)}`, whose slopes at the ends are $`\delta\pm`. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H))
    {xm xp : ℝ → V} (hxm : Continuous xm) (hxp : Continuous xp)
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm Filter.atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp Filter.atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 Filter.atBot
        (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 Filter.atTop
        (Icc 0 1))
    {c : ℝ → ℝ} (hc : Continuous c) {R δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (xm t) -
        δm • (J t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t) -
        δp • (J t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∃ T, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u ξ z - c z.1 • ξ z‖ ^ 2) +
            ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2) :=
  ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := R) u) hu hJu hc hcm hcp hH hxm hJ hJxm hdetm
    huxm hδm hH hxp hJ hJxp hdetp huxp hδp

end TauCeti.SymplecticForm
