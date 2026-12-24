/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.Precomp

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Circle diffeomorphisms act on $`H^1`: the chain rule

A fixed diffeomorphism $`\varphi` of the circle should induce a bounded isomorphism
$`u \mapsto u \circ \varphi` of every Sobolev space $`H^s` of boundary maps.
{module}`TauCeti.Analysis.Sobolev.Circle.Precomp` treats the order $`s = 0`. This file treats the
order $`s = 1`, where the new ingredient is the chain rule
$`(u \circ \varphi)' = \varphi' \cdot (u' \circ \varphi)`.

Let $`\varphi` have the lift $`F : \mathbb{R} \to \mathbb{R}`, $`F(x + T) = F(x) + T`, with
continuous derivative $`0 < c \le F' \le M`. For $`u \in H^1`, the function
$`u \circ \varphi \in H^0` has the weak derivative $`F' \cdot (u' \circ \varphi) \in H^0`: its
Fourier coefficients are $`2\pi i n/T` times those of $`u \circ \varphi`. For a Fourier monomial
$`u` this is integration by parts over a period, and it extends to all of $`H^1` because both sides
are continuous in $`u`. Hence $`u \circ \varphi \in H^1`, with
$`\|u \circ \varphi\|_{H^1} \le \sqrt{2(1 + M^2)/c}\, \|u\|_{H^1}`. The inverse of $`\varphi` has
the lift $`F^{-1}`, whose derivative lies between $`M^{-1}` and $`c^{-1}`
({name}`AddCircle.exists_inverse_of_lift`), so precomposition is a continuous linear automorphism of
$`H^1`.

## Main definitions

* {forward}`TauCeti.CircleSobolev.precompOneEquivOfLift`: for $`\varphi` with lift $`F` and
  continuous derivative $`0 < c \le F' \le M`, the continuous linear automorphism
  $`u \mapsto u \circ \varphi` of $`H^1`.

## Main statements

* {forward}`TauCeti.CircleSobolev.inclusion_precompOneEquivOfLift`: in $`H^0` it is the
  precomposition {name}`TauCeti.CircleSobolev.precompEquivOfLift`; similarly for its inverse
  ({forward}`TauCeti.CircleSobolev.inclusion_precompOneEquivOfLift_symm`).
* {forward}`TauCeti.CircleSobolev.toLpₗᵢ_derivative_precompOneEquivOfLift`: the chain rule
  $`(u \circ \varphi)' = F' \cdot (u' \circ \varphi)` almost everywhere.
* {forward}`TauCeti.CircleSobolev.norm_precompOneEquivOfLift_le`:
  $`\|u \circ \varphi\| \le \sqrt{2(1 + M^2)/c}\, \|u\|`.
* {forward}`TauCeti.CircleSobolev.precompOneEquivOfLift_symm_eq`: the inverse is precomposition with
  the inverse map of the circle, presented by any of its lifts.

## References

* J. W. Robbin and D. A. Salamon, _A construction of the Deligne–Mumford orbifold_,
  J. Eur. Math. Soc. *8* (2006), 611–699, for the Sobolev spaces of boundary maps on which
  the Hardy decompositions of cut Riemann surfaces are carried out.
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.6 (change of variables in Sobolev spaces under diffeomorphisms).
-/

public section

noncomputable section

open MeasureTheory AddCircle Complex Real
open scoped ENNReal

namespace TauCeti

namespace CircleSobolev

variable {T : ℝ} [hT : Fact (0 < T)] {φ : AddCircle T → AddCircle T}

section Lift

variable {F F' : ℝ → ℝ} {c M : ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
  (hper : ∀ x, F (x + T) = F x + T) (hφ : ∀ x : ℝ, φ x = F x) (hc : 0 < c)
  (hcF : ∀ x, c ≤ F' x) (hMF : ∀ x, F' x ≤ M) (hF'c : Continuous F')

/-- Multiplication by the derivative {lean}`F'` of the lift, on $`H^0 = L^2`. -/
private def mulDerivOfLift : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  multiplicationOperator (ContinuousMap.toLp ∞ haarAddCircle ℂ (derivOfLift hF hper hF'c))

private theorem toLpₗᵢ_mulDerivOfLift (a : CircleSobolev 0 ℂ) :
    toLpₗᵢ T (mulDerivOfLift hF hper hF'c a) =ᵐ[haarAddCircle]
      fun x ↦ derivOfLift hF hper hF'c x * toLpₗᵢ T a x := by
  filter_upwards [toLpₗᵢ_multiplicationOperator_ae
    (ContinuousMap.toLp ∞ haarAddCircle ℂ (derivOfLift hF hper hF'c)) a,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) haarAddCircle (derivOfLift hF hper hF'c)]
    with x h₁ h₂
  rw [mulDerivOfLift, h₁, h₂]

include hc hcF hMF in
private theorem norm_mulDerivOfLift_le (a : CircleSobolev 0 ℂ) :
    ‖mulDerivOfLift hF hper hF'c a‖ ≤ M * ‖a‖ := by
  rw [← (toLpₗᵢ T).norm_map, ← (toLpₗᵢ T).norm_map a]
  refine Lp.norm_le_mul_norm_of_ae_le_mul
    ((toLpₗᵢ_mulDerivOfLift hF hper hF'c a).mono fun x hx ↦ ?_)
  rw [hx, norm_mul]
  gcongr
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [derivOfLift_coe, norm_real, Real.norm_of_nonneg (hc.le.trans (hcF y))]
  exact hMF y

/-- For $`u \in H^1`, the coefficients of $`u \circ \varphi` are the Fourier coefficients of the
continuous function $`x \mapsto u(\varphi(x))`. -/
private theorem coeff_precompEquivOfLift_inclusion (a : CircleSobolev 1 ℂ) (n : ℤ) :
    (precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a)).coeff n =
      AddCircle.fourierCoeff (fun x ↦ toContinuousMap T (by norm_num) a (φ x)) n := by
  have hφc := continuous_of_lift (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt) hφ
  rw [precompEquivOfLift_apply, ← fourierCoeff_toLpₗᵢ T,
    toLpₗᵢ_precomp_inclusion (by norm_num) hφc, AddCircle.fourierCoeff_toLp]
  rfl

/-- For $`u \in H^1`, the coefficients of $`F' \cdot (u \circ \varphi)` are the Fourier coefficients
of the continuous function $`x \mapsto F'(x)\, u(\varphi(x))`. -/
private theorem coeff_mulDerivOfLift_precompEquivOfLift_inclusion (a : CircleSobolev 1 ℂ)
    (n : ℤ) :
    (mulDerivOfLift hF hper hF'c
        (precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a))).coeff n =
      AddCircle.fourierCoeff (fun x ↦ derivOfLift hF hper hF'c x * toContinuousMap T (by norm_num)
          a (φ x))
        n := by
  have hφc := continuous_of_lift (continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt) hφ
  rw [← fourierCoeff_toLpₗᵢ T, AddCircle.fourierCoeff, AddCircle.fourierCoeff]
  refine integral_congr_ae ?_
  have h := toLpₗᵢ_precomp_inclusion (s := 1) (by norm_num) hφc
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
    (map_haarAddCircle_le_of_lift hF hper hφ hc hcF) a
  filter_upwards [toLpₗᵢ_mulDerivOfLift hF hper hF'c
    (precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle
      ((toContinuousMap T (show (1 : ℝ) / 2 < 1 by norm_num) a).comp ⟨φ, hφc⟩)] with x h₁ h₂
  rw [h₁, precompEquivOfLift_apply, h, h₂]
  rfl

/-- *The weak chain rule.* For $`u \in H^1`, the Fourier coefficients of
$`F' \cdot (u' \circ \varphi)` are $`2\pi i n/T` times those of $`u \circ \varphi`. Both sides are
continuous in $`u \in H^1`, so it suffices to check this on Fourier monomials, where it is
integration by parts over one period. -/
private theorem coeff_mulDerivOfLift_precompEquivOfLift_derivative (a : CircleSobolev 1 ℂ)
    (n : ℤ) :
    (mulDerivOfLift hF hper hF'c (precompEquivOfLift hF hper hφ hc hcF hMF
        (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a))).coeff n =
      (2 * π * I * n / T : ℂ) •
        (precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a)).coeff n := by
  set P := (precompEquivOfLift hF hper hφ hc hcF hMF :
    CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ)
  have h := congr($(continuousLinearMap_ext_single
    (f := (coeffCLM n).comp ((mulDerivOfLift hF hper hF'c).comp
      (P.comp (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num)))))
    (g := (2 * π * I * n / T : ℂ) • (coeffCLM n).comp (P.comp (inclusion zero_le_one)))
    fun m x ↦ ?_) a)
  · simpa [P] using h
  have key := integral_fourier_mul_deriv_fourier_comp hF hper hF'c m n
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, coeffCLM_apply,
    derivative_single, P, ContinuousLinearEquiv.coe_coe]
  rw [← inclusion_single (zero_le_one' ℝ), coeff_mulDerivOfLift_precompEquivOfLift_inclusion,
    coeff_precompEquivOfLift_inclusion, AddCircle.fourierCoeff_eq_intervalIntegral _ n 0,
    AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  have h₁ : ∫ y in (0 : ℝ)..T,
      AddCircle.fourier (-n) (y : AddCircle T) • (derivOfLift hF hper hF'c y *
        toContinuousMap T (by norm_num) (single m ((2 * π * I * m / T : ℂ) • x) :
          CircleSobolev 1 ℂ) (φ y)) =
      (∫ y in (0 : ℝ)..T, AddCircle.fourier (-n) (y : AddCircle T) *
        ((F' y : ℂ) * (2 * π * I * m / T * AddCircle.fourier m (F y : AddCircle T)))) * x := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [toContinuousMap_single, smul_eq_mul, mul_apply,
      ContinuousMap.const_apply, derivOfLift_coe, hφ]
    ring
  have h₂ : ∫ y in (0 : ℝ)..T, AddCircle.fourier (-n) (y : AddCircle T) •
        toContinuousMap T (by norm_num) (single m x : CircleSobolev 1 ℂ) (φ y) =
      (∫ y in (0 : ℝ)..T,
          AddCircle.fourier (-n) (y : AddCircle T) * AddCircle.fourier m (F y : AddCircle T)) * x
              := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [toContinuousMap_single, smul_eq_mul, mul_apply,
      ContinuousMap.const_apply, hφ]
    ring
  rw [h₁, h₂, key]
  simp only [real_smul, smul_eq_mul]
  ring

include hF'c in
/-- For $`u \in H^1`, the coefficients of $`u \circ \varphi \in H^0` are those of an element of
$`H^1`. -/
private theorem memℓp_precompEquivOfLift_inclusion (a : CircleSobolev 1 ℂ) :
    Memℓp (fun n ↦ weight 1 n •
      (precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a)).coeff n) 2 := by
  obtain ⟨b, hb, -⟩ := exists_inclusion_eq_and_derivative_eq T _ _
    (coeff_mulDerivOfLift_precompEquivOfLift_derivative hF hper hφ hc hcF hMF hF'c a)
  have h := b.memℓp_weight_smul_coeff
  simp only [zero_add] at h
  simpa only [← hb, coeff_inclusion] using h

/-- Precomposition with {lean}`φ` on $`H^1`. -/
private def precompOne : CircleSobolev 1 ℂ →ₗ[ℂ] CircleSobolev 1 ℂ where
  toFun a := ⟨_, memℓp_precompEquivOfLift_inclusion hF hper hφ hc hcF hMF hF'c a⟩
  map_add' a b := CircleSobolev.ext (by simp)
  map_smul' z a := CircleSobolev.ext (by simp)

private theorem inclusion_precompOne (a : CircleSobolev 1 ℂ) :
    inclusion zero_le_one (precompOne hF hper hφ hc hcF hMF hF'c a) =
      precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a) :=
  CircleSobolev.ext (by simp [precompOne])

private theorem derivative_precompOne (a : CircleSobolev 1 ℂ) :
    derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) (precompOne hF hper hφ hc hcF hMF hF'c a) =
      mulDerivOfLift hF hper hF'c (precompEquivOfLift hF hper hφ hc hcF hMF
        (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a)) :=
  CircleSobolev.ext (funext fun n ↦ by
    rw [coeff_mulDerivOfLift_precompEquivOfLift_derivative, coeff_derivative]
    simp [precompOne])

/-- The norm bound $`\|u \circ \varphi\| \le \sqrt{2(1 + M^2)/c}\, \|u\|` on $`H^1`. -/
private theorem norm_precompOne_le (a : CircleSobolev 1 ℂ) :
    ‖precompOne hF hper hφ hc hcF hMF hF'c a‖ ≤ √(2 * (1 + M ^ 2) / c) * ‖a‖ := by
  have hT₀ : T / (2 * π) * (2 * π / T) = 1 := by field_simp [hT.out.ne']
  have hM : 0 ≤ M := hc.le.trans ((hcF 0).trans (hMF 0))
  have h := norm_sq_le_of_derivative T (show (0 : ℝ) + 1 = 1 by norm_num)
    (precompOne hF hper hφ hc hcF hMF hF'c a)
  rw [inclusion_precompOne, derivative_precompOne] at h
  -- `‖u ∘ φ‖_{H⁰} ≤ c^(-1/2) ‖u‖_{H¹}` and `‖F' · (u' ∘ φ)‖_{H⁰} ≤ M c^(-1/2) 2π/T ‖u‖_{H¹}`.
  have h₀ : ‖precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a)‖ ≤
      (√c)⁻¹ * ‖a‖ :=
    (norm_precompEquivOfLift_le hF hper hφ hc hcF hMF _).trans
      (mul_le_mul_of_nonneg_left (norm_inclusion_le _ a) (by positivity))
  have h₁ : ‖mulDerivOfLift hF hper hF'c (precompEquivOfLift hF hper hφ hc hcF hMF
      (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a))‖ ≤
      M * ((√c)⁻¹ * (2 * π / T * ‖a‖)) :=
    (norm_mulDerivOfLift_le hF hper hc hcF hMF hF'c _).trans (mul_le_mul_of_nonneg_left
      ((norm_precompEquivOfLift_le hF hper hφ hc hcF hMF _).trans (mul_le_mul_of_nonneg_left
        (norm_derivative_le T _ a) (by positivity))) hM)
  have hc' : ((√c)⁻¹) ^ 2 = c⁻¹ := by rw [inv_pow, Real.sq_sqrt hc.le]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg a),
    ← Real.sqrt_mul' _ (sq_nonneg _)]
  refine Real.sqrt_le_sqrt (h.trans ?_)
  calc 2 * ‖precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a)‖ ^ 2 +
        2 * (T / (2 * π)) ^ 2 * ‖mulDerivOfLift hF hper hF'c (precompEquivOfLift hF hper hφ hc
          hcF hMF (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a))‖ ^ 2
      ≤ 2 * ((√c)⁻¹ * ‖a‖) ^ 2 +
          2 * (T / (2 * π)) ^ 2 * (M * ((√c)⁻¹ * (2 * π / T * ‖a‖))) ^ 2 := by
        gcongr
    _ = 2 * (1 + M ^ 2 * (T / (2 * π) * (2 * π / T)) ^ 2) * ((√c)⁻¹) ^ 2 * ‖a‖ ^ 2 := by ring
    _ = 2 * (1 + M ^ 2) / c * ‖a‖ ^ 2 := by rw [hT₀, hc']; ring

/-- Precomposition with {lean}`φ` on $`H^1`, as a continuous linear map. -/
private def precompOneCLM : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
  (precompOne hF hper hφ hc hcF hMF hF'c).mkContinuous √(2 * (1 + M ^ 2) / c)
    (norm_precompOne_le hF hper hφ hc hcF hMF hF'c)

private theorem precompOneCLM_apply (a : CircleSobolev 1 ℂ) :
    precompOneCLM hF hper hφ hc hcF hMF hF'c a = precompOne hF hper hφ hc hcF hMF hF'c a :=
  (rfl)


private theorem inclusion_precompOneCLM (a : CircleSobolev 1 ℂ) :
    inclusion zero_le_one (precompOneCLM hF hper hφ hc hcF hMF hF'c a) =
      precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a) := by
  rw [precompOneCLM_apply, inclusion_precompOne]

section Inverse

omit hT

/-- The inverse map of the circle ({name}`AddCircle.exists_inverse_of_lift`). -/
private def invMap : AddCircle T → AddCircle T :=
  (exists_inverse_of_lift hF hper hφ hc hcF hMF).choose

/-- The inverse $`G` of the lift {lean}`F`: a lift of the inverse map of the circle, with derivative
$`(F' \circ G)^{-1}` ({name}`AddCircle.exists_inverse_of_lift`). -/
private def invLift : ℝ → ℝ :=
  (exists_inverse_of_lift hF hper hφ hc hcF hMF).choose_spec.choose

private theorem invMap_leftInverse : Function.LeftInverse (invMap hF hper hφ hc hcF hMF) φ :=
  (exists_inverse_of_lift hF hper hφ hc hcF hMF).choose_spec.choose_spec.1

private theorem invLift_add_period (y : ℝ) :
    invLift hF hper hφ hc hcF hMF (y + T) = invLift hF hper hφ hc hcF hMF y + T :=
  (exists_inverse_of_lift hF hper hφ hc hcF hMF).choose_spec.choose_spec.2.2.2.1 y

private theorem invMap_coe (y : ℝ) :
    invMap hF hper hφ hc hcF hMF y = invLift hF hper hφ hc hcF hMF y :=
  (exists_inverse_of_lift hF hper hφ hc hcF hMF).choose_spec.choose_spec.2.2.2.2.1 y

private theorem hasDerivAt_invLift (y : ℝ) :
    HasDerivAt (invLift hF hper hφ hc hcF hMF) (F' (invLift hF hper hφ hc hcF hMF y))⁻¹ y :=
  (exists_inverse_of_lift hF hper hφ hc hcF hMF).choose_spec.choose_spec.2.2.2.2.2.1 y

private theorem inv_le_inv_deriv_invLift (y : ℝ) :
    M⁻¹ ≤ (F' (invLift hF hper hφ hc hcF hMF y))⁻¹ :=
  (exists_inverse_of_lift hF hper hφ hc hcF hMF).choose_spec.choose_spec.2.2.2.2.2.2.1 y

private theorem inv_deriv_invLift_le (y : ℝ) : (F' (invLift hF hper hφ hc hcF hMF y))⁻¹ ≤ c⁻¹ :=
  (exists_inverse_of_lift hF hper hφ hc hcF hMF).choose_spec.choose_spec.2.2.2.2.2.2.2 y

include hc hcF hMF in
private theorem inv_pos_of_lift : 0 < M⁻¹ :=
  inv_pos.2 (hc.trans_le ((hcF 0).trans (hMF 0)))

include hF'c in
private theorem continuous_inv_deriv_invLift :
    Continuous fun y ↦ (F' (invLift hF hper hφ hc hcF hMF y))⁻¹ :=
  (hF'c.comp (continuous_iff_continuousAt.2 fun y ↦
    (hasDerivAt_invLift hF hper hφ hc hcF hMF y).continuousAt)).inv₀
    fun _ ↦ (hc.trans_le (hcF _)).ne'

end Inverse

/-- Precomposition with the inverse map of the circle on $`H^1`. -/
private def precompOneInvCLM : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ :=
  precompOneCLM (hasDerivAt_invLift hF hper hφ hc hcF hMF)
    (invLift_add_period hF hper hφ hc hcF hMF) (invMap_coe hF hper hφ hc hcF hMF)
    (inv_pos_of_lift hc hcF hMF) (inv_le_inv_deriv_invLift hF hper hφ hc hcF hMF)
    (inv_deriv_invLift_le hF hper hφ hc hcF hMF)
    (continuous_inv_deriv_invLift hF hper hφ hc hcF hMF hF'c)

private theorem precompOneInvCLM_apply (a : CircleSobolev 1 ℂ) :
    precompOneInvCLM hF hper hφ hc hcF hMF hF'c a =
      precompOne (hasDerivAt_invLift hF hper hφ hc hcF hMF)
        (invLift_add_period hF hper hφ hc hcF hMF) (invMap_coe hF hper hφ hc hcF hMF)
        (inv_pos_of_lift hc hcF hMF) (inv_le_inv_deriv_invLift hF hper hφ hc hcF hMF)
        (inv_deriv_invLift_le hF hper hφ hc hcF hMF)
        (continuous_inv_deriv_invLift hF hper hφ hc hcF hMF hF'c) a :=
  (rfl)

private theorem inclusion_precompOneInvCLM (a : CircleSobolev 1 ℂ) :
    inclusion zero_le_one (precompOneInvCLM hF hper hφ hc hcF hMF hF'c a) =
      (precompEquivOfLift hF hper hφ hc hcF hMF).symm (inclusion zero_le_one a) := by
  rw [precompEquivOfLift_symm_eq hF hper hφ hc hcF hMF (hasDerivAt_invLift hF hper hφ hc hcF hMF)
      (invLift_add_period hF hper hφ hc hcF hMF) (invMap_coe hF hper hφ hc hcF hMF)
      (inv_pos_of_lift hc hcF hMF) (inv_le_inv_deriv_invLift hF hper hφ hc hcF hMF)
      (inv_deriv_invLift_le hF hper hφ hc hcF hMF)
      (invMap_leftInverse hF hper hφ hc hcF hMF), precompOneInvCLM_apply, inclusion_precompOne]

/-- *Circle diffeomorphisms act on $`H^1`.* Let {lean}`φ` be the map of the circle with lift
{lean}`F`, so that $`F(x + T) = F(x) + T` and $`\varphi x = F x`, and suppose that {lean}`F` has a
continuous derivative with $`0 < c \le F' \le M`. Then $`u \mapsto u \circ \varphi` is a continuous
linear automorphism of $`H^1`, whose inverse is precomposition with the inverse map of the circle.
-/
def precompOneEquivOfLift : CircleSobolev 1 ℂ ≃L[ℂ] CircleSobolev 1 ℂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (precompOneCLM hF hper hφ hc hcF hMF hF'c)
    (precompOneInvCLM hF hper hφ hc hcF hMF hF'c)
    (ContinuousLinearMap.ext fun a ↦ inclusion_injective zero_le_one (by
      rw [ContinuousLinearMap.comp_apply, inclusion_precompOneCLM, inclusion_precompOneInvCLM]
      exact (precompEquivOfLift hF hper hφ hc hcF hMF).apply_symm_apply _))
    (ContinuousLinearMap.ext fun a ↦ inclusion_injective zero_le_one (by
      rw [ContinuousLinearMap.comp_apply, inclusion_precompOneInvCLM, inclusion_precompOneCLM]
      exact (precompEquivOfLift hF hper hφ hc hcF hMF).symm_apply_apply _))

/-- In $`H^0`, precomposition on $`H^1` is the precomposition {name}`precompEquivOfLift`: the
inclusion of $`u \circ \varphi` into $`H^0` is the precomposition of the inclusion of $`u`. -/
@[simp]
theorem inclusion_precompOneEquivOfLift (a : CircleSobolev 1 ℂ) :
    inclusion zero_le_one (precompOneEquivOfLift hF hper hφ hc hcF hMF hF'c a) =
      precompEquivOfLift hF hper hφ hc hcF hMF (inclusion zero_le_one a) :=
  inclusion_precompOneCLM hF hper hφ hc hcF hMF hF'c a

/-- In $`H^0`, the inverse of precomposition on $`H^1` is the inverse of {name}`precompEquivOfLift`.
-/
@[simp]
theorem inclusion_precompOneEquivOfLift_symm (a : CircleSobolev 1 ℂ) :
    inclusion zero_le_one ((precompOneEquivOfLift hF hper hφ hc hcF hMF hF'c).symm a) =
      (precompEquivOfLift hF hper hφ hc hcF hMF).symm (inclusion zero_le_one a) :=
  inclusion_precompOneInvCLM hF hper hφ hc hcF hMF hF'c a

/-- The inverse of {name}`precompOneEquivOfLift` is {name}`precompOneEquivOfLift` for the inverse
map {lean}`ψ` of the circle, presented by any lift {lean}`G` of {lean}`ψ` with continuous derivative
between two positive constants. -/
theorem precompOneEquivOfLift_symm_eq {ψ : AddCircle T → AddCircle T} {G G' : ℝ → ℝ}
    {c' M' : ℝ} (hG : ∀ x, HasDerivAt G (G' x) x) (hperG : ∀ x, G (x + T) = G x + T)
    (hψ : ∀ x : ℝ, ψ x = G x) (hc' : 0 < c') (hcG : ∀ x, c' ≤ G' x) (hMG : ∀ x, G' x ≤ M')
    (hG'c : Continuous G') (hψφ : Function.LeftInverse ψ φ) :
    (precompOneEquivOfLift hF hper hφ hc hcF hMF hF'c).symm =
      precompOneEquivOfLift hG hperG hψ hc' hcG hMG hG'c :=
  ContinuousLinearEquiv.ext <| funext fun a ↦ inclusion_injective zero_le_one (by
    rw [inclusion_precompOneEquivOfLift_symm, inclusion_precompOneEquivOfLift,
      precompEquivOfLift_symm_eq hF hper hφ hc hcF hMF hG hperG hψ hc' hcG hMG hψφ])

private theorem precompOneEquivOfLift_apply (a : CircleSobolev 1 ℂ) :
    precompOneEquivOfLift hF hper hφ hc hcF hMF hF'c a = precompOne hF hper hφ hc hcF hMF hF'c a :=
  (rfl)

private theorem precompOneEquivOfLift_symm_apply (a : CircleSobolev 1 ℂ) :
    (precompOneEquivOfLift hF hper hφ hc hcF hMF hF'c).symm a =
      precompOneInvCLM hF hper hφ hc hcF hMF hF'c a :=
  (rfl)

/-- *The chain rule.* For $`u \in H^1`, the derivative of $`u \circ \varphi` is
$`F' \cdot (u' \circ \varphi)` almost everywhere, where {lean}`f'` is the function {lean}`F'`
regarded on the circle. -/
theorem toLpₗᵢ_derivative_precompOneEquivOfLift {f' : AddCircle T → ℝ}
    (hf' : ∀ x : ℝ, f' x = F' x) (a : CircleSobolev 1 ℂ) :
    toLpₗᵢ T (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num)
        (precompOneEquivOfLift hF hper hφ hc hcF hMF hF'c a)) =ᵐ[haarAddCircle]
      fun x ↦ (f' x : ℂ) * toLpₗᵢ T (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a) (φ x) := by
  rw [precompOneEquivOfLift_apply, derivative_precompOne]
  filter_upwards [toLpₗᵢ_mulDerivOfLift hF hper hF'c (precompEquivOfLift hF hper hφ hc hcF hMF
    (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a)),
    toLpₗᵢ_precompEquivOfLift hF hper hφ hc hcF hMF
      (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a)] with x h₁ h₂
  rw [h₁, h₂]
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [Function.comp_apply, derivOfLift_coe, ← hf']

/-- The norm of precomposition with a circle diffeomorphism on $`H^1`:
$`\|u \circ \varphi\| \le \sqrt{2(1 + M^2)/c}\, \|u\|`. -/
theorem norm_precompOneEquivOfLift_le (a : CircleSobolev 1 ℂ) :
    ‖precompOneEquivOfLift hF hper hφ hc hcF hMF hF'c a‖ ≤ √(2 * (1 + M ^ 2) / c) * ‖a‖ := by
  rw [precompOneEquivOfLift_apply]
  exact norm_precompOne_le hF hper hφ hc hcF hMF hF'c a

/-- The norm of the inverse of precomposition with a circle diffeomorphism on $`H^1`:
$`\|u \circ \varphi^{-1}\| \le \sqrt{2(1 + c^{-2}) M}\, \|u\|`. -/
theorem norm_precompOneEquivOfLift_symm_le (a : CircleSobolev 1 ℂ) :
    ‖(precompOneEquivOfLift hF hper hφ hc hcF hMF hF'c).symm a‖ ≤
      √(2 * (1 + c⁻¹ ^ 2) * M) * ‖a‖ := by
  rw [precompOneEquivOfLift_symm_apply, precompOneInvCLM_apply,
    show 2 * (1 + c⁻¹ ^ 2) * M = 2 * (1 + c⁻¹ ^ 2) / M⁻¹ by rw [div_inv_eq_mul]]
  exact norm_precompOne_le (hasDerivAt_invLift hF hper hφ hc hcF hMF)
    (invLift_add_period hF hper hφ hc hcF hMF) (invMap_coe hF hper hφ hc hcF hMF)
    (inv_pos_of_lift hc hcF hMF) (inv_le_inv_deriv_invLift hF hper hφ hc hcF hMF)
    (inv_deriv_invLift_le hF hper hφ hc hcF hMF)
    (continuous_inv_deriv_invLift hF hper hφ hc hcF hMF hF'c) a

end Lift

end CircleSobolev

end TauCeti
