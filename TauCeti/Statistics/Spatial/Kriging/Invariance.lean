/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Universal
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariances of kriging and exact interpolation

This file shows that the best linear unbiased predictors of universal kriging do not change when the
residual field is scaled or when all sites are translated, and that kriging interpolates the data
exactly. Write $`\mathbf{K} = \operatorname{obsCov}(P, \varepsilon, x)`,
$`\mathbf{k} = \operatorname{crossCov}(P, \varepsilon, x, x_0)` and
$`\mathbf{F} = \operatorname{designMatrix}(f, x)`, and write $`e_i`, that is {name}`Pi.single`
applied to $`i` and $`1`, for the $`i`-th unit vector.

## Main statements

* {forward}`TauCeti.isBLUP_const_mul_iff`: the field $`c\varepsilon` with $`c \ne 0` has the same
  best linear unbiased predictors as $`\varepsilon`, and for weights with $`\mathbf{F}^Tw = f(x_0)`
  the mean squared error is multiplied by $`c^2` ({forward}`TauCeti.ukMSE_const_mul`). No
  integrability and no centring of $`\varepsilon` is needed: the error for $`c\varepsilon` at the
  trend parameter $`c\beta` is $`c` times the error for $`\varepsilon` at $`\beta`
  ({forward}`TauCeti.ukMSE_const_mul_smul`, {forward}`TauCeti.isUnbiasedPredictor_const_mul_iff`).
* {forward}`TauCeti.isBLUP_add_iff`: for a centred second-order residual field $`\varepsilon` whose
  covariance is invariant under the translation by $`h`, if $`f(t + h) = M f(t)` with $`M`
  invertible, the translation of all sites by $`h` changes neither the best linear unbiased
  predictors nor their mean squared errors.
* {forward}`TauCeti.isBestAffinePredictor_single`: at a data site $`x_0 = x_i` the observation
  $`Z(x_i)` is a best affine predictor with mean squared error $`0`, and for nonsingular
  $`\mathbf{K}` it is the only one ({forward}`TauCeti.isBestAffinePredictor_single_one`,
  {forward}`TauCeti.affineMSE_single_one_eq_zero`,
  {forward}`TauCeti.isBestAffinePredictor_single_iff`).
* {forward}`TauCeti.isBLUP_single`: at a data site the weights $`e_i` give a best linear unbiased
  predictor with mean squared error $`0`, and for nonsingular $`\mathbf{K}` they are the only ones
  ({forward}`TauCeti.isBLUP_single_one`, {forward}`TauCeti.ukMSE_single_one_eq_zero`,
  {forward}`TauCeti.isBLUP_single_iff`).

## References

* J.-P. Chilès and P. Delfiner, _Geostatistics: Modeling Spatial Uncertainty_, 2nd ed., Wiley
  Series in Probability and Statistics, Wiley, 2012, p. 153.
* C. Gaetan and X. Guyon, _Spatial Statistics and Modeling_, Springer Series in Statistics,
  Springer, 2010, p. 45.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω] {p : ℕ}

variable [Fintype ι] {P : Measure Ω}

/-! ### Exact interpolation -/

/-- The weights $`e_i` predict the observation $`Y_i` itself with mean squared error $`0`. -/
@[simp]
theorem affineMSE_single_one_eq_zero [DecidableEq ι] (P : Measure Ω) (Y : ι → Ω → ℝ) (i : ι) :
    affineMSE P Y (Y i) 0 (Pi.single i 1) = 0 := by
  simp [affineMSE_def, Pi.single_apply]

/-- The observation $`Y_i` is a best affine predictor of itself. -/
theorem isBestAffinePredictor_single_one [DecidableEq ι] (P : Measure Ω) (Y : ι → Ω → ℝ)
    (i : ι) : IsBestAffinePredictor P Y (Y i) 0 (Pi.single i 1) :=
  isBestAffinePredictor_iff_forall_le.2 fun _ _ ↦ by
  rw [affineMSE_single_one_eq_zero, affineMSE_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For a nonsingular $`\mathbf{K}`, the observation $`Z(x_i)` is the only best affine predictor of
$`Z(x_i)`: $`c + w^T\mathbf{Z}` is best if and only if $`c = 0` and $`w = e_i`. -/
theorem isBestAffinePredictor_single_iff [DecidableEq ι] [IsProbabilityMeasure P]
    {Z : T → Ω → ℝ} (y : ι → T) (hZ : IsSecondOrderField Z P) (i : ι)
    (hK : IsUnit (obsCov P Z y).det) (c : ℝ) (w : ι → ℝ) :
    IsBestAffinePredictor P (fun j ↦ Z (y j)) (Z (y i)) c w ↔ c = 0 ∧ w = Pi.single i 1 := by
  have hcol : obsCov P Z y *ᵥ Pi.single i 1 = crossCov P Z y (y i) := by
    ext j
    simp
  have hinj := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hK)
  rw [isBestAffinePredictor_iff y (y i) hZ c w]
  constructor
  · rintro ⟨hw, rfl⟩
    obtain rfl : w = Pi.single i 1 := hinj (hw.trans hcol.symm)
    simp
  · rintro ⟨rfl, rfl⟩
    exact ⟨hcol, by simp⟩

/-- *Exact interpolation, simple kriging*: at a data site the observation itself is a best
affine predictor, with mean squared error $`0`; for nonsingular $`\mathbf{K}` it is the only one. -/
theorem isBestAffinePredictor_single [DecidableEq ι] [IsProbabilityMeasure P] {Z : T → Ω → ℝ}
    (y : ι → T) (hZ : IsSecondOrderField Z P) (i : ι) :
    IsBestAffinePredictor P (fun j ↦ Z (y j)) (Z (y i)) 0 (Pi.single i 1) ∧
      affineMSE P (fun j ↦ Z (y j)) (Z (y i)) 0 (Pi.single i 1) = 0 ∧
      (IsUnit (obsCov P Z y).det → ∀ c w,
        IsBestAffinePredictor P (fun j ↦ Z (y j)) (Z (y i)) c w ↔
          c = 0 ∧ w = Pi.single i 1) :=
  ⟨isBestAffinePredictor_single_one P _ i, affineMSE_single_one_eq_zero P _ i,
    isBestAffinePredictor_single_iff y hZ i⟩

/-- At a data site $`x_0 = x_i` the weights $`e_i` have mean squared error $`0` at every {lean}`β`.
-/
@[simp]
theorem ukMSE_single_one_eq_zero [DecidableEq ι] (P : Measure Ω) (ε : T → Ω → ℝ)
    (f : T → Fin p → ℝ) (y : ι → T) (i : ι) (β : Fin p → ℝ) :
    ukMSE P ε f y (y i) β 0 (Pi.single i 1) = 0 := by
  rw [ukMSE_eq_affineMSE]
  exact affineMSE_single_one_eq_zero P (fun j ω ↦ f (y j) ⬝ᵥ β + ε (y j) ω) i

/-- At a data site $`x_0 = x_i` the weights $`e_i` give a best linear unbiased predictor. -/
theorem isBLUP_single_one [DecidableEq ι] (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ)
    (y : ι → T) (i : ι) : IsBLUP P ε f y (y i) (Pi.single i 1) := by
  refine isBLUP_iff_isUnbiasedPredictor_and_forall_le.2
    ⟨isUnbiasedPredictor_iff_forall_integral_eq_zero.2 fun β ↦ ?_, fun _ _ _ β ↦ ?_⟩
  · simp [Pi.single_apply]
  · rw [ukMSE_single_one_eq_zero, ukMSE_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For a second-order residual field with nonsingular $`\mathbf{K}`, at a data site $`x_0 = x_i`
the weights $`e_i` are the only weights of a best linear unbiased predictor. -/
theorem isBLUP_single_iff [DecidableEq ι] [IsFiniteMeasure P] {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} (y : ι → T) (hε : IsSecondOrderField ε P) (i : ι)
    (hK : IsUnit (obsCov P ε y).det) (w : ι → ℝ) :
    IsBLUP P ε f y (y i) w ↔ w = Pi.single i 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isBLUP_single_one P ε f y i⟩
  -- At `β = 0` the uniqueness of the best linear unbiased predictor gives
  -- `∑ wⱼ ε(xⱼ) = ∑ (eᵢ)ⱼ ε(xⱼ)` almost surely, and `(w − eᵢ)ᵀ𝐊(w − eᵢ)` is the variance of the
  -- difference.
  have hX := IsBLUP.ae_eq y (y i) hε h (isBLUP_single_one P ε f y i) 0
  simp only [dotProduct_zero, zero_add] at hX
  have hd : (fun ω ↦ ∑ j, w j * ε (y j) ω - ∑ j, (Pi.single i 1 : ι → ℝ) j * ε (y j) ω)
      =ᵐ[P] 0 := by
    filter_upwards [hX] with ω hω
    rw [hω, sub_self, Pi.zero_apply]
  have hq : star (w - Pi.single i 1) ⬝ᵥ obsCov P ε y *ᵥ (w - Pi.single i 1) = 0 := by
    rw [star_trivial, dotProduct_obsCov_mulVec hε]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [variance_congr hd, variance_zero]
  by_contra hne
  exact ((posDef_obsCov_of_isUnit_det hε y hK).dotProduct_mulVec_pos
    (sub_ne_zero.2 hne)).ne' hq

/-- *Exact interpolation, universal kriging*: at a data site the observation itself is a best linear
unbiased predictor, with mean squared error $`0`; for nonsingular $`\mathbf{K}` it is the only one.
-/
theorem isBLUP_single [DecidableEq ι] [IsFiniteMeasure P] {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} (y : ι → T) (hε : IsSecondOrderField ε P) (i : ι) :
    IsBLUP P ε f y (y i) (Pi.single i 1) ∧
      (∀ β, ukMSE P ε f y (y i) β 0 (Pi.single i 1) = 0) ∧
      (IsUnit (obsCov P ε y).det → ∀ w, IsBLUP P ε f y (y i) w ↔ w = Pi.single i 1) :=
  ⟨isBLUP_single_one P ε f y i, ukMSE_single_one_eq_zero P ε f y i,
    isBLUP_single_iff y hε i⟩

/-- At the sites `0, 0.3, 0.7, 1.2` with `f(t) = (1, t)` and `x₀ = 0.7`, the third site, the
weights `Pi.single 2 1` give a best linear unbiased predictor with mean squared error `0`. -/
example {P : Measure Ω} [IsFiniteMeasure P] {ε : ℝ → Ω → ℝ} (hε : IsSecondOrderField ε P) :
    IsBLUP P ε (fun t ↦ ![1, t]) ![0, 0.3, 0.7, 1.2] 0.7 (Pi.single 2 1) ∧
      ∀ β, ukMSE P ε (fun t ↦ ![1, t]) ![0, 0.3, 0.7, 1.2] 0.7 β 0 (Pi.single 2 1) = 0 :=
  let h := isBLUP_single (f := fun t ↦ ![1, t]) ![(0 : ℝ), 0.3, 0.7, 1.2] hε (2 : Fin 4)
  ⟨h.1, h.2.1⟩

/-! ### Scaling -/

omit [MeasurableSpace Ω] in
/-- The error of $`c'' + \sum_j w_j Z_\beta(x_j)` for the residual field $`c\varepsilon`, at the
trend parameter $`c\beta` and the intercept $`cc'`, is {lean}`c` times the error for {lean}`ε` at
{lean}`β` and {lean}`c'`. -/
private theorem ukError_const_mul (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (y : ι → T)
    (y₀ : T) (c : ℝ) (β : Fin p → ℝ) (c' : ℝ) (w : ι → ℝ) (ω : Ω) :
    f y₀ ⬝ᵥ (c • β) + c * ε y₀ ω - c * c' - ∑ j, w j * (f (y j) ⬝ᵥ (c • β) + c * ε (y j) ω) =
      c * (f y₀ ⬝ᵥ β + ε y₀ ω - c' - ∑ j, w j * (f (y j) ⬝ᵥ β + ε (y j) ω)) := by
  have hs : ∑ j, w j * (f (y j) ⬝ᵥ (c • β) + c * ε (y j) ω) =
      c * ∑ j, w j * (f (y j) ⬝ᵥ β + ε (y j) ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    ring
  rw [hs, dotProduct_smul, smul_eq_mul]
  ring

/-- The residual field $`c\varepsilon` at the trend parameter $`c\beta` and the intercept $`cc'` has
$`c^2` times the mean squared error of {lean}`ε` at {lean}`β` and {lean}`c'`. -/
theorem ukMSE_const_mul_smul (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (y : ι → T)
    (y₀ : T) (c : ℝ) (β : Fin p → ℝ) (c' : ℝ) (w : ι → ℝ) :
    ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ (c • β) (c * c') w =
      c ^ 2 * ukMSE P ε f y y₀ β c' w := by
  rw [ukMSE_def, ukMSE_def, ← integral_const_mul]
  congr 1
  funext ω
  rw [ukError_const_mul]
  ring

/-- For weights with $`\mathbf{F}^Tw = f(x_0)`, the field $`c\varepsilon` multiplies the mean
squared error by $`c^2`. -/
theorem ukMSE_const_mul (ε : T → Ω → ℝ) {f : T → Fin p → ℝ} {y : ι → T} {y₀ : T} (c : ℝ)
    {w : ι → ℝ} (hw : (designMatrix f y)ᵀ *ᵥ w = f y₀) (β : Fin p → ℝ) :
    ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ β 0 w = c ^ 2 * ukMSE P ε f y y₀ β 0 w := by
  have h1 := ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P (fun t ω ↦ c * ε t ω) hw
  have h2 := ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hw
  have h := ukMSE_const_mul_smul P ε f y y₀ c 0 0 w
  rw [smul_zero, mul_zero] at h
  rw [h1 β, h2 β, ← h1 0, ← h2 0, h]

/-- For $`c \ne 0`, $`cc' + \sum_j w_j Z_\beta(x_j)` is an unbiased predictor for the residual field
$`c\varepsilon` if and only if $`c' + \sum_j w_j Z_\beta(x_j)` is one for {lean}`ε`. -/
theorem isUnbiasedPredictor_const_mul_iff {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} {y : ι → T}
    {y₀ : T} {c : ℝ} (hc0 : c ≠ 0) (c' : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P (fun t ω ↦ c * ε t ω) f y y₀ (c * c') w ↔
      IsUnbiasedPredictor P ε f y y₀ c' w := by
  simp only [isUnbiasedPredictor_iff_forall_integral_eq_zero]
  constructor
  · intro h β
    simpa only [ukError_const_mul, integral_const_mul, mul_eq_zero, hc0, false_or] using
      h (c • β)
  · intro h β
    obtain ⟨γ, rfl⟩ : ∃ γ, β = c • γ :=
      ⟨c⁻¹ • β, by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
    simp only [ukError_const_mul, integral_const_mul, h γ, mul_zero]

/-- *Scaling*: multiplying the residual field by $`c \ne 0` (the covariance by $`c^2 > 0`)
leaves the best linear unbiased predictors unchanged and multiplies the mean squared error of
the weights with $`\mathbf{F}^Tw = f(x_0)` by $`c^2`. -/
theorem isBLUP_const_mul_iff {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} (y : ι → T) (y₀ : T) {c : ℝ}
    (hc0 : c ≠ 0) (w : ι → ℝ) :
    (IsBLUP P (fun t ω ↦ c * ε t ω) f y y₀ w ↔ IsBLUP P ε f y y₀ w) ∧
      ((designMatrix f y)ᵀ *ᵥ w = f y₀ → ∀ β,
        ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ β 0 w = c ^ 2 * ukMSE P ε f y y₀ β 0 w) := by
  refine ⟨?_, fun hw β ↦ ukMSE_const_mul ε c hw β⟩
  have hc2 : 0 < c ^ 2 := by positivity
  have hU (c' : ℝ) (w' : ι → ℝ) := isUnbiasedPredictor_const_mul_iff (P := P) (ε := ε) (f := f)
    (y := y) (y₀ := y₀) hc0 c' w'
  have h0 (β : Fin p → ℝ) :
      ukMSE P (fun t ω ↦ c * ε t ω) f y y₀ (c • β) 0 w = c ^ 2 * ukMSE P ε f y y₀ β 0 w := by
    rw [← ukMSE_const_mul_smul, mul_zero]
  have hsurj (β : Fin p → ℝ) : ∃ γ, β = c • γ :=
    ⟨c⁻¹ • β, by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
  simp only [isBLUP_iff_isUnbiasedPredictor_and_forall_le]
  refine and_congr (by simpa only [mul_zero] using hU 0 w)
    ⟨fun h c' w' hu β ↦ ?_, fun h c'' w' hu β ↦ ?_⟩
  · have := h (c * c') w' ((hU c' w').2 hu) (c • β)
    rwa [h0, ukMSE_const_mul_smul, mul_le_mul_iff_right₀ hc2] at this
  · obtain ⟨γ, rfl⟩ := hsurj β
    obtain ⟨c', rfl⟩ : ∃ c', c'' = c * c' := ⟨c⁻¹ * c'', by rw [mul_inv_cancel_left₀ hc0]⟩
    rw [h0, ukMSE_const_mul_smul, mul_le_mul_iff_right₀ hc2]
    exact h c' w' ((hU c' w').1 hu) γ

/-! ### Translation -/

/-- *Translation invariance*: for a centred second-order residual field whose covariance is
invariant under the translation by {lean}`h`, if the span of the regressors is invariant too
($`f(t + h) = M f(t)` with {lean}`M` invertible), translating all sites by {lean}`h` leaves the best
linear unbiased predictors and their mean squared errors unchanged. -/
theorem isBLUP_add_iff {G : Type*} [Add G] [IsFiniteMeasure P] (x : ι → G) (x₀ : G)
    {ε : G → Ω → ℝ} {f : G → Fin p → ℝ} (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (h : G) (hcov : ∀ s t, cov[ε (s + h), ε (t + h); P] = cov[ε s, ε t; P])
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsUnit M.det) (hf : ∀ t, f (t + h) = M *ᵥ f t)
    (w : ι → ℝ) :
    (IsBLUP P ε f (fun i ↦ x i + h) (x₀ + h) w ↔ IsBLUP P ε f x x₀ w) ∧
      (IsBLUP P ε f x x₀ w →
        ∀ β, ukMSE P ε f (fun i ↦ x i + h) (x₀ + h) β 0 w = ukMSE P ε f x x₀ β 0 w) := by
  rcases eq_zero_or_neZero P with rfl | hP
  · -- under the zero measure every mean squared error is `0` and every weight vector is best
    have hz (x : ι → G) (x₀ : G) (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
        ukMSE (0 : Measure Ω) ε f x x₀ β c w = 0 := by
      rw [ukMSE_def, integral_zero_measure]
    have hB (x : ι → G) (x₀ : G) : IsBLUP (0 : Measure Ω) ε f x x₀ w :=
      isBLUP_iff_isUnbiasedPredictor_and_forall_le.2
        ⟨isUnbiasedPredictor_iff_forall_integral_eq_zero.2 fun _ ↦ integral_zero_measure _,
          fun _ _ _ _ ↦ by rw [hz, hz]⟩
    exact ⟨iff_of_true (hB _ _) (hB _ _), fun _ _ ↦ by rw [hz, hz]⟩
  have hMu : IsUnit M := (isUnit_iff_isUnit_det M).2 hM
  have hFw : (designMatrix f (fun i ↦ x i + h))ᵀ *ᵥ w = f (x₀ + h) ↔
      (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
    rw [designMatrix_add_const hf, transpose_mul, transpose_transpose, ← mulVec_mulVec, hf]
    exact (mulVec_injective_iff_isUnit.2 hMu).eq_iff
  refine ⟨?_, fun hB β ↦ ?_⟩
  · rw [isBLUP_iff _ _ hε hc, isBLUP_iff x x₀ hε hc, obsCov_add_const hcov,
      crossCov_add_const hcov, hFw, designMatrix_add_const hf]
    constructor
    · rintro ⟨μ, hμ, hw⟩
      exact ⟨Mᵀ *ᵥ μ, by rwa [mulVec_mulVec], hw⟩
    · rintro ⟨μ, hμ, hw⟩
      obtain ⟨ν, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_transpose _).2 hMu) μ
      exact ⟨ν, by rwa [← mulVec_mulVec], hw⟩
  · have hw := ((isUnbiasedPredictor_iff x x₀ hε hc 0 w).1 hB.isUnbiasedPredictor).2
    have hvar : Var[ε (x₀ + h); P] = Var[ε x₀; P] := by
      rw [← covariance_self (hε.memLp (x₀ + h)).aemeasurable,
        ← covariance_self (hε.memLp x₀).aemeasurable, hcov]
    rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε (hFw.2 hw),
      ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hw,
      affineMSE_zero_eq_of_integral_eq_zero (fun i ↦ x i + h) (x₀ + h) hε hc,
      affineMSE_zero_eq_of_integral_eq_zero x x₀ hε hc, obsCov_add_const hcov,
      crossCov_add_const hcov, hvar]

end TauCeti
