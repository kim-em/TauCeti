/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L2Space.RealQuadratic
public import TauCeti.MeasureTheory.Integral.Bochner.Finset
public import TauCeti.Probability.Moments.Covariance.Observations
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Simple kriging: best affine prediction from finitely many observations

This file treats the prediction of a square-integrable random variable $`\psi` by an affine
combination $`c + \sum_i w_i Y_i` of finitely many square-integrable observations, when the means
and covariances are known. For a random field $`Z : T \to \Omega \to \mathbb{R}` observed at sites
$`x : \iota \to T`, with predictand $`Z x_0`, write $`\mathbf{K} = \operatorname{obsCov}(P, Z, x)`
for the covariance matrix of the observations, $`\mathbf{k} = \operatorname{crossCov}(P, Z, x, x_0)`
for their covariances with the predictand, $`k_0 = \operatorname{Var} Z(x_0)` and $`\mathbf{m}` for
the vector of means.

## Main definitions

* {forward}`TauCeti.affineMSE` applied to $`P`, $`Y`, $`\psi`, $`c`, $`w`: the mean squared
  error $`E(\psi - c - \sum_i w_i Y_i)^2`.
* {forward}`TauCeti.IsBestAffinePredictor` applied to $`P`, $`Y`, $`\psi`, $`c`, $`w`:
  $`c + \sum_i w_i Y_i` has least mean squared error among all affine predictors of $`\psi`.
* {forward}`TauCeti.bestAffineWeights` applied to $`P`, $`Y`, $`\psi`: a chosen best affine
  predictor (intercept and weights), and {forward}`TauCeti.predictionError` applied to $`P`,
  $`Y`, $`\psi`: its error $`\psi - c - \sum_i w_i Y_i`.
* {forward}`TauCeti.crossCov` applied to $`P`, $`Z`, $`x`, $`x_0`: the vector $`\mathbf{k}`; the
  matrix $`\mathbf{K}` is
  {name}`TauCeti.obsCov` applied to $`P`, $`Z`, $`x`, from
  {module}`TauCeti.Probability.Moments.Covariance.Observations`.

## Main results

* {forward}`TauCeti.affineMSE_smul_measure`,
  {forward}`TauCeti.isBestAffinePredictor_smul_measure_iff`: scaling the measure scales the mean
  squared error and, for a positive finite factor, preserves the best affine predictors.
* {forward}`TauCeti.affineMSE_eq`:
  $`E(Z(x_0) - c - w^T\mathbf{Z})^2 = (m(x_0) - c - w^T\mathbf{m})^2 + k_0 - 2w^T\mathbf{k} + w^T\mathbf{K}w`.
* {forward}`TauCeti.exists_obsCov_mulVec_eq_crossCov`: $`\mathbf{k}` lies in the column space of
  $`\mathbf{K}`, whatever the rank of $`\mathbf{K}`.
* {forward}`TauCeti.isBestAffinePredictor_iff`: $`(c, w)` is best if and only if
  $`\mathbf{K}w = \mathbf{k}` and $`c = m(x_0) - w^T\mathbf{m}`;
  {forward}`TauCeti.isBestAffinePredictor_iff_of_memLp` is the same characterization for arbitrary
  square-integrable observations $`Y` and predictand $`\psi`.
* {forward}`TauCeti.exists_isBestAffinePredictor`, {forward}`TauCeti.IsBestAffinePredictor.ae_eq`: a
  best affine predictor exists, and any two agree almost surely, for every covariance matrix;
  {forward}`TauCeti.exists_isBestAffinePredictor_of_memLp` gives existence for general $`Y` and
  $`\psi`.
* {forward}`TauCeti.isBestAffinePredictor_bestAffineWeights`,
  {forward}`TauCeti.integral_predictionError`: the chosen predictor is best, and its error has mean
  zero; under $`P` its error has mean square at most that of the predictor chosen under any other
  law ({forward}`TauCeti.integral_predictionError_sq_le`).
* {forward}`TauCeti.exists_predictionError_eq_add_sum`: for centred variables the error of the
  chosen predictor is a combination $`\psi + \sum_i c_i Y_i`.
* {forward}`TauCeti.IsBestAffinePredictor.integral_mul_eq_zero`,
  {forward}`TauCeti.integral_predictionError_mul`: the normal equations, the error of a best affine
  predictor is orthogonal to every affine combination of the observations; for centred variables
  the intercept is zero ({forward}`TauCeti.IsBestAffinePredictor.eq_zero_of_integral_eq_zero`).
* {forward}`TauCeti.isBestAffinePredictor_simpleKriging`: for nonsingular $`\mathbf{K}` the best
  affine predictor is $`m(x_0) + \mathbf{k}^T\mathbf{K}^{-1}(\mathbf{Z} - \mathbf{m})`, with mean
  squared error the simple kriging variance $`k_0 - \mathbf{k}^T\mathbf{K}^{-1}\mathbf{k} \le k_0`.

Every theorem about mean squared errors assumes square integrability: for a non-integrable
square the Bochner integral is the junk value $`0`, and every predictor would be "best".

## References

* M. L. Stein, _Interpolation of Spatial Data: Some Theory for Kriging_, Springer, 1999, §1.2,
  pp. 2–3.
* C. Gaetan, X. Guyon, _Spatial Statistics and Modeling_, Springer, 2010, Proposition 1.9,
  p. 43.
* M. N. M. van Lieshout, _Theory of Spatial Statistics: A Concise Introduction_, Chapman and
  Hall/CRC, 2019, Theorem 2.2, p. 27.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω]

section Covariances

/-- The cross-covariance vector $`\mathbf{k} = (\operatorname{Cov}(Z(x_i), Z(x_0)))_i` of the
observations of a field {lean}`Z` at the sites {lean}`x` with the predictand {lean}`Z x₀`. -/
noncomputable def crossCov (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (x₀ : T) : ι → ℝ :=
  fun i ↦ cov[Z (x i), Z x₀; P]

@[simp]
theorem crossCov_apply (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (x₀ : T) (i : ι) :
    crossCov P Z x x₀ i = cov[Z (x i), Z x₀; P] :=
  (rfl)

theorem crossCov_def (P : Measure Ω) (Z : T → Ω → ℝ) (x : ι → T) (x₀ : T) :
    crossCov P Z x x₀ = fun i ↦ cov[Z (x i), Z x₀; P] :=
  (rfl)

/-- If the covariance of {lean}`Z` is invariant under the translation by {lean}`h`, the
cross-covariance vector at the sites $`x_i + h` and $`x_0 + h` is the one at the sites $`x_i` and
{lean}`x₀`. -/
theorem crossCov_add_const {G : Type*} [Add G] {P : Measure Ω} {Z : G → Ω → ℝ} {h : G}
    (hcov : ∀ s t, cov[Z (s + h), Z (t + h); P] = cov[Z s, Z t; P]) (x : ι → G) (x₀ : G) :
    crossCov P Z (fun i ↦ x i + h) (x₀ + h) = crossCov P Z x x₀ := by
  ext i
  simp only [crossCov_apply, hcov]

end Covariances

variable [Fintype ι]

/-- The *mean squared error* $`E(\psi - c - \sum_i w_i Y_i)^2` of the affine predictor
$`c + \sum_i w_i Y_i` of {lean}`ψ` from the observations {lean}`Y`. -/
noncomputable def affineMSE (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ) (w : ι → ℝ) :
    ℝ :=
  ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) ^ 2 ∂P

theorem affineMSE_def (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ) (w : ι → ℝ) :
    affineMSE P Y ψ c w = ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) ^ 2 ∂P :=
  (rfl)

/-- Scaling the measure by {lean}`r` scales the mean squared error by {lean}`r` (by $`0` for
$`r = \infty`). -/
theorem affineMSE_smul_measure (r : ENNReal) (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ)
    (w : ι → ℝ) : affineMSE (r • P) Y ψ c w = r.toReal * affineMSE P Y ψ c w := by
  rw [affineMSE_def, affineMSE_def, integral_smul_measure, smul_eq_mul]

/-- $`c + \sum_i w_i Y_i` is a *best affine predictor* of {lean}`ψ`: its mean squared error is least
among all affine predictors $`c' + \sum_i w'_i Y_i`. -/
def IsBestAffinePredictor (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (c : ℝ) (w : ι → ℝ) :
    Prop :=
  ∀ c' w', affineMSE P Y ψ c w ≤ affineMSE P Y ψ c' w'

theorem isBestAffinePredictor_iff_forall_le {P : Measure Ω} {Y : ι → Ω → ℝ} {ψ : Ω → ℝ}
    {c : ℝ} {w : ι → ℝ} :
    IsBestAffinePredictor P Y ψ c w ↔ ∀ c' w', affineMSE P Y ψ c w ≤ affineMSE P Y ψ c' w' :=
  Iff.rfl

/-- Best affine predictors do not change when the measure is scaled by a positive finite
constant. -/
theorem isBestAffinePredictor_smul_measure_iff {P : Measure Ω} {r : ENNReal} (hr : r ≠ 0)
    (hr' : r ≠ ⊤)
    {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} {c : ℝ} {w : ι → ℝ} :
    IsBestAffinePredictor (r • P) Y ψ c w ↔ IsBestAffinePredictor P Y ψ c w := by
  simp only [isBestAffinePredictor_iff_forall_le, affineMSE_smul_measure]
  exact forall₂_congr fun c' w' ↦ mul_le_mul_iff_right₀ (ENNReal.toReal_pos hr hr')

/-- A chosen best affine predictor of {lean}`ψ` from {lean}`Y`, as intercept and weights. It is best
for square-integrable {lean}`Y` and {lean}`ψ` by {forward}`isBestAffinePredictor_bestAffineWeights`;
the choice is determined only up to predictors that agree almost surely. -/
noncomputable def bestAffineWeights (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) :
    ℝ × (ι → ℝ) :=
  Classical.epsilon fun p : ℝ × (ι → ℝ) ↦ IsBestAffinePredictor P Y ψ p.1 p.2

variable {P : Measure Ω} [IsProbabilityMeasure P] {Z : T → Ω → ℝ} (x : ι → T) (x₀ : T)

/-- *Expansion of the mean squared error* of an affine predictor of {lean}`Z x₀` from the
observations $`Z(x(i))` of a second-order field:
$`E(Z(x_0) - c - w^T\mathbf{Z})^2 = (m(x_0) - c - w^T\mathbf{m})^2 + k_0 - 2w^T\mathbf{k} + w^T\mathbf{K}w`.
-/
theorem affineMSE_eq (hZ : IsSecondOrderField Z P) (c : ℝ) (w : ι → ℝ) :
    affineMSE P (fun i ↦ Z (x i)) (Z x₀) c w =
      (P[Z x₀] - c - w ⬝ᵥ fun i ↦ P[Z (x i)]) ^ 2 + Var[Z x₀; P] -
        2 * (w ⬝ᵥ crossCov P Z x x₀) + w ⬝ᵥ (obsCov P Z x *ᵥ w) := by
  have hY : ∀ i, MemLp (Z (x i)) 2 P := fun i ↦ hZ.memLp (x i)
  have hS : MemLp (fun ω ↦ ∑ i, w i * Z (x i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)
  have hD : MemLp (fun ω ↦ Z x₀ ω - ∑ i, w i * Z (x i) ω) 2 P := (hZ.memLp x₀).sub hS
  have he : MemLp (fun ω ↦ Z x₀ ω - c - ∑ i, w i * Z (x i) ω) 2 P :=
    ((hZ.memLp x₀).sub (memLp_const c)).sub hS
  -- The second moment of the error is its variance plus the square of its mean.
  have hmom := variance_eq_sub he
  have hmean := integral_sub_sub_sum_mul (fun i ↦ (hY i).integrable one_le_two)
    ((hZ.memLp x₀).integrable one_le_two) c w
  have hvar : Var[fun ω ↦ Z x₀ ω - c - ∑ i, w i * Z (x i) ω; P] =
      Var[Z x₀; P] - 2 * (w ⬝ᵥ crossCov P Z x x₀) + w ⬝ᵥ (obsCov P Z x *ᵥ w) := by
    have hfun : (fun ω ↦ Z x₀ ω - c - ∑ i, w i * Z (x i) ω) =
        fun ω ↦ (Z x₀ ω - ∑ i, w i * Z (x i) ω) - c := by
      ext ω
      ring
    rw [hfun, variance_sub_const hD.aestronglyMeasurable, ← obsCov_comp_id P Z x,
      crossCov_def]
    exact variance_sub_sum_mul (hZ.memLp x₀) hY w
  rw [affineMSE_def]
  simp only [Pi.pow_apply] at hmom
  rw [hmean] at hmom
  linarith

omit [IsProbabilityMeasure P] in
/-- *The mean squared error of a centred field*: for a centred second-order field {lean}`ε` under a
finite measure, $`E(\varepsilon(x_0) - w^T\varepsilon)^2 = k_0 - 2w^T\mathbf{k} + w^T\mathbf{K}w`.
-/
theorem affineMSE_zero_eq_of_integral_eq_zero [IsFiniteMeasure P] {ε : T → Ω → ℝ}
    (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0) (w : ι → ℝ) :
    affineMSE P (fun i ↦ ε (x i)) (ε x₀) 0 w =
      Var[ε x₀; P] - 2 * (w ⬝ᵥ crossCov P ε x x₀) + w ⬝ᵥ obsCov P ε x *ᵥ w := by
  have hY : ∀ i, MemLp (ε (x i)) 2 P := fun i ↦ hε.memLp (x i)
  have hS : MemLp (fun ω ↦ ∑ i, w i * ε (x i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hY i).const_mul (w i)
  have hmean : P[fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω] = 0 := by
    rw [integral_sub ((hε.memLp x₀).integrable one_le_two) (hS.integrable one_le_two),
      integral_sum_mul (fun i ↦ (hY i).integrable one_le_two)]
    simp [hc]
  rw [affineMSE_def]
  simp only [sub_zero]
  rw [← variance_of_integral_eq_zero (X := fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω)
      ((hε.memLp x₀).sub hS).aemeasurable hmean]
  rw [← obsCov_comp_id P ε x, crossCov_def]
  exact variance_sub_sum_mul (hε.memLp x₀) hY w

/-- *Completing the square*: if $`\mathbf{K}v = \mathbf{k}`, the mean squared error of
$`c + w^T\mathbf{Z}` is
$`(m(x_0) - c - w^T\mathbf{m})^2 + (k_0 - v^T\mathbf{k}) + (w - v)^T\mathbf{K}(w - v)`. -/
theorem affineMSE_eq_add_of_obsCov_mulVec_eq (hZ : IsSecondOrderField Z P) {v : ι → ℝ}
    (hv : obsCov P Z x *ᵥ v = crossCov P Z x x₀) (c : ℝ) (w : ι → ℝ) :
    affineMSE P (fun i ↦ Z (x i)) (Z x₀) c w =
      (P[Z x₀] - c - w ⬝ᵥ fun i ↦ P[Z (x i)]) ^ 2 + (Var[Z x₀; P] - v ⬝ᵥ crossCov P Z x x₀) +
        (w - v) ⬝ᵥ (obsCov P Z x *ᵥ (w - v)) := by
  -- Split off the squared bias as in `affineMSE_eq`, and complete the square in the variance.
  have hY : ∀ i, MemLp (Z (x i)) 2 P := fun i ↦ hZ.memLp (x i)
  rw [affineMSE_eq x x₀ hZ]
  rw [← obsCov_comp_id P Z x, crossCov_def] at hv ⊢
  have h := (variance_sub_sum_mul (hZ.memLp x₀) hY w).symm.trans
    (variance_sub_sum_mul_eq_add_of_obsCov_mulVec_eq (hZ.memLp x₀) hY hv w)
  linarith

/-- At a solution {lean}`v` of $`\mathbf{K}v = \mathbf{k}`, the affine predictor
$`m(x_0) + v^T(\mathbf{Z} - \mathbf{m})` has mean squared error $`k_0 - v^T\mathbf{k}`. -/
theorem affineMSE_eq_sub_of_obsCov_mulVec_eq (hZ : IsSecondOrderField Z P) {v : ι → ℝ}
    (hv : obsCov P Z x *ᵥ v = crossCov P Z x x₀) :
    affineMSE P (fun i ↦ Z (x i)) (Z x₀) (P[Z x₀] - v ⬝ᵥ fun i ↦ P[Z (x i)]) v =
      Var[Z x₀; P] - v ⬝ᵥ crossCov P Z x x₀ := by
  rw [affineMSE_eq_add_of_obsCov_mulVec_eq x x₀ hZ hv]
  simp

omit [IsProbabilityMeasure P] in
/-- *The cross-covariance lies in the column space* of the covariance matrix:
$`\mathbf{K}v = \mathbf{k}` has a solution for every second-order field, whatever the rank of
$`\mathbf{K}`. -/
theorem exists_obsCov_mulVec_eq_crossCov [IsFiniteMeasure P] (hZ : IsSecondOrderField Z P) :
    ∃ v, obsCov P Z x *ᵥ v = crossCov P Z x x₀ := by
  rw [← obsCov_comp_id P Z x, crossCov_def]
  exact exists_obsCov_mulVec_eq_of_memLp (fun i ↦ hZ.memLp (x i)) (hZ.memLp x₀)

/-- *Characterization of best affine predictors*: $`c + w^T\mathbf{Z}` is a best affine predictor of
{lean}`Z x₀` if and only if $`\mathbf{K}w = \mathbf{k}` and $`c = m(x_0) - w^T\mathbf{m}`. No
nonsingularity of $`\mathbf{K}` is needed. -/
theorem isBestAffinePredictor_iff (hZ : IsSecondOrderField Z P) (c : ℝ) (w : ι → ℝ) :
    IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w ↔
      obsCov P Z x *ᵥ w = crossCov P Z x x₀ ∧ c = P[Z x₀] - w ⬝ᵥ fun i ↦ P[Z (x i)] := by
  have hq : ∀ u, 0 ≤ u ⬝ᵥ (obsCov P Z x *ᵥ u) := fun u ↦ by
    rw [dotProduct_obsCov_mulVec hZ]
    exact variance_nonneg _ _
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_crossCov x x₀ hZ
    -- Compare with the predictor built from a solution `v` of `𝐊v = 𝐤`: both nonnegative
    -- excess terms in the completed square must vanish.
    have hle := h (P[Z x₀] - v ⬝ᵥ fun i ↦ P[Z (x i)]) v
    rw [affineMSE_eq_sub_of_obsCov_mulVec_eq x x₀ hZ hv,
      affineMSE_eq_add_of_obsCov_mulVec_eq x x₀ hZ hv] at hle
    have hsq := sq_nonneg (P[Z x₀] - c - w ⬝ᵥ fun i ↦ P[Z (x i)])
    have hwv := hq (w - v)
    have hK : (w - v) ⬝ᵥ (obsCov P Z x *ᵥ (w - v)) = 0 := by linarith
    refine ⟨?_, ?_⟩
    · have hK0 := (posSemidef_obsCov hZ x).dotProduct_mulVec_zero_iff.1
        (by rwa [star_trivial])
      rwa [mulVec_sub, sub_eq_zero, hv] at hK0
    · have : (P[Z x₀] - c - w ⬝ᵥ fun i ↦ P[Z (x i)]) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this]
  · rintro ⟨hw, rfl⟩ c' w'
    rw [affineMSE_eq_sub_of_obsCov_mulVec_eq x x₀ hZ hw,
      affineMSE_eq_add_of_obsCov_mulVec_eq x x₀ hZ hw]
    nlinarith [sq_nonneg (P[Z x₀] - c' - w' ⬝ᵥ fun i ↦ P[Z (x i)]), hq (w' - w)]

/-- *A best affine predictor exists* for every second-order field, whatever the rank of the
covariance matrix of the observations. -/
theorem exists_isBestAffinePredictor (hZ : IsSecondOrderField Z P) :
    ∃ c w, IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w := by
  obtain ⟨v, hv⟩ := exists_obsCov_mulVec_eq_crossCov x x₀ hZ
  exact ⟨_, v, (isBestAffinePredictor_iff x x₀ hZ _ v).2 ⟨hv, rfl⟩⟩

/-- *Uniqueness of the best affine predictor*: any two best affine predictors agree almost
surely, although their weights need not agree when $`\mathbf{K}` is singular. -/
theorem IsBestAffinePredictor.ae_eq (hZ : IsSecondOrderField Z P) {c c' : ℝ} {w w' : ι → ℝ}
    (h : IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c w)
    (h' : IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀) c' w') :
    (fun ω ↦ c + ∑ i, w i * Z (x i) ω) =ᵐ[P] fun ω ↦ c' + ∑ i, w' i * Z (x i) ω := by
  obtain ⟨hw, rfl⟩ := (isBestAffinePredictor_iff x x₀ hZ c w).1 h
  obtain ⟨hw', rfl⟩ := (isBestAffinePredictor_iff x x₀ hZ c' w').1 h'
  have hY : ∀ i, MemLp (Z (x i)) 2 P := fun i ↦ hZ.memLp (x i)
  -- `𝐊(w − w') = 0`, so `∑ (wᵢ − w'ᵢ) Z(xᵢ)` has variance `0` and is almost surely its mean.
  have hvar : Var[fun ω ↦ ∑ i, (w - w') i * Z (x i) ω; P] = 0 := by
    rw [← dotProduct_obsCov_mulVec hZ, mulVec_sub, hw, hw', sub_self, dotProduct_zero]
  have hmean := integral_sum_mul (fun i ↦ (hY i).integrable one_le_two) (w - w')
  filter_upwards [ae_eq_integral_of_variance_eq_zero
    (memLp_finsetSum _ fun i _ ↦ (hY i).const_mul ((w - w') i)) hvar] with ω hω
  rw [hmean] at hω
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_dotProduct] at hω
  linarith

/-- *Characterization of best affine predictors* for arbitrary square-integrable observations
{lean}`Y` and predictand {lean}`ψ`: $`c + \sum_i w_i Y_i` is best if and only if
$`(\operatorname{Cov}(Y_i, Y_j))_{ij} w = (\operatorname{Cov}(Y_i, \psi))_i` and
$`c = E\psi - \sum_i w_i E Y_i`. -/
theorem isBestAffinePredictor_iff_of_memLp {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (c : ℝ) (w : ι → ℝ) :
    IsBestAffinePredictor P Y ψ c w ↔
      obsCov P Y id *ᵥ w = (fun i ↦ cov[Y i, ψ; P]) ∧ c = P[ψ] - w ⬝ᵥ fun i ↦ P[Y i] := by
  -- `(Y, ψ)` is the second-order field `Sum.elim Y (fun _ ↦ ψ)` on `ι ⊕ Unit`, observed at
  -- `Sum.inl` with predictand at `Sum.inr ()`; `Sum.elim` reduces on these constructors.
  have h := isBestAffinePredictor_iff Sum.inl (Sum.inr ())
    ((isSecondOrderField_iff.2 hY).sumElim (isSecondOrderField_iff.2 fun _ : Unit ↦ hψ)) c w
  rwa [← obsCov_comp_id P (Sum.elim Y fun _ ↦ ψ) Sum.inl, crossCov_def] at h

/-- *A best affine predictor exists* for arbitrary square-integrable observations {lean}`Y` and
predictand {lean}`ψ`. -/
theorem exists_isBestAffinePredictor_of_memLp {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) : ∃ c w, IsBestAffinePredictor P Y ψ c w :=
  -- The same encoding of `(Y, ψ)` as a field on `ι ⊕ Unit` as in
  -- `isBestAffinePredictor_iff_of_memLp`.
  exists_isBestAffinePredictor Sum.inl (Sum.inr ())
    ((isSecondOrderField_iff.2 hY).sumElim (isSecondOrderField_iff.2 fun _ : Unit ↦ hψ))

/-- *The chosen predictor is best*: for square-integrable observations {lean}`Y` and predictand
{lean}`ψ`, {lean}`bestAffineWeights P Y ψ` is a best affine predictor of {lean}`ψ`. -/
theorem isBestAffinePredictor_bestAffineWeights {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) :
    IsBestAffinePredictor P Y ψ (bestAffineWeights P Y ψ).1 (bestAffineWeights P Y ψ).2 := by
  obtain ⟨c, w, h⟩ := exists_isBestAffinePredictor_of_memLp hY hψ
  exact Classical.epsilon_spec (p := fun p : ℝ × (ι → ℝ) ↦ IsBestAffinePredictor P Y ψ p.1 p.2)
    ⟨(c, w), h⟩

/-- *Simple kriging*: for a nonsingular covariance matrix $`\mathbf{K}`, the best affine predictor
of {lean}`Z x₀` is $`m(x_0) + \mathbf{k}^T\mathbf{K}^{-1}(\mathbf{Z} - \mathbf{m})`, and its mean
squared error is the simple kriging variance $`k_0 - \mathbf{k}^T\mathbf{K}^{-1}\mathbf{k}`, which
is at most $`k_0 = \operatorname{Var} Z(x_0)`. -/
theorem isBestAffinePredictor_simpleKriging [DecidableEq ι] (hZ : IsSecondOrderField Z P)
    (hK : IsUnit (obsCov P Z x).det) :
    let K := obsCov P Z x
    let k := crossCov P Z x x₀
    IsBestAffinePredictor P (fun i ↦ Z (x i)) (Z x₀)
        (P[Z x₀] - (K⁻¹ *ᵥ k) ⬝ᵥ fun i ↦ P[Z (x i)]) (K⁻¹ *ᵥ k) ∧
      affineMSE P (fun i ↦ Z (x i)) (Z x₀)
          (P[Z x₀] - (K⁻¹ *ᵥ k) ⬝ᵥ fun i ↦ P[Z (x i)]) (K⁻¹ *ᵥ k) =
        Var[Z x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) ∧
      Var[Z x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) ≤ Var[Z x₀; P] := by
  intro K k
  have hw : K *ᵥ (K⁻¹ *ᵥ k) = k := mulVec_nonsing_inv_mulVec hK k
  have hmse := affineMSE_eq_sub_of_obsCov_mulVec_eq x x₀ hZ hw
  -- `𝐤ᵀ𝐊⁻¹𝐤 = (𝐊⁻¹𝐤)ᵀ𝐊(𝐊⁻¹𝐤)` is a variance, hence nonnegative.
  have hnonneg : 0 ≤ k ⬝ᵥ (K⁻¹ *ᵥ k) := by
    have := variance_nonneg (fun ω ↦ ∑ i, (K⁻¹ *ᵥ k) i * Z (x i) ω) P
    rwa [← dotProduct_obsCov_mulVec hZ, hw, dotProduct_comm] at this
  refine ⟨(isBestAffinePredictor_iff x x₀ hZ _ _).2 ⟨hw, rfl⟩, ?_, by linarith⟩
  rw [hmse, dotProduct_comm]

/-- The error $`\psi - c - \sum_i w_i Y_i` of the chosen best affine predictor
{lean}`bestAffineWeights P Y ψ` of {lean}`ψ` from {lean}`Y`. -/
noncomputable def predictionError (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (ω : Ω) : ℝ :=
  ψ ω - (bestAffineWeights P Y ψ).1 - ∑ i, (bestAffineWeights P Y ψ).2 i * Y i ω

omit [IsProbabilityMeasure P] in
theorem predictionError_apply (P : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) (ω : Ω) :
    predictionError P Y ψ ω =
      ψ ω - (bestAffineWeights P Y ψ).1 - ∑ i, (bestAffineWeights P Y ψ).2 i * Y i ω :=
  (rfl)

omit [IsProbabilityMeasure P] in
/-- Under {lean}`P`, the second moment of the prediction error of the predictor chosen under
{lean}`P'` is its mean squared error. -/
theorem integral_predictionError_sq (P P' : Measure Ω) (Y : ι → Ω → ℝ) (ψ : Ω → ℝ) :
    ∫ ω, predictionError P' Y ψ ω ^ 2 ∂P =
      affineMSE P Y ψ (bestAffineWeights P' Y ψ).1 (bestAffineWeights P' Y ψ).2 :=
  (rfl)

/-- The error of the best affine predictor has mean zero. -/
theorem integral_predictionError {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 P) : ∫ ω, predictionError P Y ψ ω ∂P = 0 := by
  have hc := ((isBestAffinePredictor_iff_of_memLp hY hψ _ _).1
    (isBestAffinePredictor_bestAffineWeights hY hψ)).2
  simp only [predictionError_apply]
  rw [integral_sub_sub_sum_mul (fun i ↦ (hY i).integrable one_le_two)
    (hψ.integrable one_le_two), hc]
  ring

omit [IsProbabilityMeasure P] in
/-- The error of the best affine predictor chosen under any law {lean}`P'` is square integrable
under {lean}`P`, for observations and predictand that are square integrable under {lean}`P`. -/
theorem memLp_predictionError {P : Measure Ω} [IsFiniteMeasure P] {Y : ι → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (P' : Measure Ω) :
    MemLp (predictionError P' Y ψ) 2 P :=
  memLp_sub_sub_sum_mul hY hψ _ _

omit [IsProbabilityMeasure P] in
/-- *The normal equations of best affine prediction*: the error of a best affine predictor is
orthogonal in $`L^2` to every affine combination $`c' + \sum_i u_i Y_i` of the observations. -/
theorem IsBestAffinePredictor.integral_mul_eq_zero [IsFiniteMeasure P] {Y : ι → Ω → ℝ}
    {ψ : Ω → ℝ} {c : ℝ}
    {w : ι → ℝ} (h : IsBestAffinePredictor P Y ψ c w) (hY : ∀ i, MemLp (Y i) 2 P)
    (hψ : MemLp ψ 2 P) (c' : ℝ) (u : ι → ℝ) :
    ∫ ω, (ψ ω - c - ∑ i, w i * Y i ω) * (c' + ∑ i, u i * Y i ω) ∂P = 0 := by
  have hd : MemLp (fun ω ↦ c' + ∑ i, u i * Y i ω) 2 P :=
    memLp_const_add_sum_mul hY c' u
  refine (memLp_sub_sub_sum_mul hY hψ c w).integral_mul_eq_zero_of_forall_integral_sq_le hd
    fun t ↦ ?_
  -- Moving along the line is the change of predictor `(c - t c', w - t • u)`.
  refine (h (c - t * c') (w - t • u)).trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- The error of the chosen best affine predictor is orthogonal in $`L^2` to every affine
combination of the observations. -/
theorem integral_predictionError_mul {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 P) (c' : ℝ) (u : ι → ℝ) :
    ∫ ω, predictionError P Y ψ ω * (c' + ∑ i, u i * Y i ω) ∂P = 0 :=
  (isBestAffinePredictor_bestAffineWeights hY hψ).integral_mul_eq_zero hY hψ c' u

/-- A best affine predictor of a centred predictand from centred observations has zero
intercept. -/
theorem IsBestAffinePredictor.eq_zero_of_integral_eq_zero {Y : ι → Ω → ℝ} {ψ : Ω → ℝ} {c : ℝ}
    {w : ι → ℝ} (h : IsBestAffinePredictor P Y ψ c w) (hY : ∀ i, MemLp (Y i) 2 P)
    (hψ : MemLp ψ 2 P) (hcY : ∀ i, P[Y i] = 0) (hcψ : P[ψ] = 0) : c = 0 := by
  rw [((isBestAffinePredictor_iff_of_memLp hY hψ c w).1 h).2, hcψ, funext hcY, dotProduct_zero',
    sub_zero]

/-- For a centred predictand and centred observations, the error of the chosen best affine
predictor is $`\psi - \sum_i w_i Y_i`, with no intercept. -/
theorem predictionError_apply_of_integral_eq_zero {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (hcY : ∀ i, P[Y i] = 0) (hcψ : P[ψ] = 0) (ω : Ω) :
    predictionError P Y ψ ω = ψ ω - ∑ i, (bestAffineWeights P Y ψ).2 i * Y i ω := by
  rw [predictionError_apply, (isBestAffinePredictor_bestAffineWeights hY
    hψ).eq_zero_of_integral_eq_zero hY hψ hcY hcψ, sub_zero]

/-- *Optimality of the chosen predictor*: under {lean}`P`, the error of the chosen best affine
predictor computed under {lean}`P` has mean square at most that of the chosen predictor computed
under any other law {lean}`P'`. -/
theorem integral_predictionError_sq_le {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {ψ : Ω → ℝ}
    (hψ : MemLp ψ 2 P) (P' : Measure Ω) :
    ∫ ω, predictionError P Y ψ ω ^ 2 ∂P ≤ ∫ ω, predictionError P' Y ψ ω ^ 2 ∂P := by
  rw [integral_predictionError_sq, integral_predictionError_sq]
  exact isBestAffinePredictor_iff_forall_le.1 (isBestAffinePredictor_bestAffineWeights hY hψ) _ _

/-- For a centred predictand and centred observations, the error of the chosen best affine predictor
is a linear combination $`\psi + \sum_i c_i Y_i` of the predictand and the observations. -/
theorem exists_predictionError_eq_add_sum {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    {ψ : Ω → ℝ} (hψ : MemLp ψ 2 P) (hcY : ∀ i, P[Y i] = 0) (hcψ : P[ψ] = 0) :
    ∃ c : ι → ℝ, ∀ ω, predictionError P Y ψ ω = ψ ω + ∑ i, c i * Y i ω :=
  ⟨-(bestAffineWeights P Y ψ).2, fun ω ↦ by
    simp [predictionError_apply_of_integral_eq_zero hY hψ hcY hcψ, sub_eq_add_neg]⟩

end TauCeti
