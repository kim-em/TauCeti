/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Simple
import TauCeti.Analysis.Matrix.PosSemidef.EqualityConstrained
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Universal kriging: best linear unbiased prediction

This file treats the prediction of a random field with an unknown linear trend. The field is
$`Z_{\beta}(t) = f(t) \cdot \beta + \varepsilon(t)`, with known regressors
$`f : T \to \operatorname{Fin}(p) \to \mathbb{R}`, an unknown parameter
$`\beta : \operatorname{Fin}(p) \to \mathbb{R}` and a centred second-order residual field
$`\varepsilon`. From the observations $`Z_{\beta}(x_i)` at the sites $`x : \iota \to T` one predicts
$`Z_{\beta}(x_0)` by an affine combination $`c + \sum_i w_i Z_{\beta}(x_i)`. Write
$`\mathbf{F} = \operatorname{designMatrix}(f, x)` for the matrix with rows $`f(x_i)`,
$`\mathbf{K} = \operatorname{obsCov}(P, \varepsilon, x)` for the covariance matrix of the residuals
at the sites, and $`\mathbf{k} = \operatorname{crossCov}(P, \varepsilon, x, x_0)` for their
covariances with $`\varepsilon(x_0)`.

## Main definitions

* {forward_lean}`TauCeti.designMatrix f x`: the design matrix $`\mathbf{F}`.
* {forward}`TauCeti.ukMSE` applied to P ε f x x₀ β c w: the mean squared error at the parameter
  $`\beta` of the predictor $`c + \sum_i w_i Z_{\beta}(x_i)`.
* {forward}`TauCeti.IsUnbiasedPredictor` applied to P ε f x x₀ c w: the error of
  $`c + \sum_i w_i Z_{\beta}(x_i)` has mean zero for every $`\beta`.
* {forward}`TauCeti.IsBLUP` applied to P ε f x x₀ w: $`\sum_i w_i Z_{\beta}(x_i)` is unbiased and
  has, for every $`\beta`, least mean squared error among the unbiased affine predictors.
* {forward}`TauCeti.blupWeights` applied to P ε f x x₀: a chosen best linear unbiased predictor.

## Main results

* {forward}`TauCeti.isUnbiasedPredictor_iff`: $`c + w^T\mathbf{Z}` is unbiased if and only if
  $`c = 0` and $`\mathbf{F}^Tw = f(x_0)`; {forward}`TauCeti.isUnbiasedPredictor_iff_of_integrable`
  is the same statement for an integrable centred residual field, and
  {forward}`TauCeti.exists_isUnbiasedPredictor_iff` says that an unbiased predictor exists if and
  only if $`f(x_0)` lies in the column space of $`\mathbf{F}^T`.
* {forward}`TauCeti.transpose_designMatrix_mulVec`: $`\mathbf{F}^Tw = \sum_i w_i f(x_i)`.
* {forward}`TauCeti.ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq`: for weights with
  $`\mathbf{F}^Tw = f(x_0)` the mean squared error does not depend on $`\beta`.
* {forward}`TauCeti.isBLUP_iff`: $`w` gives a best linear unbiased predictor if and only if the
  bordered kriging system $`\mathbf{K}w + \mathbf{F}\mu = \mathbf{k}`, $`\mathbf{F}^Tw = f(x_0)` has
  a solution $`\mu`; {forward}`TauCeti.isBLUP_iff_isMinOn` is the variational form.
* {forward}`TauCeti.exists_krigingSystem`: the kriging system is solvable whenever $`f(x_0)` lies in
  the column space of $`\mathbf{F}^T`, whatever the ranks of $`\mathbf{K}` and $`\mathbf{F}`.
* {forward}`TauCeti.isBLUP_of_krigingSystem`: every solution of the kriging system gives a best
  linear unbiased predictor, also under the zero measure;
  {forward}`TauCeti.ukMSE_eq_of_krigingSystem`: its mean squared error is
  $`k_0 - w^T\mathbf{k} - \mu^Tf(x_0)`.
* {forward}`TauCeti.isBLUP_blupWeights`: the chosen weights are best whenever $`f(x_0)` lies in the
  column space of $`\mathbf{F}^T`.
* {forward}`TauCeti.IsBLUP.ae_eq`: any two best linear unbiased predictors agree almost surely, for
  every $`\beta`.

The unbiasedness criteria assume a finite nonzero measure and an integrable residual field. The
kriging-system and optimality theorems assume a finite measure and a second-order residual field,
and require a nonzero measure where stated. The algebraic identities for
{forward (full := TauCeti.ukMSE)}`ukMSE` impose no measure or integrability assumptions. A
probability measure is the case of interest; for a non-integrable square the Bochner integral is the
junk value $`0`.

The definitions and the statements follow
[MSSS/Geostatistics/Kriging.lean](https://github.com/bjbraams/lean-MSSS/blob/main/MSSS/Geostatistics/Kriging.lean)
of B. Braams, [lean-MSSS](https://github.com/bjbraams/lean-MSSS)
({url}`https://github.com/bjbraams/lean-MSSS`):
{forward (full := TauCeti.designMatrix)}`designMatrix`, {forward (full := TauCeti.ukMSE)}`ukMSE`,
{forward (full := TauCeti.IsUnbiasedPredictor)}`IsUnbiasedPredictor`,
{forward (full := TauCeti.IsBLUP)}`IsBLUP`, {forward (full := TauCeti.blupWeights)}`blupWeights`,
{forward (full := TauCeti.isUnbiasedPredictor_iff)}`isUnbiasedPredictor_iff`,
{forward (full := TauCeti.exists_isUnbiasedPredictor_iff)}`exists_isUnbiasedPredictor_iff`,
{forward (full := TauCeti.isBLUP_iff)}`isBLUP_iff`,
{forward (full := TauCeti.exists_krigingSystem)}`exists_krigingSystem`,
{forward (full := TauCeti.IsBLUP.ae_eq)}`IsBLUP.ae_eq` and
{forward (full := TauCeti.ukMSE_eq_of_krigingSystem)}`ukMSE_eq_of_krigingSystem` (the same name
there, with the opposite multiplier sign). The proofs of the unbiasedness criterion and of the
kriging system are adapted from there.

## References

* M. L. Stein, _Interpolation of Spatial Data: Some Theory for Kriging_, Springer Series in
  Statistics, Springer, 1999, §1.5, (8), p. 7, and (9), p. 8.
* C. Gaetan, X. Guyon, _Spatial Statistics and Modeling_, Springer Series in Statistics,
  Springer, 2010, Proposition 1.10, p. 44.
* J.-P. Chilès, P. Delfiner, _Geostatistics: Modeling Spatial Uncertainty_, 2nd ed., Wiley,
  2012, (3.17), p. 164.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω T ι : Type*} [MeasurableSpace Ω] {p : ℕ}

section Design

/-- The *design matrix* $`\mathbf{F}` of the regressors {lean}`f` at the sites {lean}`x`: its rows
are the vectors $`f(x_i)`. -/
def designMatrix (f : T → Fin p → ℝ) (x : ι → T) : Matrix ι (Fin p) ℝ :=
  Matrix.of fun i j ↦ f (x i) j

@[simp]
theorem designMatrix_apply (f : T → Fin p → ℝ) (x : ι → T) (i : ι) (j : Fin p) :
    designMatrix f x i j = f (x i) j :=
  (rfl)

/-- If $`f(t + h) = M f(t)`, the design matrix at the sites $`x_i + h` is $`\mathbf{F}M^T`. -/
theorem designMatrix_add_const {G : Type*} [Add G] {f : G → Fin p → ℝ} {h : G}
    {M : Matrix (Fin p) (Fin p) ℝ} (hf : ∀ t, f (t + h) = M *ᵥ f t) (x : ι → G) :
    designMatrix f (fun i ↦ x i + h) = designMatrix f x * Mᵀ := by
  ext i j
  simp only [designMatrix_apply, hf, Matrix.mul_apply, transpose_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The design matrix sends a trend parameter {lean}`β` to the trend values $`f(x_i) \cdot \beta` at
the sites. -/
@[simp]
theorem designMatrix_mulVec (f : T → Fin p → ℝ) (x : ι → T) (β : Fin p → ℝ) :
    designMatrix f x *ᵥ β = fun i ↦ f (x i) ⬝ᵥ β := by
  ext i
  simp only [mulVec, dotProduct, designMatrix_apply]

/-- $`(\mathbf{F}^Tw) \cdot \beta = \sum_i w_i (f(x_i) \cdot \beta)`: the trend of the linear
predictor with weights {lean}`w`. -/
theorem transpose_designMatrix_mulVec_dotProduct [Fintype ι] (f : T → Fin p → ℝ) (x : ι → T)
    (w : ι → ℝ) (β : Fin p → ℝ) :
    ((designMatrix f x)ᵀ *ᵥ w) ⬝ᵥ β = ∑ i, w i * (f (x i) ⬝ᵥ β) := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec, designMatrix_mulVec, dotProduct]

/-- $`\mathbf{F}^Tw = \sum_i w_i f(x_i)`: the transposed design matrix sends weights to the weighted
sum of the regressor values at the sites. -/
theorem transpose_designMatrix_mulVec [Fintype ι] (f : T → Fin p → ℝ) (x : ι → T) (w : ι → ℝ) :
    (designMatrix f x)ᵀ *ᵥ w = ∑ i, w i • f (x i) := by
  rw [mulVec_transpose]
  ext j
  simp only [vecMul, dotProduct, designMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end Design

variable [Fintype ι]

/-- The *mean squared error*, at the trend parameter {lean}`β`, of the affine predictor
$`c + \sum_i w_i Z_{\beta}(x_i)` of $`Z_{\beta}(x_0)`, where
$`Z_{\beta}(t) = f(t) \cdot \beta + \varepsilon(t)`.
-/
noncomputable def ukMSE (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T) (x₀ : T)
    (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) : ℝ :=
  ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ^ 2 ∂P

theorem ukMSE_def (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T) (x₀ : T)
    (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    ukMSE P ε f x x₀ β c w =
      ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ^ 2 ∂P :=
  (rfl)

/-- {name}`ukMSE` is the mean squared error {name}`affineMSE` of an affine predictor of
$`Z_{\beta}(x_0)` from the observations $`Z_{\beta}(x_i)`, where
$`Z_{\beta}(t) = f(t) \cdot \beta + \varepsilon(t)`. -/
theorem ukMSE_eq_affineMSE (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T)
    (x₀ : T) (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    ukMSE P ε f x x₀ β c w =
      affineMSE P (fun i ω ↦ f (x i) ⬝ᵥ β + ε (x i) ω) (fun ω ↦ f x₀ ⬝ᵥ β + ε x₀ ω) c w := by
  rw [ukMSE_def, affineMSE_def]

/-- The affine predictor $`c + \sum_i w_i Z_{\beta}(x_i)` of $`Z_{\beta}(x_0)` is *unbiased*: its
error has mean zero for every trend parameter $`\beta`. -/
def IsUnbiasedPredictor (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T)
    (x₀ : T) (c : ℝ) (w : ι → ℝ) : Prop :=
  ∀ β : Fin p → ℝ,
    ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ∂P = 0

theorem isUnbiasedPredictor_iff_forall_integral_eq_zero {P : Measure Ω} {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} {x : ι → T} {x₀ : T} {c : ℝ} {w : ι → ℝ} :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ ∀ β : Fin p → ℝ,
      ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ∂P = 0 :=
  Iff.rfl

/-- $`\sum_i w_i Z_{\beta}(x_i)` is a *best linear unbiased predictor* of $`Z_{\beta}(x_0)`: it is
unbiased and, for every $`\beta`, its mean squared error is least among the unbiased affine
predictors. -/
def IsBLUP (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T) (x₀ : T)
    (w : ι → ℝ) : Prop :=
  IsUnbiasedPredictor P ε f x x₀ 0 w ∧ ∀ c' w', IsUnbiasedPredictor P ε f x x₀ c' w' →
    ∀ β, ukMSE P ε f x x₀ β 0 w ≤ ukMSE P ε f x x₀ β c' w'

theorem isBLUP_iff_isUnbiasedPredictor_and_forall_le {P : Measure Ω} {ε : T → Ω → ℝ}
    {f : T → Fin p → ℝ} {x : ι → T} {x₀ : T} {w : ι → ℝ} :
    IsBLUP P ε f x x₀ w ↔ IsUnbiasedPredictor P ε f x x₀ 0 w ∧
      ∀ c' w', IsUnbiasedPredictor P ε f x x₀ c' w' →
        ∀ β, ukMSE P ε f x x₀ β 0 w ≤ ukMSE P ε f x x₀ β c' w' :=
  Iff.rfl

/-- A best linear unbiased predictor is unbiased. -/
theorem IsBLUP.isUnbiasedPredictor {P : Measure Ω} {ε : T → Ω → ℝ} {f : T → Fin p → ℝ}
    {x : ι → T} {x₀ : T} {w : ι → ℝ} (h : IsBLUP P ε f x x₀ w) :
    IsUnbiasedPredictor P ε f x x₀ 0 w :=
  h.1

/-- A best linear unbiased predictor has, at every {lean}`β`, mean squared error at most that of any
unbiased affine predictor. -/
theorem IsBLUP.ukMSE_le {P : Measure Ω} {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} {x : ι → T}
    {x₀ : T} {w : ι → ℝ} (h : IsBLUP P ε f x x₀ w) {c' : ℝ} {w' : ι → ℝ}
    (h' : IsUnbiasedPredictor P ε f x x₀ c' w') (β : Fin p → ℝ) :
    ukMSE P ε f x x₀ β 0 w ≤ ukMSE P ε f x x₀ β c' w' :=
  h.2 c' w' h' β

/-- A chosen best linear unbiased predictor of $`Z_{\beta}(x_0)` (its weights). By
{forward}`isBLUP_blupWeights`, it is one for a centred second-order residual field under a finite
measure whenever $`f(x_0)` lies in the column space of $`\mathbf{F}^T`; otherwise it is an arbitrary
vector. -/
noncomputable def blupWeights (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T)
    (x₀ : T) : ι → ℝ :=
  Classical.epsilon fun w ↦ IsBLUP P ε f x x₀ w

theorem blupWeights_def (P : Measure Ω) (ε : T → Ω → ℝ) (f : T → Fin p → ℝ) (x : ι → T)
    (x₀ : T) : blupWeights P ε f x x₀ = Classical.epsilon fun w ↦ IsBLUP P ε f x x₀ w :=
  (rfl)

variable {P : Measure Ω} {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} (x : ι → T) (x₀ : T)

/-! ### The prediction error -/

omit [MeasurableSpace Ω] in
/-- The error of the affine predictor $`c + \sum_i w_i Z_{\beta}(x_i)` is the constant
$`(f(x_0) - \mathbf{F}^Tw) \cdot \beta - c` plus the error
$`\varepsilon(x_0) - \sum_i w_i \varepsilon(x_i)` of the residual field. -/
private theorem ukError_eq (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) (ω : Ω) :
    f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω) =
      ((f x₀ - (designMatrix f x)ᵀ *ᵥ w) ⬝ᵥ β - c) + (ε x₀ ω - ∑ i, w i * ε (x i) ω) := by
  rw [sub_dotProduct, transpose_designMatrix_mulVec_dotProduct]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The error of an affine predictor is square integrable for a second-order residual field
and a finite measure. -/
private theorem memLp_ukError [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    MemLp (fun ω ↦ f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) 2 P :=
  (((memLp_const _).add (hε.memLp x₀)).sub (memLp_const c)).sub
    (memLp_finsetSum _ fun i _ ↦ ((memLp_const _).add (hε.memLp (x i))).const_mul (w i))

/-- The mean of the error of an affine predictor, for an integrable centred residual field:
$`P(\Omega) ((f(x_0) - \mathbf{F}^Tw) \cdot \beta - c)`. -/
private theorem integral_ukError [IsFiniteMeasure P] (hε : ∀ t, Integrable (ε t) P)
    (hc : ∀ t, P[ε t] = 0) (β : Fin p → ℝ) (c : ℝ) (w : ι → ℝ) :
    ∫ ω, (f x₀ ⬝ᵥ β + ε x₀ ω - c - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) ∂P =
      P.real Set.univ * ((f x₀ - (designMatrix f x)ᵀ *ᵥ w) ⬝ᵥ β - c) := by
  have hS : Integrable (fun ω ↦ ∑ i, w i * ε (x i) ω) P :=
    integrable_finsetSum _ fun i _ ↦ (hε (x i)).const_mul (w i)
  have hE : Integrable (fun ω ↦ ε x₀ ω - ∑ i, w i * ε (x i) ω) P := (hε x₀).sub hS
  simp only [ukError_eq]
  rw [integral_add (integrable_const _) hE, integral_const, integral_sub (hε x₀) hS,
    integral_sum_mul (fun i ↦ hε (x i)) w, hc x₀]
  simp [hc]

/-! ### Unbiasedness -/

/-- *Unbiasedness* for an integrable centred residual field: $`c + \sum_i w_i Z_{\beta}(x_i)` is an
unbiased predictor of $`Z_{\beta}(x_0)` if and only if $`c = 0` and $`\mathbf{F}^Tw = f(x_0)`. -/
theorem isUnbiasedPredictor_iff_of_integrable [IsFiniteMeasure P] [NeZero P]
    (hε : ∀ t, Integrable (ε t) P) (hc : ∀ t, P[ε t] = 0) (c : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ c = 0 ∧ (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
  simp only [isUnbiasedPredictor_iff_forall_integral_eq_zero, integral_ukError x x₀ hε hc,
    mul_eq_zero, measureReal_univ_ne_zero, false_or]
  constructor
  · intro h
    have hc0 : c = 0 := by simpa using h 0
    refine ⟨hc0, funext fun j ↦ ?_⟩
    have hj := h (Pi.single j 1)
    rw [hc0, sub_zero, dotProduct_single_one, Pi.sub_apply, sub_eq_zero] at hj
    exact hj.symm
  · rintro ⟨rfl, hw⟩ β
    rw [hw, sub_self, zero_dotProduct, sub_zero]

/-- *Unbiasedness*: for a centred second-order residual field, $`c + \sum_i w_i Z_{\beta}(x_i)` is
an unbiased predictor of $`Z_{\beta}(x_0)` if and only if $`c = 0` and $`\mathbf{F}^Tw = f(x_0)`. -/
theorem isUnbiasedPredictor_iff [IsFiniteMeasure P] [NeZero P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (c : ℝ) (w : ι → ℝ) :
    IsUnbiasedPredictor P ε f x x₀ c w ↔ c = 0 ∧ (designMatrix f x)ᵀ *ᵥ w = f x₀ :=
  isUnbiasedPredictor_iff_of_integrable x x₀ (fun t ↦ (hε.memLp t).integrable one_le_two) hc c w

/-- An unbiased affine predictor exists if and only if $`f(x_0)` lies in the column space of
$`\mathbf{F}^T`. -/
theorem exists_isUnbiasedPredictor_iff [IsFiniteMeasure P] [NeZero P]
    (hε : ∀ t, Integrable (ε t) P) (hc : ∀ t, P[ε t] = 0) :
    (∃ c w, IsUnbiasedPredictor P ε f x x₀ c w) ↔ ∃ w, (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
  simp only [isUnbiasedPredictor_iff_of_integrable x x₀ hε hc]
  exact ⟨fun ⟨_, w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨0, w, rfl, hw⟩⟩

/-! ### The mean squared error of unbiased weights -/

variable {x x₀} in
/-- For weights with $`\mathbf{F}^Tw = f(x_0)` the mean squared error of
$`\sum_i w_i Z_{\beta}(x_i)` does not depend on {lean}`β`: it is the mean squared error of
$`\sum_i w_i \varepsilon(x_i)` as a predictor of $`\varepsilon(x_0)`. -/
theorem ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq (P : Measure Ω) (ε : T → Ω → ℝ)
    {w : ι → ℝ} (hw : (designMatrix f x)ᵀ *ᵥ w = f x₀) (β : Fin p → ℝ) :
    ukMSE P ε f x x₀ β 0 w = affineMSE P (fun i ↦ ε (x i)) (ε x₀) 0 w := by
  rw [ukMSE_def, affineMSE_def]
  simp only [ukError_eq]
  simp only [hw, sub_self, zero_dotProduct, sub_zero, zero_add]

/-! ### The kriging system -/

/-- For a centred second-order residual field, {lean}`w` gives a best linear unbiased predictor if
and only if $`\mathbf{F}^Tw = f(x_0)` and {lean}`w` minimizes
$`v \mapsto v^T\mathbf{K}v - 2v^T\mathbf{k}` on the affine set $`\mathbf{F}^Tv = f(x_0)`. -/
theorem isBLUP_iff_isMinOn [IsFiniteMeasure P] [NeZero P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (w : ι → ℝ) :
    IsBLUP P ε f x x₀ w ↔ (designMatrix f x)ᵀ *ᵥ w = f x₀ ∧
      IsMinOn (fun v ↦ v ⬝ᵥ obsCov P ε x *ᵥ v - 2 * (v ⬝ᵥ crossCov P ε x x₀))
        {v | (designMatrix f x)ᵀ *ᵥ v = f x₀} w := by
  have hR (v : ι → ℝ) (hv : (designMatrix f x)ᵀ *ᵥ v = f x₀) (β : Fin p → ℝ) :
      ukMSE P ε f x x₀ β 0 v =
        Var[ε x₀; P] + (v ⬝ᵥ obsCov P ε x *ᵥ v - 2 * (v ⬝ᵥ crossCov P ε x x₀)) := by
    rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hv β,
      affineMSE_zero_eq_of_integral_eq_zero x x₀ hε hc]
    ring
  rw [isBLUP_iff_isUnbiasedPredictor_and_forall_le, isUnbiasedPredictor_iff x x₀ hε hc,
    isMinOn_iff]
  constructor
  · rintro ⟨⟨-, hw⟩, hmin⟩
    refine ⟨hw, fun v hv ↦ ?_⟩
    have h := hmin 0 v ((isUnbiasedPredictor_iff x x₀ hε hc 0 v).2 ⟨rfl, hv⟩) 0
    rw [hR w hw, hR v hv] at h
    exact le_of_add_le_add_left h
  · rintro ⟨hw, hmin⟩
    refine ⟨⟨rfl, hw⟩, fun c' w' hu β ↦ ?_⟩
    obtain ⟨rfl, hw'⟩ := (isUnbiasedPredictor_iff x x₀ hε hc c' w').1 hu
    rw [hR w hw, hR w' hw']
    exact add_le_add_right (hmin w' hw') _

/-- *The kriging system*: for a centred second-order residual field, {lean}`w` gives a best linear
unbiased predictor if and only if the bordered system $`\mathbf{K}w + \mathbf{F}\mu = \mathbf{k}`,
$`\mathbf{F}^Tw = f(x_0)` has a solution $`\mu`. No assumption is made on the ranks of $`\mathbf{K}`
and $`\mathbf{F}`. -/
theorem isBLUP_iff [IsFiniteMeasure P] [NeZero P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (w : ι → ℝ) :
    IsBLUP P ε f x x₀ w ↔ ∃ μ : Fin p → ℝ,
      obsCov P ε x *ᵥ w + designMatrix f x *ᵥ μ = crossCov P ε x x₀ ∧
        (designMatrix f x)ᵀ *ᵥ w = f x₀ := by
  rw [isBLUP_iff_isMinOn x x₀ hε hc]
  constructor
  · rintro ⟨hw, hmin⟩
    obtain ⟨μ, hμ⟩ := ((posSemidef_obsCov hε x).isMinOn_dotProduct_mulVec_sub_iff
      (designMatrix f x) (crossCov P ε x x₀) hw).1 hmin
    exact ⟨μ, hμ, hw⟩
  · rintro ⟨μ, hμ, hw⟩
    exact ⟨hw, ((posSemidef_obsCov hε x).isMinOn_dotProduct_mulVec_sub_iff
      (designMatrix f x) (crossCov P ε x x₀) hw).2 ⟨μ, hμ⟩⟩

/-- *Solvability of the kriging system*: for a second-order residual field the bordered system
$`\mathbf{K}w + \mathbf{F}\mu = \mathbf{k}`, $`\mathbf{F}^Tw = f(x_0)` has a solution whenever
$`f(x_0)` lies in the column space of $`\mathbf{F}^T`, whatever the ranks of $`\mathbf{K}` and
$`\mathbf{F}`. -/
theorem exists_krigingSystem [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hex : ∃ w, (designMatrix f x)ᵀ *ᵥ w = f x₀) :
    ∃ (w : ι → ℝ) (μ : Fin p → ℝ),
      obsCov P ε x *ᵥ w + designMatrix f x *ᵥ μ = crossCov P ε x x₀ ∧
        (designMatrix f x)ᵀ *ᵥ w = f x₀ :=
  (posSemidef_obsCov hε x).exists_mulVec_add_mulVec_eq_and_transpose_mulVec_eq
    (designMatrix f x) (exists_obsCov_mulVec_eq_crossCov x x₀ hε) hex

/-- *Solutions of the kriging system are best*: for a centred second-order residual field under a
finite measure, if $`\mathbf{K}w + \mathbf{F}\mu = \mathbf{k}` and $`\mathbf{F}^Tw = f(x_0)` then
{lean}`w` gives a best linear unbiased predictor. Unlike {name}`isBLUP_iff`, this allows the zero
measure, under which every weight vector is best. -/
theorem isBLUP_of_krigingSystem [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) {w : ι → ℝ} {μ : Fin p → ℝ}
    (hKw : obsCov P ε x *ᵥ w + designMatrix f x *ᵥ μ = crossCov P ε x x₀)
    (hw : (designMatrix f x)ᵀ *ᵥ w = f x₀) : IsBLUP P ε f x x₀ w := by
  rcases eq_zero_or_neZero P with rfl | hP
  · -- under the zero measure every integral is `0` and every weight vector is best
    exact ⟨fun β ↦ integral_zero_measure _, fun c' w' _ β ↦ by
      rw [ukMSE_def, ukMSE_def, integral_zero_measure, integral_zero_measure]⟩
  · exact (isBLUP_iff x x₀ hε hc w).2 ⟨μ, hKw, hw⟩

/-- *The mean squared error at a solution of the kriging system*: for a centred second-order
residual field under a finite measure, if $`\mathbf{K}w + \mathbf{F}\mu = \mathbf{k}` and
$`\mathbf{F}^Tw = f(x_0)` then the mean squared error of $`\sum_i w_i Z_{\beta}(x_i)` is
$`k_0 - w^T\mathbf{k} - \mu^Tf(x_0)` at every {lean}`β`. -/
theorem ukMSE_eq_of_krigingSystem [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) {w : ι → ℝ} {μ : Fin p → ℝ}
    (hKw : obsCov P ε x *ᵥ w + designMatrix f x *ᵥ μ = crossCov P ε x x₀)
    (hw : (designMatrix f x)ᵀ *ᵥ w = f x₀) (β : Fin p → ℝ) :
    ukMSE P ε f x x₀ β 0 w = Var[ε x₀; P] - w ⬝ᵥ crossCov P ε x x₀ - μ ⬝ᵥ f x₀ := by
  rw [ukMSE_eq_affineMSE_of_transpose_designMatrix_mulVec_eq P ε hw β,
    affineMSE_zero_eq_of_integral_eq_zero x x₀ hε hc, eq_sub_of_add_eq hKw, dotProduct_sub,
    ← dotProduct_transpose_mulVec, hw, dotProduct_comm μ]
  ring

/-- *The chosen weights are best*: for a centred second-order residual field, whenever $`f(x_0)`
lies in the column space of $`\mathbf{F}^T` (that is, an unbiased predictor exists),
{name}`blupWeights` gives a best linear unbiased predictor. -/
theorem isBLUP_blupWeights [IsFiniteMeasure P] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (hex : ∃ w, (designMatrix f x)ᵀ *ᵥ w = f x₀) :
    IsBLUP P ε f x x₀ (blupWeights P ε f x x₀) := by
  rw [blupWeights_def]
  obtain ⟨w, μ, hKw, hw⟩ := exists_krigingSystem x x₀ hε hex
  exact Classical.epsilon_spec ⟨w, isBLUP_of_krigingSystem x x₀ hε hc hKw hw⟩

/-! ### Uniqueness -/

omit [MeasurableSpace Ω] in
/-- The error of the predictor with the mean of two weight vectors is the mean of the two
errors. -/
private theorem ukError_midpoint (β : Fin p → ℝ) (w w' : ι → ℝ) (ω : Ω) :
    f x₀ ⬝ᵥ β + ε x₀ ω - 0 -
        ∑ i, ((2 : ℝ)⁻¹ • (w + w')) i * (f (x i) ⬝ᵥ β + ε (x i) ω) =
      ((f x₀ ⬝ᵥ β + ε x₀ ω - 0 - ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) +
        (f x₀ ⬝ᵥ β + ε x₀ ω - 0 - ∑ i, w' i * (f (x i) ⬝ᵥ β + ε (x i) ω))) / 2 := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc, add_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

/-- *Uniqueness of the best linear unbiased predictor*: for a second-order residual field,
any two best linear unbiased predictors agree almost surely, for every {lean}`β`, although their
weights need not agree. -/
theorem IsBLUP.ae_eq [IsFiniteMeasure P] (hε : IsSecondOrderField ε P) {w w' : ι → ℝ}
    (h : IsBLUP P ε f x x₀ w) (h' : IsBLUP P ε f x x₀ w') (β : Fin p → ℝ) :
    (fun ω ↦ ∑ i, w i * (f (x i) ⬝ᵥ β + ε (x i) ω)) =ᵐ[P]
      fun ω ↦ ∑ i, w' i * (f (x i) ⬝ᵥ β + ε (x i) ω) := by
  -- the mean of the two weight vectors is unbiased, so its mean squared error is not smaller
  have hU : IsUnbiasedPredictor P ε f x x₀ 0 ((2 : ℝ)⁻¹ • (w + w')) := fun β' ↦ by
    simp only [ukError_midpoint]
    rw [integral_div, integral_add ((memLp_ukError x x₀ hε β' 0 w).integrable one_le_two)
      ((memLp_ukError x x₀ hε β' 0 w').integrable one_le_two), h.1 β', h'.1 β', add_zero,
      zero_div]
  filter_upwards [ae_eq_of_integral_sq_le_integral_sq_midpoint
    (memLp_ukError (f := f) x x₀ hε β 0 w) (memLp_ukError x x₀ hε β 0 w')
    (by simpa only [ukMSE_def, ukError_midpoint] using h.ukMSE_le hU β)
    (by simpa only [ukMSE_def, ukError_midpoint] using h'.ukMSE_le hU β)] with ω hω
  linarith

end TauCeti
