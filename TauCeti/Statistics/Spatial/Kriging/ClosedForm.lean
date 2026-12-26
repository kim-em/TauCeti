/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Universal
import TauCeti.Analysis.Matrix.PosSemidef.EqualityConstrained
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Universal and ordinary kriging in closed form

For a random field $`Z_{\beta}(t) = f(t) \cdot \beta + \varepsilon(t)` with known regressors
$`f : T \to \operatorname{Fin}(p) \to \mathbb{R}`, an unknown trend parameter $`\beta` and a centred
second-order residual field $`\varepsilon`, write $`\mathbf{F} = \operatorname{designMatrix}(f, x)`,
$`\mathbf{K} = \operatorname{obsCov}(P, \varepsilon, x)`,
$`\mathbf{k} = \operatorname{crossCov}(P, \varepsilon, x, x_0)` and
$`k_0 = \operatorname{Var}(\varepsilon(x_0))`. When $`\mathbf{K}` is nonsingular and $`\mathbf{F}`
has full column rank, the kriging system of {name}`TauCeti.isBLUP_iff` has an explicit solution,
given through the generalized least-squares estimate of $`\beta`.

## Main definitions

* {forward}`TauCeti.glsMatrix` $`K` $`F`: the generalized least-squares matrix
  $`(\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F})^{-1}\mathbf{F}^T\mathbf{K}^{-1}`, so that
  $`\operatorname{glsMatrix}(K, F)\,\mathbf{z}` is the generalized least-squares estimate
  $`\mathbf{b}` from the data $`\mathbf{z}`.

## Main results

* {forward}`TauCeti.glsMatrix_mul_eq_one`: {forward}`TauCeti.glsMatrix` of $`K` and $`F` is a left
  inverse of $`F` whenever $`\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F}` is invertible.
* {forward}`TauCeti.transpose_mul_inv_mul_glsMatrix`,
  {forward}`TauCeti.transpose_mulVec_inv_mulVec_gls_residual`: the GLS matrix satisfies the normal
  equations, and its residual is orthogonal to the design matrix with respect to $`\mathbf{K}^{-1}`.
* {forward}`TauCeti.glsMatrix_mul_eq_one_of_posDef`: for positive definite $`\mathbf{K}` and
  $`\mathbf{F}` of full column rank, $`\operatorname{glsMatrix}(K, F)\, F = 1`.
* {forward}`TauCeti.transpose_glsMatrix`: for symmetric $`\mathbf{K}^{-1}`,
  $`\operatorname{glsMatrix}(K, F)^T = \mathbf{K}^{-1}\mathbf{F}(\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F})^{-1}`.
* {forward}`TauCeti.glsMatrix_smul`:
  $`\operatorname{glsMatrix}(c K, F) = \operatorname{glsMatrix}(K, F)` for $`c \ne 0`.
* {forward}`TauCeti.inv_dotProduct_contrast_eq`: the quadratic form of the contrasts $`A^Ty` for
  $`A^TSA` is the quadratic form of the generalized least-squares residual for $`S`.
* {forward}`TauCeti.glsMatrix_one_one_mulVec`: for identity covariance and a constant mean, the GLS
  estimate is the sample mean.
* {forward}`TauCeti.isBLUP_universalKriging`: for nonsingular $`\mathbf{K}` and $`\mathbf{F}` of
  full column rank, the weights
  $`\mathbf{K}^{-1}\mathbf{k} + \mathbf{K}^{-1}\mathbf{F}(\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F})^{-1}g`,
  with $`g = f(x_0) - \mathbf{F}^T\mathbf{K}^{-1}\mathbf{k}`, give the best linear unbiased
  predictor; it equals
  $`f(x_0)^T\mathbf{b} + \mathbf{k}^T\mathbf{K}^{-1}(\mathbf{Z} - \mathbf{F}\mathbf{b})`, and its
  mean squared error is
  $`k_0 - \mathbf{k}^T\mathbf{K}^{-1}\mathbf{k} + g^T(\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F})^{-1}g`.
* {forward}`TauCeti.isBLUP_ordinaryKriging`: for a constant mean ($`p = 1`, $`f \equiv 1`), at least
  one site and nonsingular $`\mathbf{K}`, with $`\mathbf{e}` the vector of ones, the weights
  $`\mathbf{K}^{-1}\mathbf{k} + ((1 - \mathbf{e}^T\mathbf{K}^{-1}\mathbf{k})/(\mathbf{e}^T\mathbf{K}^{-1}\mathbf{e})) \mathbf{K}^{-1}\mathbf{e}`
  give the best linear unbiased predictor; they sum to $`1`, and its mean squared error is
  $`k_0 - \mathbf{k}^T\mathbf{K}^{-1}\mathbf{k} + (1 - \mathbf{e}^T\mathbf{K}^{-1}\mathbf{k})^2/(\mathbf{e}^T\mathbf{K}^{-1}\mathbf{e})`.

Here $`(\cdot)^{-1}` is {name}`Matrix.inv`, which is $`0` for a singular matrix, so the closed forms
assume nonsingularity. The kriging theorems assume a finite measure, not necessarily nonzero; a
probability measure is the case of interest.

The definition of {forward (full := TauCeti.glsMatrix)}`glsMatrix` and the statement and proof of
the universal kriging theorem are adapted from
[MSSS/Geostatistics/Kriging.lean](https://github.com/bjbraams/lean-MSSS/blob/main/MSSS/Geostatistics/Kriging.lean)
of B. Braams, [lean-MSSS](https://github.com/bjbraams/lean-MSSS)
({url}`https://github.com/bjbraams/lean-MSSS`) ({forward (full := TauCeti.glsMatrix)}`glsMatrix`,
{forward (full := TauCeti.isBLUP_universalKriging)}`isBLUP_universalKriging`).

## References

* M. L. Stein, _Interpolation of Spatial Data: Some Theory for Kriging_, Springer Series in
  Statistics, Springer, 1999, §1.5, (10)–(11), p. 8.
* C. Gaetan, X. Guyon, _Spatial Statistics and Modeling_, Springer Series in Statistics,
  Springer, 2010, Proposition 1.10, (1.36)–(1.37), p. 44.
* M. N. M. van Lieshout, _Theory of Spatial Statistics: A Concise Introduction_, Chapman and
  Hall/CRC, 2019, Theorem 2.4, (2.12)–(2.13), p. 31, and §2.10, (2.14)–(2.15), pp. 32–33.
* J.-P. Chilès, P. Delfiner, _Geostatistics: Modeling Spatial Uncertainty_, 2nd ed., Wiley,
  2012, (3.17)–(3.18), p. 164.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

section GLS

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]

/-- The *generalized least-squares matrix*
$`(\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F})^{-1}\mathbf{F}^T\mathbf{K}^{-1}` of a covariance matrix
$`\mathbf{K}` and a design matrix $`\mathbf{F}`: $`\operatorname{glsMatrix}(K, F)\,\mathbf{z}` is
the generalized least-squares estimate of the trend parameter from the data $`\mathbf{z}`. Here
$`(\cdot)^{-1}` is {name}`Matrix.inv`, which is $`0` for a singular matrix. -/
noncomputable def glsMatrix (K : Matrix ι ι R) (F : Matrix ι κ R) : Matrix κ ι R :=
  (Fᵀ * K⁻¹ * F)⁻¹ * Fᵀ * K⁻¹

theorem glsMatrix_def (K : Matrix ι ι R) (F : Matrix ι κ R) :
    glsMatrix K F = (Fᵀ * K⁻¹ * F)⁻¹ * Fᵀ * K⁻¹ :=
  (rfl)

/-- The generalized least-squares matrix is a left inverse of the design matrix whenever
$`\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F}` is invertible. -/
theorem glsMatrix_mul_eq_one {K : Matrix ι ι R} {F : Matrix ι κ R}
    (h : IsUnit (Fᵀ * K⁻¹ * F).det) : glsMatrix K F * F = 1 := by
  rw [glsMatrix_def, Matrix.mul_assoc _ K⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ,
    nonsing_inv_mul _ h]

/-- The generalized least-squares matrix satisfies the matrix normal equations. -/
theorem transpose_mul_inv_mul_glsMatrix {K : Matrix ι ι R} {F : Matrix ι κ R}
    (h : IsUnit (Fᵀ * K⁻¹ * F).det) :
    Fᵀ * K⁻¹ * F * glsMatrix K F = Fᵀ * K⁻¹ := by
  simp only [glsMatrix_def, ← Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.one_mul]

/-- The GLS residual is orthogonal to the design matrix with respect to $`K^{-1}`. -/
theorem transpose_mulVec_inv_mulVec_gls_residual {K : Matrix ι ι R} {F : Matrix ι κ R}
    (h : IsUnit (Fᵀ * K⁻¹ * F).det) (z : ι → R) :
    Fᵀ *ᵥ (K⁻¹ *ᵥ (z - F *ᵥ (glsMatrix K F *ᵥ z))) = 0 := by
  simp only [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    transpose_mul_inv_mul_glsMatrix h, sub_self]

/-- For a symmetric $`\mathbf{K}^{-1}`, the transpose of the generalized least-squares matrix is
$`\mathbf{K}^{-1}\mathbf{F}(\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F})^{-1}`. -/
theorem transpose_glsMatrix {K : Matrix ι ι R} (hK : K⁻¹.IsSymm) (F : Matrix ι κ R) :
    (glsMatrix K F)ᵀ = K⁻¹ * F * (Fᵀ * K⁻¹ * F)⁻¹ := by
  rw [glsMatrix_def, transpose_mul, transpose_mul, transpose_transpose, hK.eq,
    (hK.inv_transpose_mul_mul F).eq]
  simp only [Matrix.mul_assoc]

/-- For a real positive definite $`\mathbf{K}` and a matrix $`\mathbf{F}` of full column rank, the
generalized least-squares matrix is a left inverse of $`\mathbf{F}`. -/
theorem glsMatrix_mul_eq_one_of_posDef {K : Matrix ι ι ℝ} (hK : K.PosDef) {F : Matrix ι κ ℝ}
    (hF : Function.Injective F.mulVec) : glsMatrix K F * F = 1 :=
  glsMatrix_mul_eq_one (hK.isUnit_det_transpose_mul_inv_mul hF)

/-- The generalized least-squares matrix does not depend on the scale of the covariance matrix. -/
theorem glsMatrix_smul {𝕜 : Type*} [Field 𝕜] {c : 𝕜} (hc : c ≠ 0) (K : Matrix ι ι 𝕜)
    (F : Matrix ι κ 𝕜) : glsMatrix (c • K) F = glsMatrix K F := by
  simp only [glsMatrix_def, nonsing_inv_smul, Matrix.mul_smul, Matrix.smul_mul, inv_inv,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {μ : Type*} [Fintype μ] [DecidableEq μ]
  {X : Matrix ι κ ℝ} {A : Matrix ι μ ℝ} {S : Matrix ι ι ℝ}

/-- *The quadratic form of the contrasts.* For $`\mathbf{X}` of full column rank $`q` and $`n - q`
independent contrasts {lean}`A`, the quadratic form of the inverse of $`A^TSA` at the contrasts
$`A^Ty` is the quadratic form of $`S^{-1}` at the generalized least-squares residual of {lean}`y`.
-/
theorem inv_dotProduct_contrast_eq (hX : Function.Injective X.mulVec) (hA : Aᵀ * X = 0)
    (hAr : Function.Injective A.mulVec) (hcard : Fintype.card μ + Fintype.card κ = Fintype.card ι)
    (hS : S.PosDef) (y : ι → ℝ) :
    (Aᵀ *ᵥ y) ⬝ᵥ ((Aᵀ * S * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) =
      (y - X *ᵥ (glsMatrix S X *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ (y - X *ᵥ (glsMatrix S X *ᵥ y))) := by
  have hSu : IsUnit S.det := (isUnit_iff_isUnit_det _).1 hS.isUnit
  have hASA : IsUnit (Aᵀ * S * A).det := (isUnit_iff_isUnit_det _).1 (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hS.conjTranspose_mul_mul_same hAr).isUnit)
  set r := y - X *ᵥ (glsMatrix S X *ᵥ y) with hr
  -- the residual `r` has the same contrasts as `y`
  have hAy : Aᵀ *ᵥ y = Aᵀ *ᵥ r := by
    rw [hr, mulVec_sub, mulVec_mulVec, hA, zero_mulVec, sub_zero]
  -- `S⁻¹ r` is orthogonal to the columns of `𝐗`, hence in the range of `A`
  obtain ⟨c, hc⟩ : ∃ c, A *ᵥ c = S⁻¹ *ᵥ r := by
    have hker := ker_mulVecLin_eq_span_of_dotProduct_eq_zero (x := A.col) (A := Xᵀ) hcard
      (mulVec_injective_iff.1 hAr) (mulVec_injective_iff.1 hX)
      fun i j ↦ congrFun (congrFun hA i) j
    have hmem : S⁻¹ *ᵥ r ∈ LinearMap.ker Xᵀ.mulVecLin :=
      transpose_mulVec_inv_mulVec_gls_residual (hS.isUnit_det_transpose_mul_inv_mul hX) y
    rwa [hker, ← range_mulVecLin] at hmem
  have hrc : r = S *ᵥ (A *ᵥ c) := by
    rw [hc, mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
  have hArc : Aᵀ *ᵥ r = (Aᵀ * S * A) *ᵥ c := by
    rw [hrc, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hAy, ← hc, hArc, mulVec_mulVec, nonsing_inv_mul _ hASA, one_mulVec, ← hArc,
    ← dotProduct_transpose_mulVec, dotProduct_comm]

/-- For the identity covariance matrix and a constant mean, the generalized least-squares estimate
is the sample mean. -/
theorem glsMatrix_one_one_mulVec (y : ι → ℝ) :
    glsMatrix 1 (Matrix.of fun (_ : ι) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ y =
      fun _ ↦ (∑ j, y j) / Fintype.card ι := by
  ext i
  simp [glsMatrix_def, inv_subsingleton, mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
    Finset.mul_sum, div_eq_inv_mul, Subsingleton.elim i 0]

end GLS

variable {Ω T ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {p : ℕ}
  {P : Measure Ω} [IsFiniteMeasure P] {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} (x : ι → T) (x₀ : T)

/-- *Universal kriging*: for a centred second-order residual field under a finite measure, a
nonsingular covariance matrix $`\mathbf{K}` and a design matrix $`\mathbf{F}` of full column rank,
the weights
$`w = \mathbf{K}^{-1}\mathbf{k} + \mathbf{K}^{-1}\mathbf{F}(\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F})^{-1}g`,
with $`g = f(x_0) - \mathbf{F}^T\mathbf{K}^{-1}\mathbf{k}`, give a best linear unbiased predictor;
for all data $`\mathbf{z}` it equals
$`f(x_0)^T\mathbf{b} + \mathbf{k}^T\mathbf{K}^{-1}(\mathbf{z} - \mathbf{F}\mathbf{b})`, with
$`\mathbf{b} = \operatorname{glsMatrix}(K, F)\,\mathbf{z}` the generalized least-squares estimate;
and its mean squared error is
$`k_0 - \mathbf{k}^T\mathbf{K}^{-1}\mathbf{k} + g^T(\mathbf{F}^T\mathbf{K}^{-1}\mathbf{F})^{-1}g` at
every $`\beta`. -/
theorem isBLUP_universalKriging (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0)
    (hK : IsUnit (obsCov P ε x).det) (hF : Function.Injective (designMatrix f x).mulVec) :
    let K := obsCov P ε x
    let F := designMatrix f x
    let k := crossCov P ε x x₀
    let g := f x₀ - Fᵀ *ᵥ (K⁻¹ *ᵥ k)
    let w := K⁻¹ *ᵥ k + K⁻¹ *ᵥ (F *ᵥ ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g))
    IsBLUP P ε f x x₀ w ∧
      (∀ z : ι → ℝ, w ⬝ᵥ z = f x₀ ⬝ᵥ (glsMatrix K F *ᵥ z) +
        k ⬝ᵥ (K⁻¹ *ᵥ (z - F *ᵥ (glsMatrix K F *ᵥ z)))) ∧
      ∀ β, ukMSE P ε f x x₀ β 0 w =
        Var[ε x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) + g ⬝ᵥ ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g) := by
  intro K F k g w
  have hK' : IsUnit K.det := hK
  have hKpos : K.PosDef := posDef_obsCov_of_isUnit_det hε x hK
  have hB : IsUnit (Fᵀ * K⁻¹ * F).det := hKpos.isUnit_det_transpose_mul_inv_mul hF
  have hKs : K⁻¹.IsSymm := hKpos.inv.isHermitian.isSymm
  -- `w` solves the kriging system with the multiplier `−(𝐅ᵀ𝐊⁻¹𝐅)⁻¹g`
  have hKw : K *ᵥ w + F *ᵥ (-((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g)) = k := by
    simp only [w, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hK',
      Matrix.one_mul, one_mulVec, mulVec_neg]
    abel
  have hw : Fᵀ *ᵥ w = f x₀ := by
    simp only [w, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hB,
      one_mulVec, g]
    abel
  refine ⟨isBLUP_of_krigingSystem x x₀ hε hc hKw hw, fun z ↦ ?_, fun β ↦ ?_⟩
  · -- `w = Gᵀ f(x₀) + (𝐊⁻¹(1 − 𝐅G))ᵀ 𝐤` with `G = glsMatrix K F`
    have hwG : w = (glsMatrix K F)ᵀ *ᵥ f x₀ + (K⁻¹ * (1 - F * glsMatrix K F))ᵀ *ᵥ k := by
      simp only [transpose_mul, transpose_sub, transpose_one, hKs.eq, transpose_glsMatrix hKs,
        w, g, Matrix.sub_mul, Matrix.one_mul, mulVec_sub, sub_mulVec, mulVec_mulVec,
        Matrix.mul_assoc]
      abel
    rw [dotProduct_comm w, hwG, dotProduct_add, dotProduct_transpose_mulVec,
      dotProduct_transpose_mulVec]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
  · -- `wᵀ𝐤 = 𝐤ᵀ𝐊⁻¹𝐤 + qᵀ𝐅ᵀ𝐊⁻¹𝐤` with `q = (𝐅ᵀ𝐊⁻¹𝐅)⁻¹g`
    have hwk : w ⬝ᵥ k = k ⬝ᵥ (K⁻¹ *ᵥ k) +
        ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g) ⬝ᵥ (Fᵀ *ᵥ (K⁻¹ *ᵥ k)) := by
      rw [add_dotProduct, dotProduct_comm _ k, dotProduct_comm _ k,
        hKs.dotProduct_mulVec_comm (x := k) (y := F *ᵥ _), dotProduct_transpose_mulVec,
        dotProduct_comm (F *ᵥ _)]
    rw [ukMSE_eq_of_krigingSystem x x₀ hε hc hKw hw β, hwk, dotProduct_comm g, neg_dotProduct]
    simp only [g, dotProduct_sub]
    ring

/-- *Ordinary kriging*: for a constant unknown mean ($`p = 1`, $`f \equiv 1`), a centred
second-order residual field under a finite measure, at least one site and a nonsingular covariance
matrix $`\mathbf{K}`, with $`\mathbf{e}` the vector of ones, the weights
$`w = \mathbf{K}^{-1}\mathbf{k} + ((1 - \mathbf{e}^T\mathbf{K}^{-1}\mathbf{k})/(\mathbf{e}^T\mathbf{K}^{-1}\mathbf{e})) \mathbf{K}^{-1}\mathbf{e}`
give a best linear unbiased predictor; they sum to $`1`, and its mean squared error is
$`k_0 - \mathbf{k}^T\mathbf{K}^{-1}\mathbf{k} + (1 - \mathbf{e}^T\mathbf{K}^{-1}\mathbf{k})^2/(\mathbf{e}^T\mathbf{K}^{-1}\mathbf{e})`
at every $`\beta`. -/
theorem isBLUP_ordinaryKriging [Nonempty ι] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (hK : IsUnit (obsCov P ε x).det) :
    let K := obsCov P ε x
    let k := crossCov P ε x x₀
    let one : ι → ℝ := fun _ ↦ 1
    let w := K⁻¹ *ᵥ k + ((1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) / (one ⬝ᵥ (K⁻¹ *ᵥ one))) • (K⁻¹ *ᵥ one)
    IsBLUP P ε (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ w ∧ ∑ i, w i = 1 ∧
      ∀ β, ukMSE P ε (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ β 0 w =
        Var[ε x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) +
          (1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) ^ 2 / (one ⬝ᵥ (K⁻¹ *ᵥ one)) := by
  intro K k one w
  have hK' : IsUnit K.det := hK
  have hKpos : K.PosDef := posDef_obsCov_of_isUnit_det hε x hK
  have hKs : K⁻¹.IsSymm := hKpos.inv.isHermitian.isSymm
  -- the multiplier `a = (1 − 𝐞ᵀ𝐊⁻¹𝐤)/(𝐞ᵀ𝐊⁻¹𝐞)`, so that `w = 𝐊⁻¹𝐤 + a 𝐊⁻¹𝐞`
  set a := (1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) / (one ⬝ᵥ (K⁻¹ *ᵥ one)) with ha
  -- `𝐞ᵀ𝐊⁻¹𝐞 > 0`, since `𝐊⁻¹` is positive definite and `𝐞 ≠ 0`
  have hs : 0 < one ⬝ᵥ (K⁻¹ *ᵥ one) := by
    simpa only [star_trivial] using hKpos.inv.dotProduct_mulVec_pos
      (x := one) fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary ι))
  have hsum : one ⬝ᵥ w = 1 := by
    simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hKw : K *ᵥ w + designMatrix (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x *ᵥ (fun _ ↦ -a) = k := by
    simp only [w, ha, mulVec_add, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hK', one_mulVec,
      designMatrix_mulVec]
    ext i
    simp [dotProduct, one]
  -- `one` is the constant vector `1`, so `one ⬝ᵥ w` is the sum of the weights
  have hsum' : ∑ i, w i = 1 := (one_dotProduct w).symm.trans hsum
  have hw : (designMatrix (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x)ᵀ *ᵥ w = fun _ ↦ 1 := by
    rw [transpose_designMatrix_mulVec]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, hsum']
  refine ⟨isBLUP_of_krigingSystem x x₀ hε hc hKw hw, hsum', fun β ↦ ?_⟩
  -- `wᵀ𝐤 = 𝐤ᵀ𝐊⁻¹𝐤 + a 𝐞ᵀ𝐊⁻¹𝐤`
  have hwk : w ⬝ᵥ k = k ⬝ᵥ (K⁻¹ *ᵥ k) + a * (one ⬝ᵥ (K⁻¹ *ᵥ k)) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm _ k, dotProduct_comm _ k,
      hKs.dotProduct_mulVec_comm (x := k) (y := one)]
  have hμ : (fun _ : Fin 1 ↦ -a) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = -a := by
    simp [dotProduct]
  rw [ukMSE_eq_of_krigingSystem x x₀ hε hc hKw hw β, hwk, hμ, ha]
  field_simp
  ring

end TauCeti
