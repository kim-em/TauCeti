/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.WeilIndex.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Basic.Real.Sign
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.LinearAlgebra.QuadraticForm.Spectrum
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# The real Weil index of a nondegenerate quadratic form

This file computes the Weil index {name}`Real.weilIndex` $`Q` of every nondegenerate quadratic form
$`Q` on $`\mathbb{R}^{\iota}` for the character $`\mathbf{e}(t) = \exp(2\pi i t)`: the damped Gauss
integrals $`G_\varepsilon(Q) = \int \mathbf{e}(Q(x)) \exp(-\pi \varepsilon |x|^2) \, dx` converge as
$`\varepsilon \to 0^+`, and $`\gamma(Q) = \exp(\pi i (p - q) / 4)` where
$`(p, q) = (\operatorname{sigPos}(Q), \operatorname{sigNeg}(Q))` is the signature of $`Q`. In
particular $`|\gamma(Q)| = 1`, and $`\gamma` is invariant under every isometry, since the signature
is ({name}`QuadraticMap.Equivalent.sigPos_eq`, {name}`QuadraticMap.Equivalent.sigNeg_eq`).

The computation has two steps.

* For a diagonal form $`\sum a_i x_i^2` the damped integral factors over the coordinates (Fubini,
  {name}`MeasureTheory.integral_fintype_prod_volume_eq_prod`), each factor is the one-variable
  complex Gaussian integral of {name}`Real.integral_fourierChar_smul_proj_zero_zero_mul`, and
  $`\gamma(\sum a_i x_i^2) = \prod \exp(\pi i \operatorname{sgn}(a_i) / 4)`
  ({forward}`Real.weilIndex_weightedSumSquares`).
* An orthogonal change of variables $`x \mapsto U x` preserves Lebesgue measure
  ({name}`Matrix.measurePreserving_mulVecLin_of_mem_orthogonalGroup`), the damping
  $`\exp(-\pi \varepsilon |x|^2)` ({name}`Matrix.sum_mulVec_sq_of_mem_orthogonalGroup`) and
  $`|\det A|`, so it preserves the Weil index
  ({forward}`Real.weilIndex_comp_mulVecLin_of_mem_orthogonalGroup`); this needs no convergence. The
  spectral theorem gives an orthogonal $`U` making $`Q \circ U` diagonal with nonzero coefficients
  ({name}`QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares`), and
  Sylvester's law of inertia ({name}`QuadraticForm.sigPos_of_equiv_weightedSumSquares`,
  {name}`QuadraticForm.sigNeg_of_equiv_weightedSumSquares`) counts the signs of the coefficients.

## Main results

* {forward}`Real.weilIndex_weightedSumSquares`:
  $`\gamma(\sum a_i x_i^2) = \exp(\pi i (\sum \operatorname{sgn}(a_i)) / 4)` when no $`a_i` is zero.
* {forward}`Real.weilIndex_weightedSumSquares_eq_prod`:
  $`\gamma(\sum a_i x_i^2) = \prod \gamma(a_i x^2)`.
* {forward}`Real.weilIndex_comp_mulVecLin_of_mem_orthogonalGroup`: orthogonal invariance.
* {forward}`Real.tendsto_integral_fourierChar_mul`: the damped integrals of a nondegenerate form
  converge, to $`|\det A|^{-1/2} \gamma(Q)`.
* {forward}`Real.weilIndex_eq_exp_sigPos_sub_sigNeg`: $`\gamma(Q) = \exp(\pi i (p - q) / 4)`.
* {forward}`Real.weilIndex_eq_of_equivalent`: isometry invariance, $`\gamma(Q) = \gamma(Q')` for
  equivalent forms.
* {forward}`Real.norm_weilIndex`: $`|\gamma(Q)| = 1` for nondegenerate $`Q`.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Filter Topology Complex Matrix
open scoped Real FourierTransform

namespace Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The damped Gauss integral of a diagonal form factors over the coordinates:
$`\int \mathbf{e}(\sum a_i x_i^2) \exp(-\pi \varepsilon |x|^2) \, dx = \prod (\pi / (\pi \varepsilon - 2\pi i a_i))^{1/2}`.
-/
theorem integral_fourierChar_weightedSumSquares_mul (a : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ι → ℝ, (𝐞 (QuadraticMap.weightedSumSquares ℝ a x) : ℂ) *
        cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) =
      ∏ i, (π / (π * ε - 2 * π * a i * I)) ^ (1 / 2 : ℂ) := by
  have hf : (fun x : ι → ℝ ↦ (𝐞 (QuadraticMap.weightedSumSquares ℝ a x) : ℂ) *
        cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)) =
      fun x ↦ ∏ i, cexp (-(π * ε - 2 * π * a i * I) * (x i : ℂ) ^ 2) := by
    funext x
    rw [fourierChar_apply, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hf, integral_fintype_prod_volume_eq_prod
    (fun i (t : ℝ) ↦ cexp (-(π * ε - 2 * π * a i * I) * (t : ℂ) ^ 2))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hb : 0 < (π * ε - 2 * π * a i * I : ℂ).re := by
    simpa using mul_pos Real.pi_pos hε
  exact integral_gaussian_complex hb

omit [DecidableEq ι] in
/-- For a diagonal form with no zero coefficient the damped Gauss integrals converge, to
$`\prod (i / (2a_i))^{1/2}`. -/
theorem tendsto_integral_fourierChar_weightedSumSquares_mul {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun ε : ℝ ↦
        ∫ x : ι → ℝ, (𝐞 (QuadraticMap.weightedSumSquares ℝ a x) : ℂ) *
          cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (∏ i, (I / (2 * a i)) ^ (1 / 2 : ℂ))) := by
  refine (tendsto_finsetProd _ fun i _ ↦
    tendsto_integral_fourierChar_smul_proj_zero_zero_mul (ha i)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_fourierChar_weightedSumSquares_mul a hε]
  exact Finset.prod_congr rfl fun i _ ↦ integral_fourierChar_smul_proj_zero_zero_mul (a i) hε

/-- One factor of the diagonal computation:
$`|2a|^{1/2} (i / (2a))^{1/2} = \exp(\pi i \operatorname{sgn}(a) / 4)`. -/
private theorem sqrt_abs_two_mul_mul_cpow {a : ℝ} (ha : a ≠ 0) :
    (√|2 * a| : ℂ) * (I / (2 * a)) ^ (1 / 2 : ℂ) = cexp (π * Real.sign a / 4 * I) := by
  have h := weilIndex_smul_proj_zero_zero ha
  rwa [weilIndex_eq_of_tendsto (tendsto_integral_fourierChar_smul_proj_zero_zero_mul ha),
    QuadraticMap.det_toMatrix'_polarBilin_smul_proj_zero_zero] at h

/-- *The real Weil index of a diagonal form.* If no $`a_i` is zero,
$`\gamma(\sum a_i x_i^2) = \exp(\pi i (\sum \operatorname{sgn}(a_i)) / 4)`. -/
theorem weilIndex_weightedSumSquares {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) :
    weilIndex (QuadraticMap.weightedSumSquares ℝ a) =
      cexp (π * (∑ i, Real.sign (a i)) / 4 * I) := by
  rw [weilIndex_eq_of_tendsto (tendsto_integral_fourierChar_weightedSumSquares_mul ha),
    QuadraticMap.det_toMatrix'_polarBilin_weightedSumSquares, Finset.abs_prod,
    Real.sqrt_prod _ fun i _ ↦ abs_nonneg _, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [sqrt_abs_two_mul_mul_cpow (ha _)]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]

/-- The real Weil index of a diagonal form is the product of its
one-dimensional indices: $`\gamma(\sum a_i x_i^2) = \prod \gamma(a_i x^2)`. -/
theorem weilIndex_weightedSumSquares_eq_prod {a : ι → ℝ} :
    weilIndex (QuadraticMap.weightedSumSquares ℝ a) =
      ∏ i, weilIndex (a i • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) := by
  by_cases ha : ∀ i, a i ≠ 0
  · rw [weilIndex_weightedSumSquares ha]
    simp_rw [weilIndex_smul_proj_zero_zero (ha _)]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    have hdet : ∏ j, 2 * a j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, mul_zero])
    rw [weilIndex_def, QuadraticMap.det_toMatrix'_polarBilin_weightedSumSquares, hdet]
    simp only [abs_zero, sqrt_zero, Complex.ofReal_zero, zero_mul]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi, weilIndex_def, QuadraticMap.det_toMatrix'_polarBilin_smul_proj_zero_zero]
    simp

/-- An orthogonal change of variables preserves the damped Gauss integrals. -/
theorem integral_fourierChar_comp_mulVecLin_mul_of_mem_orthogonalGroup (Q : QuadraticForm ℝ (ι → ℝ))
    {U : Matrix ι ι ℝ} (hU : U ∈ orthogonalGroup ι ℝ) (ε : ℝ) :
    ∫ x : ι → ℝ, (𝐞 (Q.comp U.mulVecLin x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) =
      ∫ x : ι → ℝ, (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) := by
  -- `Matrix.UnitaryGroup.toLinearEquiv ⟨U, hU⟩` is `Matrix.toLin' U`, i.e. `U.mulVecLin`, by
  -- definition.
  have hinj : Function.Injective U.mulVecLin := (UnitaryGroup.toLinearEquiv ⟨U, hU⟩).injective
  have hemb : MeasurableEmbedding U.mulVecLin :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).measurableEmbedding
  refine Eq.trans ?_ ((measurePreserving_mulVecLin_of_mem_orthogonalGroup hU).integral_comp hemb
    fun x : ι → ℝ ↦ (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2))
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hsum : ∑ i, ((U *ᵥ x) i : ℂ) ^ 2 = ∑ i, (x i : ℂ) ^ 2 := by
    exact_mod_cast sum_mulVec_sq_of_mem_orthogonalGroup hU x
  simp only [QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hsum]

/-- *Orthogonal invariance of the real Weil index.* For an orthogonal matrix {lean}`U`,
$`\gamma(Q \circ U) = \gamma(Q)`. This holds whether or not the damped integrals converge. -/
theorem weilIndex_comp_mulVecLin_of_mem_orthogonalGroup (Q : QuadraticForm ℝ (ι → ℝ))
    {U : Matrix ι ι ℝ} (hU : U ∈ orthogonalGroup ι ℝ) :
    weilIndex (Q.comp U.mulVecLin) = weilIndex Q := by
  -- The factor `det U * det U = 1` drops out of the Gram determinant.
  have hdet (A : Matrix ι ι ℝ) : (Uᵀ * A * U).det = A.det := by
    rw [det_mul, det_mul, det_transpose]
    linear_combination A.det * TauCeti.det_mul_self_of_mem_orthogonalGroup hU
  rw [weilIndex_def, weilIndex_def, QuadraticMap.toMatrix'_polarBilin_comp_mulVecLin, hdet]
  simp_rw [integral_fourierChar_comp_mulVecLin_mul_of_mem_orthogonalGroup Q hU]

/-- *The real Weil index of a nondegenerate form.* $`\gamma(Q) = \exp(\pi i (p - q) / 4)` for
{lean}`Q` of signature $`(p, q) = (\operatorname{sigPos}(Q), \operatorname{sigNeg}(Q))`. -/
theorem weilIndex_eq_exp_sigPos_sub_sigNeg {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    weilIndex Q = cexp (π * ((sigPos Q : ℤ) - sigNeg Q : ℤ) / 4 * I) := by
  obtain ⟨U, hU, w, hw, hQw⟩ :=
    QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares hQ
  have he : Q.Equivalent (QuadraticMap.weightedSumSquares ℝ w) := by
    rw [← hQw]
    exact (QuadraticMap.equivalent_comp_mulVecLin Q hU).symm
  rw [← weilIndex_comp_mulVecLin_of_mem_orthogonalGroup Q hU, hQw, weilIndex_weightedSumSquares hw,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares he,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares he,
    Real.sum_sign_eq_ncard_pos_sub_ncard_neg hw]
  push_cast
  ring

/-- *Isometry invariance of the real Weil index.* Equivalent forms have the same Weil index:
for nondegenerate forms because the signature is an isometry invariant, and for degenerate forms
because both sides are the junk value $`0`. -/
theorem weilIndex_eq_of_equivalent {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : QuadraticForm ℝ (ι → ℝ)} {Q' : QuadraticForm ℝ (κ → ℝ)} (h : Q.Equivalent Q') :
    weilIndex Q = weilIndex Q' := by
  have hnd := h.some.nondegenerate_polarBilin_iff
  by_cases hQ : (QuadraticMap.polarBilin Q).Nondegenerate
  · rw [weilIndex_eq_exp_sigPos_sub_sigNeg hQ, weilIndex_eq_exp_sigPos_sub_sigNeg (hnd.mp hQ),
      h.sigPos_eq, h.sigNeg_eq]
  · rw [weilIndex_eq_zero_of_not_nondegenerate hQ,
      weilIndex_eq_zero_of_not_nondegenerate (mt hnd.mpr hQ)]

/-- *The real Weil index has absolute value one* for every nondegenerate form. -/
theorem norm_weilIndex {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) : ‖weilIndex Q‖ = 1 := by
  rw [weilIndex_eq_exp_sigPos_sub_sigNeg hQ]
  exact_mod_cast Complex.norm_exp_ofReal_mul_I (π * ((sigPos Q : ℤ) - sigNeg Q : ℤ) / 4)

/-- *The damped Gauss integrals of a nondegenerate form converge*, to $`|\det A|^{-1/2} \gamma(Q)`.
-/
theorem tendsto_integral_fourierChar_mul {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ι → ℝ, (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2))
      (𝓝[>] 0)
      (𝓝 ((√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| : ℂ)⁻¹ *
        weilIndex Q)) := by
  obtain ⟨U, hU, w, hw, hQw⟩ :=
    QuadraticMap.exists_mem_orthogonalGroup_comp_mulVecLin_eq_weightedSumSquares hQ
  have h := tendsto_integral_fourierChar_weightedSumSquares_mul hw
  rw [← hQw] at h
  simp_rw [integral_fourierChar_comp_mulVecLin_mul_of_mem_orthogonalGroup Q hU] at h
  have hdet : (√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| : ℂ) ≠ 0 := by
    have := LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ
    exact_mod_cast (Real.sqrt_pos.mpr (abs_pos.mpr this)).ne'
  rwa [weilIndex_eq_of_tendsto h, inv_mul_cancel_left₀ hdet]

end Real
