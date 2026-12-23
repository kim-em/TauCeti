/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.InnerProductSpace.Comass
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm determinant as the volume of a frame

For a linear map $`L : U \to E` between finite-dimensional real inner product spaces and an
orthonormal basis $`b` of $`U` indexed by {forward_lean}`Fin k`, the Jacobian
{name}`LinearMap.normDet` of $`L` is the volume $`\|L b_1 \land \cdots \land L b_k\|` of the
parallelepiped spanned by the images of the basis vectors, measured by the Gram norm of the exterior
power. Both sides are square roots of the Gram determinant of $`L \circ b`.

Combined with the comass bound {name}`ContinuousAlternatingMap.le_opNorm_mul_norm_ιMulti`, this
gives the linear calibration inequality in Jacobian form,
$`\|\omega(L b_1, \ldots, L b_k)\| \le \|\omega\| \cdot \operatorname{normDet}(L)`. This is the form
in which a $`k`-form is compared with the $`k`-dimensional volume of a parametrized piece of a
submanifold, the integrand of the area formula.

## Main results

* {forward}`LinearMap.normDet_eq_norm_ιMulti`:
  $`\operatorname{normDet}(L) = \|L b_1 \land \cdots \land L b_k\|`.
* {forward}`ContinuousAlternatingMap.le_opNorm_mul_normDet`:
  $`\|\omega(L \circ b)\| \le \|\omega\| \cdot \operatorname{normDet}(L)`.
* {forward}`ContinuousAlternatingMap.apply_comp_orthonormalBasis_eq_normDet_mul_gramSchmidtNormed`:
  $`\omega(L \circ b) = \operatorname{normDet}(L) \cdot \omega(\operatorname{gramSchmidtNormed}(L \circ b))`.

## References

* H. Federer, _Geometric Measure Theory_, §1.8.1.
* R. Harvey and H. B. Lawson, _Calibrated geometries_, Acta Math. 148 (1982), Lemma II.3.5.
-/

public section

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The Jacobian $`\operatorname{normDet}(L)` of a linear map is the volume
$`\|L b_1 \land \cdots \land L b_k\|` of the image of any orthonormal basis {lean}`b` of its domain.
-/
theorem LinearMap.normDet_eq_norm_ιMulti (L : U →ₗ[ℝ] E) (b : OrthonormalBasis (Fin k) ℝ U) :
    L.normDet = ‖exteriorPower.ιMulti ℝ k (L ∘ b)‖ := by
  rw [← pow_left_inj₀ L.normDet_nonneg (norm_nonneg _) two_ne_zero, exteriorPower.norm_ιMulti_sq]
  simpa [Function.comp_def] using L.normDet_sq_eq_det_gram b

/-- *The linear calibration inequality* in Jacobian form: the value of a {lean}`k`-form on the image
of an orthonormal basis under {lean}`L` is at most its norm times the Jacobian of {lean}`L`. -/
theorem ContinuousAlternatingMap.le_opNorm_mul_normDet {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ω : E [⋀^Fin k]→L[ℝ] F) (L : U →ₗ[ℝ] E)
    (b : OrthonormalBasis (Fin k) ℝ U) : ‖ω (L ∘ b)‖ ≤ ‖ω‖ * L.normDet := by
  rw [L.normDet_eq_norm_ιMulti b]
  exact ω.le_opNorm_mul_norm_ιMulti _

/-- An alternating form evaluated on a mapped orthonormal basis is the geometric Jacobian
times its evaluation on the normalized Gram–Schmidt frame. -/
theorem ContinuousAlternatingMap.apply_comp_orthonormalBasis_eq_normDet_mul_gramSchmidtNormed
    (ω : E [⋀^Fin k]→L[ℝ] ℝ) (L : U →ₗ[ℝ] E) (b : OrthonormalBasis (Fin k) ℝ U) :
    ω (L ∘ b) = L.normDet * ω (InnerProductSpace.gramSchmidtNormed ℝ (L ∘ b)) := by
  let v := L ∘ b
  have h := congrArg (exteriorPower.formVectorPairing ω)
    (exteriorPower.ιMulti_eq_norm_smul_gramSchmidtNormed v)
  simpa [v, L.normDet_eq_norm_ιMulti b] using h
