/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit tangent of an input end of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers $`c(j)` of its input ends, of nonzero
scales $`a(j)`, with an output end at $`\infty`. The input end $`i` is the end $`0` of the pair of
pants moved by $`A(w) = c(i) + a(i) w`, read in the band chart $`\psi_i = A \circ \varphi'_0`
({name}`TauCeti.Floer.movingEndBandChart` applied to $`c`, $`a` and $`\operatorname{some}(i)`). This
file computes the rotation part of that chart: the derivative of $`\psi_i` along $`\partial s`,
divided by the conformal scale, is the unit tangent $`|a(i)|^{-1} a(i) \tau_0` of the end, read as a
complex number ({forward}`TauCeti.Floer.movingEndsInputUnitTangent`,
{forward}`TauCeti.Floer.inv_scale_smul_fderiv_movingEndBandChart_chart`), for the unit tangent
$`\tau_0` of $`\varphi'_0` ({name}`TauCeti.Floer.endUnitTangent`). It depends only on the angular
coordinate, is continuous, and is a unit vector.

These are the counterparts at an input end of the statements about
{name}`TauCeti.Floer.endUnitTangent` in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model`.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product.
-/

public section

open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)

namespace TauCeti

namespace Floer

/-- *The unit tangent of an input end of a sphere with moving input ends.* The input end of scale
{lean}`a` is the end $`0` of the pair of pants moved by $`w \mapsto c + a w`, so the derivative of
its chart along $`\partial s` is {lean}`a` times that of the positive end chart $`\varphi'_0`, read
as complex numbers. Its unit tangent at {lean}`ζ` is the unit tangent of $`\varphi'_0`
({name}`TauCeti.Floer.endUnitTangent`) rotated by the argument of {lean}`a`:
$`|a|^{-1} a \tau_0(\zeta)`. -/
noncomputable def movingEndsInputUnitTangent (a : ℂ) (ζ : ℝ × ℝ) : ℝ × ℝ :=
  ‖a‖⁻¹ • Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm (endUnitTangent zero ζ))

theorem movingEndsInputUnitTangent_def (a : ℂ) (ζ : ℝ × ℝ) :
    movingEndsInputUnitTangent a ζ =
      ‖a‖⁻¹ •
        Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm (endUnitTangent zero ζ)) :=
  (rfl)

/-- The unit tangent of an input end depends only on the angular coordinate. -/
theorem movingEndsInputUnitTangent_eq_of_snd_eq (a : ℂ) {ζ ζ' : ℝ × ℝ} (h : ζ.2 = ζ'.2) :
    movingEndsInputUnitTangent a ζ = movingEndsInputUnitTangent a ζ' := by
  rw [movingEndsInputUnitTangent_def, movingEndsInputUnitTangent_def,
    endUnitTangent_eq_of_snd_eq zero h]

/-- The unit tangent of an input end is continuous. -/
theorem continuous_movingEndsInputUnitTangent (a : ℂ) :
    Continuous (movingEndsInputUnitTangent a) := by
  have := continuous_endUnitTangent zero
  unfold movingEndsInputUnitTangent
  fun_prop

/-- *The unit tangent of an input end is a unit vector*, for a nonzero scale. -/
theorem fst_movingEndsInputUnitTangent_sq_add_snd_sq {a : ℂ} (ha : a ≠ 0) (ζ : ℝ × ℝ) :
    (movingEndsInputUnitTangent a ζ).1 ^ 2 + (movingEndsInputUnitTangent a ζ).2 ^ 2 = 1 := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hsq (z : ℂ) : (Complex.equivRealProdCLM z).1 ^ 2 + (Complex.equivRealProdCLM z).2 ^ 2 =
      ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.equivRealProdCLM_apply]
    ring
  have he : ‖Complex.equivRealProdCLM.symm (endUnitTangent zero ζ)‖ ^ 2 = 1 := by
    rw [← hsq, ContinuousLinearEquiv.apply_symm_apply, fst_endUnitTangent_sq_add_snd_sq]
  simp only [movingEndsInputUnitTangent_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow,
    ← mul_add, hsq, norm_mul, he, inv_pow]
  field_simp

/-- *The rotation part of the chart of an input end.* For a nonzero scale {lean}`a i`, the
derivative of the chart $`\psi_i` of the input end {lean}`i` along $`\partial s`, divided by the
conformal scale of its band chart, is the unit tangent of the input end. -/
theorem inv_scale_smul_fderiv_movingEndBandChart_chart {ι : Type*} [Finite ι] {c a : ι → ℂ}
    {i : ι} (ha : ∀ j, some i = some j → a j ≠ 0) (ζ : ℝ × ℝ) :
    ((movingEndBandChart c a (some i) ha).scale ζ)⁻¹ •
        fderiv ℝ (movingEndBandChart c a (some i) ha).chart ζ (1, 0) =
      movingEndsInputUnitTangent (a i) ζ := by
  have := Fintype.ofFinite ι
  have hai : a i ≠ 0 := ha i rfl
  -- The conformal scale is `|a i|` times that of `φ'_0`.
  have hs :
      (movingEndBandChart c a (some i) ha).scale ζ = ‖a i‖ * positiveEndChartScale zero ζ := by
    have ha' : ‖a i‖ ≠ 0 := norm_ne_zero_iff.2 hai
    rw [movingEndBandChart_scale, movingEndCenter_some, positiveEndChartScale_apply,
      endCenter_zero, sub_zero, ← realChart_sub_div_movingEndChart_some hai,
      TauCeti.Complex.equivRealProdCLM_symm_realChart, norm_div]
    field_simp
  -- The chart is `φ'_0` moved by `w ↦ c i + a i w`, whose derivative is multiplication by `a i`.
  have hd : fderiv ℝ (movingEndBandChart c a (some i) ha).chart ζ (1, 0) =
      Complex.equivRealProdCLM
        (a i * Complex.equivRealProdCLM.symm (fderiv ℝ (positiveEndChart zero) ζ (1, 0))) := by
    rw [movingEndBandChart_chart, movingEndChart_some,
      ← realChart_add_mul_comp_positiveEndChart_zero]
    exact fderiv_realChart_add_mul_comp_positiveEndChart_one_zero zero (c i) (a i) ζ
  rw [hs, hd, movingEndsInputUnitTangent_def, endUnitTangent_def]
  simp only [smul_apply, map_smul, mul_smul_comm, smul_smul, mul_inv]

end Floer

end TauCeti
