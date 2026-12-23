/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev quotient of the Yamabe bubbles

Let $`E` be a real inner product space of dimension $`n`, with Lebesgue measure, and let
$`U = U_{t,b}` be the bubble of scale $`t > 0` centred at $`b` ({name}`TauCeti.Yamabe.bubble`). With
$`a_n = 4 (n - 1) / (n - 2)`, $`p_n = 2 n / (n - 2)` and $`|S^n|` the area of the unit round sphere
({name}`TauCeti.roundSphereVolume`), this file identifies the critical norm and the energy of a
bubble with the round sphere:

* $`\int U^{p_n} = |S^n|` for $`n \ne 2`, $`n > 0`;
* $`a_n \int \|dU\|^2 = n (n - 1) |S^n|` for $`n > 2`, equivalently
  $`\int \|dU\|^2 = (n (n - 2) / 4) |S^n|`.

Consequently, for $`n > 2`, the bubbles attain the constant $`Y(S^n) = n (n - 1) |S^n|^{2 / n}`
({name}`TauCeti.Yamabe.sphereYamabeConstant`) in the Sobolev quotient:

$`a_n \int \|dU\|^2 = Y(S^n) \left(\int U^{p_n}\right)^{2 / p_n}`.

This is the equality case of the sharp Euclidean Sobolev inequality
$`a_n \int \|du\|^2 \ge Y(S^n) \left(\int |u|^{p_n}\right)^{2 / p_n}`; the inequality itself is not
proved here. All three identities are independent of the scale $`t` and the centre $`b`.

## Main declarations

* {forward}`TauCeti.Yamabe.integral_bubble_rpow_criticalExponent_eq_roundSphereVolume`:
  $`\int U^{p_n} = |S^n|`.
* {forward}`TauCeti.Yamabe.mul_integral_bubbleRadialWeight_eq_roundSphereVolume`: sphere-volume
  normalization of {forward_lean (ns := TauCeti.Yamabe)}`bubbleRadialWeight`.
* {forward}`TauCeti.Yamabe.conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume`:
  $`a_n \int \|dU\|^2 = n (n - 1) |S^n|`.
* {forward}`TauCeti.Yamabe.integral_norm_fderiv_bubble_sq_eq_roundSphereVolume`:
  $`\int \|dU\|^2 = (n (n - 2) / 4) |S^n|`.
* {forward}`TauCeti.Yamabe.conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_sphereYamabeConstant`:
  $`a_n \int \|dU\|^2 = Y(S^n) \left(\int U^{p_n}\right)^{2 / p_n}`.
* {forward}`TauCeti.Yamabe.sphereYamabeConstant_eq_div`:
  $`Y(S^n) = n (n - 1) |S^n| / |S^n|^{2 / p_n}`.

## References

* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), §3.
* T. Aubin, _Problèmes isopérimétriques et espaces de Sobolev_, J. Differential Geom. 11 (1976).
* G. Talenti, _Best constant in Sobolev inequality_, Ann. Mat. Pura Appl. 110 (1976).
-/

public section

noncomputable section

namespace TauCeti.Yamabe

open MeasureTheory Metric Module Set

/-- The Yamabe constant of the round sphere as the quotient of the conformal energy
$`n (n - 1) |S^n|` of a bubble by the power $`2 / p_n` of its critical mass $`|S^n|`. -/
theorem sphereYamabeConstant_eq_div {n : ℕ} :
    sphereYamabeConstant n =
      (n : ℝ) * (n - 1) * roundSphereVolume n / roundSphereVolume n ^ (2 / criticalExponent n) := by
  rw [eq_div_iff (Real.rpow_pos_of_pos (roundSphereVolume_pos n) _).ne', two_div_criticalExponent]
  exact sphereYamabeConstant_mul_roundSphereVolume_rpow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *The critical norm of a bubble is the area of the round sphere*: in every positive dimension
$`n \ne 2`, for Lebesgue measure, $`\int U_{t,b}^{p_n} = |S^n|`. -/
theorem integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (hn₀ : 0 < finrank ℝ E)
    (hn : finrank ℝ E ≠ 2) {t : ℝ} (ht : 0 < t) (b : E) :
    ∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) = roundSphereVolume (finrank ℝ E) := by
  rw [integral_bubble_rpow_criticalExponent hn₀ hn ht b,
    roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]

/-- In every positive dimension $`n \ne 2`, the radial integral of
{forward_lean}`bubbleRadialWeight n` weighted by the unit sphere volume $`n |B(0, 1)|` equals
{forward_lean}`roundSphereVolume n`. -/
theorem mul_integral_bubbleRadialWeight_eq_roundSphereVolume (hn₀ : 0 < finrank ℝ E)
    (hn : finrank ℝ E ≠ 2) :
    (finrank ℝ E : ℝ) * (volume.real (ball (0 : E) 1) *
        ∫ s in Ioi (0 : ℝ), bubbleRadialWeight (finrank ℝ E) s) =
      roundSphereVolume (finrank ℝ E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hn₀
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (E := E) zero_le_one
  have h := integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (E := E) hn₀ hn one_pos 0
  have hrad : ∀ x y : E, ‖x‖ = ‖y‖ →
      bubble 1 (0 : E) x ^ criticalExponent (finrank ℝ E) =
        bubble 1 (0 : E) y ^ criticalExponent (finrank ℝ E) := fun x y hxy ↦ by
    simp only [bubble_rpow_criticalExponent hn one_pos, sub_zero, hxy]
  rw [integral_eq_mul_integral_Ioi_of_radial volume hrad he₀] at h
  simpa only [bubble_rpow_criticalExponent hn one_pos, sub_zero, norm_smul, Real.norm_eq_abs, he₀,
    mul_one, sq_abs, one_pow, ← bubbleRadialWeight_def] using h

/-- *The energy of a bubble*: in dimension $`n > 2`, for Lebesgue measure,
$`a_n \int \|dU_{t,b}\|^2 = n (n - 1) |S^n|`. -/
theorem conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume
    (hn : 2 < finrank ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    conformalCoefficient (finrank ℝ E) * ∫ x, ‖fderiv ℝ (bubble t b) x‖ ^ 2 =
      (finrank ℝ E : ℝ) * (finrank ℝ E - 1) * roundSphereVolume (finrank ℝ E) := by
  rw [conformalCoefficient_mul_integral_norm_fderiv_bubble_sq volume ht b,
    integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (by omega) hn.ne' ht b]

/-- *The Dirichlet energy of a bubble*: in dimension $`n > 2`, for Lebesgue measure,
$`\int \|dU_{t,b}\|^2 = (n (n - 2) / 4) |S^n|`. -/
theorem integral_norm_fderiv_bubble_sq_eq_roundSphereVolume
    (hn : 2 < finrank ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    ∫ x, ‖fderiv ℝ (bubble t b) x‖ ^ 2 =
      (finrank ℝ E : ℝ) * (finrank ℝ E - 2) / 4 * roundSphereVolume (finrank ℝ E) := by
  have h := conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume hn ht b
  have h2 : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  rw [conformalCoefficient_def] at h
  field_simp [(by linarith : (finrank ℝ E : ℝ) - 2 ≠ 0)] at h ⊢
  apply mul_left_cancel₀ (by linarith : (finrank ℝ E : ℝ) - 1 ≠ 0)
  linear_combination h

/-- *The bubbles attain the Yamabe constant of the sphere*: in dimension $`n > 2`, for Lebesgue
measure, $`a_n \int \|dU_{t,b}\|^2 = Y(S^n) \left(\int U_{t,b}^{p_n}\right)^{2 / p_n}`. This is the
equality case of the sharp Euclidean Sobolev inequality. -/
theorem conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_sphereYamabeConstant
    (hn : 2 < finrank ℝ E) {t : ℝ} (ht : 0 < t) (b : E) :
    conformalCoefficient (finrank ℝ E) * ∫ x, ‖fderiv ℝ (bubble t b) x‖ ^ 2 =
      sphereYamabeConstant (finrank ℝ E) *
        (∫ x, bubble t b x ^ criticalExponent (finrank ℝ E)) ^
          (2 / criticalExponent (finrank ℝ E)) := by
  rw [conformalCoefficient_mul_integral_norm_fderiv_bubble_sq_eq_roundSphereVolume hn ht b,
    integral_bubble_rpow_criticalExponent_eq_roundSphereVolume (by omega) hn.ne' ht b,
    two_div_criticalExponent,
    sphereYamabeConstant_mul_roundSphereVolume_rpow]

end TauCeti.Yamabe
