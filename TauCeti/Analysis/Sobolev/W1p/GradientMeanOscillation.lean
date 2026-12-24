/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import scripts.DocRoles

set_option doc.verso true

/-!
# Mean oscillation of the weak gradient on balls

Let $`u \in H^1(\Omega)` on an open set $`\Omega \subseteq \mathbb{R}^{n+1}`, and write
$`B_t = \operatorname{ball}(z, t)` for balls inside $`\Omega`. This file collects the elementary
facts about the square mean oscillation $`\psi(t) = \int_{B_t} \|\nabla u - (\nabla u)_{B_t}\|^2` of
the weak gradient that Campanato's method uses, together with their conversion into bounds on the
mean oscillation and the averages of $`\nabla u` over closed balls, the form taken by Campanato's
theorem
({name}`TauCeti.MeasureTheory.holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le`). None
of them uses an equation for $`u`.

## Main declarations

All in the {name}`TauCeti.W1p` namespace.

* {forward (full := TauCeti.W1p.setIntegral_norm_gradient_sub_setAverage_sq_le)}`setIntegral_norm_gradient_sub_setAverage_sq_le`:
  $`\psi(t) \le \int_{B_t} \|\nabla u\|^2`.
* {forward (full := TauCeti.W1p.monotoneOn_setIntegral_norm_gradient_sub_setAverage_sq)}`monotoneOn_setIntegral_norm_gradient_sub_setAverage_sq`:
  $`\psi` is nondecreasing.
* {forward (full := TauCeti.W1p.integrableOn_closedBall_gradient)}`integrableOn_closedBall_gradient`:
  $`\nabla u` is integrable on closed balls inside $`\Omega`.
* {forward (full := TauCeti.W1p.setAverage_closedBall_norm_gradient_sub_le)}`setAverage_closedBall_norm_gradient_sub_le`
  and
  {forward (full := TauCeti.W1p.setAverage_closedBall_norm_gradient_sub_le_mul_rpow)}`setAverage_closedBall_norm_gradient_sub_le_mul_rpow`:
  power decay of $`\psi` bounds the mean oscillation of $`\nabla u` on closed balls.
* {forward (full := TauCeti.W1p.sq_norm_setAverage_closedBall_gradient_mul_le)}`sq_norm_setAverage_closedBall_gradient_mul_le`
  and
  {forward (full := TauCeti.W1p.norm_setAverage_closedBall_gradient_le_div)}`norm_setAverage_closedBall_gradient_le_div`:
  the $`L^2` mass of $`\nabla u` on a ball bounds its average over the closed ball.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace

namespace TauCeti

variable {n : ℕ}

/-- The square mean oscillation of the gradient on $`B_t` is at most its $`L^2` mass on $`B_t`. -/
theorem W1p.setIntegral_norm_gradient_sub_setAverage_sq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ} (hball : ball z t ⊆ Omega) :
    ∫ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2 ≤
      ∫ x in ball z t, ‖W1p.gradient u x‖ ^ 2 := by
  have h := setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq measure_ball_lt_top.ne
    ((Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two hball measure_ball_lt_top.ne)
    ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset hball
      measure_ball_lt_top.ne 0)
  simpa only [sub_zero] using h

/-- The square mean oscillation $`\int_{B_t} \|\nabla u - (\nabla u)_{B_t}\|^2` is nondecreasing in
the radius, since the average is the best constant in square mean. -/
theorem W1p.monotoneOn_setIntegral_norm_gradient_sub_setAverage_sq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hball : ball z R ⊆ Omega) :
    MonotoneOn
      (fun t => ∫ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2)
      (Ioc 0 R) := fun r hr t ht hst => by
  have hr' := (ball_subset_ball hr.2).trans hball
  have ht' := (ball_subset_ball ht.2).trans hball
  exact (setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq measure_ball_lt_top.ne
    ((Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two hr' measure_ball_lt_top.ne)
    ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset hr'
      measure_ball_lt_top.ne _)).trans
    (setIntegral_mono_set ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset ht'
      measure_ball_lt_top.ne _) (ae_of_all _ fun _ => by positivity)
      (ball_subset_ball hst).eventuallySubset)

/-- The gradient is integrable on {lean}`closedBall z t` whenever
$`\operatorname{ball}(z, R) \subseteq \Omega` and $`t \le R`; for $`t = R` because
{lean}`closedBall z R` and {lean}`ball z R` differ by a null set. -/
theorem W1p.integrableOn_closedBall_gradient {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : W1p volume Omega 2) {z : EuclideanSpace ℝ (Fin (n + 1))} {R t : ℝ}
    (hball : ball z R ⊆ Omega) (ht : t ≤ R) :
    IntegrableOn (W1p.gradient u) (closedBall z t) := by
  rcases ht.lt_or_eq with ht | rfl
  · exact (Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two
      ((closedBall_subset_ball ht).trans hball) measure_closedBall_lt_top.ne
  · exact ((Lp.memLp (W1p.gradient u)).integrableOn_of_subset one_le_two hball
      measure_ball_lt_top.ne).congr_set_ae (volume.addHaar_closedBall_ae_eq_ball z t)

/-- The squared norm of the average of $`\nabla u` over {lean}`closedBall z t`, times the volume of
the ball, is at most $`\int_{B_t} \|\nabla u\|^2`. -/
theorem W1p.sq_norm_setAverage_closedBall_gradient_mul_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ} (hball : ball z t ⊆ Omega) :
    ‖⨍ y in closedBall z t, W1p.gradient u y‖ ^ 2 * volume.real (ball z t) ≤
      ∫ x in ball z t, ‖W1p.gradient u x‖ ^ 2 := by
  rw [volume.restrict_closedBall_eq_restrict_ball z t, mul_comm]
  exact measureReal_mul_sq_norm_setAverage_le measure_ball_lt_top.ne
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl))

/-- *Mean oscillation from square mean oscillation.* If
$`\int_{B_r} \|\nabla u - (\nabla u)_{B_r}\|^2 \le C V (r / R)^{n+1} (r / R)^{2\kappa}`, then the
mean oscillation of $`\nabla u` on {lean}`closedBall z r` is at most
$`\sqrt{C V / (\omega R^{n+1})} R^{-\kappa} r^\kappa`, where $`\omega` is the volume of the unit
ball. -/
theorem W1p.setAverage_closedBall_norm_gradient_sub_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {r R C V κ : ℝ} (hball : ball z r ⊆ Omega) (hr : 0 < r)
    (hR : 0 < R)
    (hψ : ∫ x in ball z r, ‖W1p.gradient u x - ⨍ y in ball z r, W1p.gradient u y‖ ^ 2 ≤
      C * V * ((r / R) ^ (n + 1) * (r / R) ^ (2 * κ))) :
    ⨍ y in closedBall z r, ‖W1p.gradient u y - ⨍ w in closedBall z r, W1p.gradient u w‖ ≤
      √(C * (V / (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * R ^ (n + 1)))) *
        R ^ (-κ) * r ^ κ := by
  have h := MeasureTheory.setAverage_closedBall_restrict_norm_sub_le (μ := volume) (Ω := univ)
    (c := 1) one_pos hR hr (by simp)
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono (by simpa using hball) le_rfl))
    (by simpa only [inter_univ, finrank_euclideanSpace_fin] using hψ)
  rwa [Measure.restrict_univ, Measure.addHaar_real_ball_of_pos _ z hR, finrank_euclideanSpace_fin,
    NNReal.coe_one, div_one, mul_comm (R ^ (n + 1))] at h

/-- If $`\int_{B_t} \|\nabla u - (\nabla u)_{B_t}\|^2 \le C (R^{(n+1)/2+a} Q)^2 (t / R)^{n+1+2a}`,
then the mean oscillation of $`\nabla u` on {lean}`closedBall z t` is at most
$`\sqrt{C / \omega} Q t^a`, where $`\omega` is the volume of the unit ball. -/
theorem W1p.setAverage_closedBall_norm_gradient_sub_le_mul_rpow
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {t R Q C a : ℝ} (hball : ball z t ⊆ Omega) (ht : 0 < t)
    (hR : 0 < R) (hQ : 0 ≤ Q)
    (hψ : ∫ x in ball z t, ‖W1p.gradient u x - ⨍ y in ball z t, W1p.gradient u y‖ ^ 2 ≤
      C * (R ^ (((n : ℝ) + 1) / 2 + a) * Q) ^ 2 * (t / R) ^ (2 * a + ((n : ℝ) + 1))) :
    ⨍ y in closedBall z t, ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
      √(C / volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * Q * t ^ a := by
  set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 < ω := measureReal_ball_pos volume _ one_pos
  have hV : (R ^ (((n : ℝ) + 1) / 2 + a) * Q) ^ 2 = R ^ (n + 1) * (R ^ a * Q) ^ 2 := by
    rw [Real.rpow_div_two_add_mul_sq Q hR]
    norm_cast
  refine (W1p.setAverage_closedBall_norm_gradient_sub_le u hball ht hR (C := C) (κ := a)
    (V := (R ^ (((n : ℝ) + 1) / 2 + a) * Q) ^ 2) (hψ.trans_eq ?_)).trans_eq ?_
  · rw [← Real.rpow_natCast (t / R) (n + 1), ← Real.rpow_add (div_pos ht hR)]
    congr 2
    push_cast
    ring
  · have hRa : R ^ a ≠ 0 := (Real.rpow_pos_of_pos hR a).ne'
    have hC : C * (R ^ (n + 1) * (R ^ a * Q) ^ 2 / (ω * R ^ (n + 1))) =
        C / ω * (R ^ a * Q) ^ 2 := by
      field_simp
    rw [hV, hC, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), Real.rpow_neg hR.le]
    field_simp

/-- If $`\int_{B_{\theta R}} \|\nabla u\|^2 \le R^{n+1} (R^a Q)^2`, then the average of $`\nabla u`
over $`\operatorname{closedBall}(z, \theta(R))` is at most $`R^a Q / \sqrt{\omega \theta^{n+1}}`,
where $`\omega` is the volume of the unit ball. -/
theorem W1p.norm_setAverage_closedBall_gradient_le_div
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Omega 2)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {θ R Q a : ℝ} (hball : ball z (θ * R) ⊆ Omega)
    (hθ : 0 < θ) (hR : 0 < R) (hQ : 0 ≤ Q)
    (hΦ : ∫ x in ball z (θ * R), ‖W1p.gradient u x‖ ^ 2 ≤ R ^ (n + 1) * (R ^ a * Q) ^ 2) :
    ‖⨍ y in closedBall z (θ * R), W1p.gradient u y‖ ≤
      R ^ a * Q / √(volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * θ ^ (n + 1)) := by
  have hω := measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) one_pos
  have h := (W1p.sq_norm_setAverage_closedBall_gradient_mul_le u hball).trans hΦ
  rw [Measure.addHaar_real_ball_of_pos _ z (by positivity), finrank_euclideanSpace_fin,
    mul_comm _ (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)), mul_pow] at h
  have h' : ‖⨍ y in closedBall z (θ * R), W1p.gradient u y‖ ^ 2 ≤
      (R ^ a * Q) ^ 2 / (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        θ ^ (n + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hRn : 0 < R ^ (n + 1) := by positivity
    nlinarith
  rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul
    (sq_nonneg _), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ R ^ a * Q)]
  refine Real.sqrt_le_sqrt ?_
  rwa [← le_div_iff₀ (by positivity)]

end TauCeti
