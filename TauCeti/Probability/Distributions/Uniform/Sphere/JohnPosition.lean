/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.DvoretzkyRogers
public import TauCeti.Probability.Distributions.Uniform.Sphere.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The mean of a norm in John's position on a half-dimensional section

Let $`T` a continuous real-linear equivalence from $`E` to $`F` be a maximal-volume ellipsoid from
an $`n`-dimensional real inner product space $`E`, so that the norm $`x \mapsto \|T x\|` on $`E` is
in John's position. By the Dvoretzky–Rogers lemma
({name}`ContinuousLinearEquiv.IsMaxVolumeEllipsoid.exists_orthonormalBasis_forall_le_norm_apply`)
there are $`m = \lfloor n / 2\rfloor` orthonormal vectors $`v_0, \ldots, v_{m-1}` with
$`\|T v_i\| \ge 1 / 2`. On their span $`Y`, identified with $`\mathcal{l}^2_m` through
$`u \mapsto \sum u_i v_i`, the mean of the norm over the Euclidean unit sphere is therefore at least
$`\sqrt{\log m / m} / 64`, by the Gaussian lower bound for spherical means of
{module}`TauCeti.Probability.Distributions.Uniform.Sphere.Norm`.

This is the lower bound on $`\theta_Y = \int \|x\| \, d\sigma(x)` used in the proof of Dvoretzky's
theorem: a random $`k`-dimensional subspace of $`Y` is close to Euclidean for every $`k` up to a
small multiple of $`m \theta_Y^2`, which by this bound is at least a constant multiple of $`\log m`.

## Main declarations

* {forward (full := ContinuousLinearEquiv.IsMaxVolumeEllipsoid.exists_orthonormal_sqrt_log_div_le_integral_norm_apply)}`exists_orthonormal_sqrt_log_div_le_integral_norm_apply`,
  in the namespace {name}`ContinuousLinearEquiv.IsMaxVolumeEllipsoid`: there are
  $`m = \lfloor n / 2\rfloor` orthonormal vectors $`v_i` with $`\|T v_i\| \ge 1 / 2` and
  $`\sqrt{\log m / m} / 64 \le \int \|T (\sum u_i v_i)\| \, d\sigma(u)` over the unit sphere of
  $`\mathcal{l}^2_m`.

## References

* F. Albiac and N. J. Kalton, _Topics in Banach Space Theory_, Lemma 13.3.5 and Theorem 13.3.7.
-/

public section

open MeasureTheory Metric Module TauCeti.Probability

namespace ContinuousLinearEquiv.IsMaxVolumeEllipsoid

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E ≃L[ℝ] F}

/-- *The mean norm on a Dvoretzky–Rogers section.* If {lean}`T` is a maximal-volume ellipsoid on a
real inner product space of dimension $`n`, there are $`m = \lfloor n / 2\rfloor` orthonormal
vectors $`v_i` with $`1 / 2 \le \|T v_i\|` such that the mean of $`u \mapsto \|T (\sum u_i v_i)\|`
over the unit sphere of {forward_lean}`EuclideanSpace ℝ (Fin m)` is at least
$`\sqrt{\log m / m} / 64`. For $`n < 2` this is vacuous: then $`m = 0` and the bound is $`0`. -/
theorem exists_orthonormal_sqrt_log_div_le_integral_norm_apply (hT : T.IsMaxVolumeEllipsoid) :
    ∃ v : Fin (finrank ℝ E / 2) → E, Orthonormal ℝ v ∧ (∀ i, 1 / 2 ≤ ‖T (v i)‖) ∧
      √(Real.log (finrank ℝ E / 2 : ℕ) / (finrank ℝ E / 2 : ℕ)) / 64 ≤
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ E / 2))) 1, ‖T (∑ i, u.val i • v i)‖
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (finrank ℝ E / 2))) := by
  obtain ⟨b, hb⟩ := hT.exists_orthonormalBasis_forall_le_norm_apply
  -- The first `⌊n / 2⌋` vectors of the Dvoretzky–Rogers basis.
  set v : Fin (finrank ℝ E / 2) → E := fun i ↦ b (Fin.castLE (Nat.div_le_self _ 2) i)
  have hv (i : Fin (finrank ℝ E / 2)) : 1 / 2 ≤ ‖T (v i)‖ :=
    hb _ (by simp only [Fin.val_castLE]; omega)
  refine ⟨v, b.orthonormal.comp _ (Fin.castLE_injective _), hv, ?_⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ E / 2) with hm | hm
  · have hm' : ((finrank ℝ E / 2 : ℕ) : ℝ) = 0 := by simp [hm]
    rw [hm', Real.log_zero, zero_div, Real.sqrt_zero, zero_div]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  have : Nonempty (Fin (finrank ℝ E / 2)) := ⟨⟨0, hm⟩⟩
  have h := mul_sqrt_log_card_div_le_integral_norm_sum_smul_uniformSphereMeasure
    (fun i ↦ T (v i)) (by norm_num) hv
  simp only [Fintype.card_fin] at h
  simp only [map_sum, map_smul]
  linarith

end ContinuousLinearEquiv.IsMaxVolumeEllipsoid
