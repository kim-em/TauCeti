/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# Averaging the energies of the projections of a measure

For a measure $`\mu` on the Euclidean plane and a real exponent $`\alpha`, the $`\alpha`-energy of
$`\mu` is
{forward_lean (ns := TauCeti)}`TauCeti.energy (α : ℝ) (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) = ∫⁻ x, ∫⁻ y, edist x y ^ (-α) ∂μ ∂μ`.
This file proves that averaging the $`\alpha`-energies of the projected measures
{forward_lean (ns := TauCeti)}`(μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).map (planeLineProj θ)`
over the directions $`\theta \in [0, \pi)` multiplies the energy of $`\mu` by the constant
$`\int_{[0, \pi)} \operatorname{ofReal}(|\cos \theta|)^{-\alpha} \, d\theta`
({forward}`TauCeti.setLIntegral_energy_map_planeLineProj`). This is the identity behind Kaufman's
proof that a measure of finite $`\alpha`-energy, $`\alpha < 1`, has projections of finite
$`\alpha`-energy in almost every direction.

The proof writes the energy of
{forward_lean (ns := TauCeti)}`(μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).map (planeLineProj θ)`
as the integral of
{forward_lean (ns := TauCeti)}`|planeLineProj θ ((x : EuclideanSpace ℝ (Fin 2)) - y)| ^ (-(α : ℝ))`
against $`\mu \otimes \mu` ({name}`TauCeti.energy_map`) and moves the integral over $`\theta` inside
by Tonelli's theorem. Writing $`x - y = \|x - y\| (\cos \varphi, \sin \varphi)`, the inner integral
is $`\|x - y\|^{-\alpha}` times the integral of $`|\cos (\theta - \varphi)|^{-\alpha}` over
$`[0, \pi)`, which does not depend on $`\varphi` because $`|\cos|` is $`\pi`-periodic
({forward}`TauCeti.setLIntegral_abs_cos_sub_rpow`). The kernel takes the value $`0^{-\alpha}` on the
diagonal on both sides, so no case distinction on the sign of $`\alpha` is needed.

The constant $`C_{\alpha} =`
{forward_lean (ns := TauCeti)}`∫⁻ θ in Set.Ico 0 Real.pi, ENNReal.ofReal |Real.cos θ| ^ (-(α : ℝ))`
is finite exactly when $`\alpha < 1` ({forward}`TauCeti.setLIntegral_abs_cos_rpow_lt_top_iff`): near
$`\theta = \pi / 2` the integrand behaves like $`|\theta - \pi / 2|^{-\alpha}`. So for $`\alpha < 1`
a measure of finite $`\alpha`-energy has projections of finite $`\alpha`-energy for almost every
$`\theta \in [0, \pi)`, while for $`\alpha \ge 1` the identity only says that the averaged energy is
infinite unless $`\mu = 0`. Since the projection in the direction $`\theta + \pi` is the reflection
of the projection in the direction $`\theta`, the energy of the projection is $`\pi`-periodic in
$`\theta` ({forward}`TauCeti.energy_map_planeLineProj_add_pi`), so for $`\alpha < 1` it is finite
for almost every $`\theta \in \mathbb{R}`: this is Kaufman's theorem for energies
({forward}`TauCeti.ae_energy_map_planeLineProj_lt_top`).

## Main results

* {forward}`TauCeti.setLIntegral_abs_cos_sub_rpow`: $`C_{\alpha}` is unchanged when $`\cos \theta`
  is replaced by $`\cos (\theta - \varphi)`.
* {forward}`TauCeti.setLIntegral_abs_cos_rpow_eq`:
  $`C_{\alpha} = 2 \int_{(0, \pi / 2)} (\sin u)^{-\alpha} \, du`.
* {forward}`TauCeti.setLIntegral_abs_cos_rpow_lt_top_iff`:
  $`C_{\alpha} < \infty \leftrightarrow \alpha < 1`.
* {forward}`TauCeti.setLIntegral_edist_planeLineProj_rpow`: the identity for a pair of points.
* {forward}`TauCeti.measurable_energy_map_planeLineProj`: the energy of the projected measure
  depends measurably on the direction.
* {forward}`TauCeti.setLIntegral_energy_map_planeLineProj`: the identity for the energies of an
  s-finite measure.
* {forward}`TauCeti.energy_map_planeLineProj_add_pi`: the projections in the directions $`\theta`
  and $`\theta + \pi` have the same energy.
* {forward}`TauCeti.ae_energy_map_planeLineProj_lt_top`: Kaufman's theorem for energies.

## References

* R. Kaufman, _On Hausdorff dimension of projections_, Mathematika 15 (1968), 153–155.
* C. J. Bishop and Y. Peres, _Fractals in Probability and Analysis_, draft of 1 December 2015,
  proof of Theorem 3.5.1.
* M. Hochman, _Lectures on fractal geometry and dynamics_, notes of 27 June 2012, proof of
  Theorem 7.2.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal Real

namespace TauCeti

/-- The integral of $`|\cos (\theta - \varphi)|^{-\alpha}` over $`\theta \in [0, \pi)` does not
depend on {lean}`φ`. -/
theorem setLIntegral_abs_cos_sub_rpow (φ α : ℝ) :
    ∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos (θ - φ)| ^ (-α) =
      ∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-α) := by
  have hg : Periodic (fun θ => ENNReal.ofReal |Real.cos θ| ^ (-α)) π := fun θ => by
    simp [Real.cos_add_pi]
  have h := (measurePreserving_sub_right volume φ).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subRight φ) (fun θ => ENNReal.ofReal |Real.cos θ| ^ (-α))
    (Ioc (-φ) (-φ + π))
  rw [preimage_sub_const_Ioc, neg_add_cancel, neg_add_cancel_comm] at h
  rw [setLIntegral_congr Ico_ae_eq_Ioc, setLIntegral_congr Ico_ae_eq_Ioc, h,
    hg.setLIntegral_Ioc_add_eq (-φ) 0, zero_add]

/-- The constant of the averaging identity as an integral over a quarter period:
$`\int_{[0, \pi)} |\cos \theta|^{-\alpha} \, d\theta = 2 \int_{(0, \pi / 2)} (\sin u)^{-\alpha} \, du`.
-/
theorem setLIntegral_abs_cos_rpow_eq (α : ℝ) :
    ∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-α) =
      2 * ∫⁻ u in Ioo 0 (π / 2), ENNReal.ofReal (Real.sin u) ^ (-α) := by
  -- translate by `π / 2`, which turns `|cos|` into `|sin|`
  have h₁ := (measurePreserving_add_right volume (π / 2)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight (π / 2)) (fun θ => ENNReal.ofReal |Real.cos θ| ^ (-α))
    (Ico 0 π)
  simp only [preimage_add_const_Ico, Real.cos_add_pi_div_two, abs_neg, zero_sub, sub_half] at h₁
  -- reflect the left half `[-π / 2, 0)` onto `(0, π / 2]`, using that `|sin|` is even
  have h₂ := (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
    measurableEmbedding_neg (fun u => ENNReal.ofReal |Real.sin u| ^ (-α)) (Ico (-(π / 2)) 0)
  have hpre : Neg.neg ⁻¹' Ico (-(π / 2)) (0 : ℝ) = Ioc 0 (π / 2) := by
    ext u
    simp
  simp only [Real.sin_neg, abs_neg, hpre] at h₂
  -- on `(0, π / 2)` the sine is positive
  have h₃ : ∫⁻ u in Ioo 0 (π / 2), ENNReal.ofReal |Real.sin u| ^ (-α) =
      ∫⁻ u in Ioo 0 (π / 2), ENNReal.ofReal (Real.sin u) ^ (-α) :=
    setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))]
  -- split `[-π / 2, π / 2)` at `0`
  have hsplit : ∫⁻ u in Ico (-(π / 2)) (π / 2), ENNReal.ofReal |Real.sin u| ^ (-α) =
      (∫⁻ u in Ico (-(π / 2)) 0, ENNReal.ofReal |Real.sin u| ^ (-α)) +
        ∫⁻ u in Ico 0 (π / 2), ENNReal.ofReal |Real.sin u| ^ (-α) := by
    rw [← lintegral_union measurableSet_Ico Ico_disjoint_Ico_same,
      Ico_union_Ico_eq_Ico (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  -- both halves are the integral over `(0, π / 2)`
  have hleft : ∫⁻ u in Ico (-(π / 2)) 0, ENNReal.ofReal |Real.sin u| ^ (-α) =
      ∫⁻ u in Ioo 0 (π / 2), ENNReal.ofReal (Real.sin u) ^ (-α) := by
    rw [← h₂, ← h₃]
    exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
  have hright : ∫⁻ u in Ico 0 (π / 2), ENNReal.ofReal |Real.sin u| ^ (-α) =
      ∫⁻ u in Ioo 0 (π / 2), ENNReal.ofReal (Real.sin u) ^ (-α) := by
    rw [← h₃]
    exact setLIntegral_congr Ioo_ae_eq_Ico.symm
  rw [← h₁, hsplit, hleft, hright, two_mul]

/-- The constant $`\int_{[0, \pi)} \operatorname{ofReal}(|\cos \theta|)^{-\alpha} \, d\theta` of the
averaging identity is finite exactly when $`\alpha < 1`. -/
theorem setLIntegral_abs_cos_rpow_lt_top_iff (α : ℝ) :
    ∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-α) < ∞ ↔ α < 1 := by
  have hπ : 0 < π / 2 := by positivity
  have h2 (x : ℝ≥0∞) : 2 * x < ∞ ↔ x < ∞ := by simp [lt_top_iff_ne_top, ENNReal.mul_eq_top]
  rw [setLIntegral_abs_cos_rpow_eq, h2]
  rcases le_or_gt α 0 with hα | hα
  · -- for `α ≤ 0` the integrand is at most `1`
    refine iff_of_true ?_ (by linarith)
    refine (setLIntegral_mono measurable_const fun u _ => ENNReal.rpow_le_one
      (ENNReal.ofReal_le_one.2 (Real.sin_le_one u)) (neg_nonneg.2 hα)).trans_lt ?_
    simp
  constructor
  · -- for `α ≥ 1` compare with `u ^ (-α)` from below, using `sin u ≤ u`
    intro hlt
    by_contra hα1
    refine hlt.ne (top_unique ?_)
    rw [← lintegral_ofReal_rpow_Ioo_eq_top (s := -α) (by linarith) hπ]
    refine setLIntegral_mono (by fun_prop) fun u hu => ?_
    rw [← ENNReal.ofReal_rpow_of_pos hu.1]
    exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal (Real.sin_le hu.1.le))
      (neg_nonpos.2 hα.le)
  · -- for `α < 1` compare with `u ^ (-α)` from above, using `2 / π * u ≤ sin u`
    intro hα1
    have hc : ENNReal.ofReal (2 / π) ^ (-α) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_ne_zero (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top
    calc ∫⁻ u in Ioo 0 (π / 2), ENNReal.ofReal (Real.sin u) ^ (-α)
        ≤ ∫⁻ u in Ioo 0 (π / 2), ENNReal.ofReal (2 / π) ^ (-α) * ENNReal.ofReal (u ^ (-α)) := by
          refine setLIntegral_mono (by fun_prop) fun u hu => ?_
          rw [← ENNReal.ofReal_rpow_of_pos hu.1,
            ← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal
            (Real.mul_le_sin hu.1.le hu.2.le)) (neg_nonpos.2 hα.le)
      _ < ∞ := by
        rw [lintegral_const_mul' _ _ hc, lintegral_ofReal_rpow_Ioo (by linarith) hπ.le]
        exact ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top

/-- Averaging the kernel $`\operatorname{edist}^{-\alpha}` over the projections: for all points
{lean}`x` and {lean}`y`, the integral over $`\theta \in [0, \pi)` of
$`|\operatorname{planeLineProj}(\theta, x) - \operatorname{planeLineProj}(\theta, y)|^{-\alpha}` is
$`\int_{[0, \pi)} \operatorname{ofReal}(|\cos \theta|)^{-\alpha} \, d\theta` times
$`\|x - y\|^{-\alpha}`. -/
theorem setLIntegral_edist_planeLineProj_rpow (x y : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    ∫⁻ θ in Ico 0 π, edist (planeLineProj θ x) (planeLineProj θ y) ^ (-α) =
      (∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-α)) * edist x y ^ (-α) := by
  obtain ⟨φ, hφ⟩ := exists_planeLineProj_eq_norm_mul_cos (x - y)
  have h (θ : ℝ) : edist (planeLineProj θ x) (planeLineProj θ y) ^ (-α) =
      edist x y ^ (-α) * ENNReal.ofReal |Real.cos (θ - φ)| ^ (-α) := by
    rw [edist_dist, Real.dist_eq, ← map_sub, hφ, abs_mul, abs_norm,
      ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, edist_dist,
      dist_eq_norm]
  simp_rw [h]
  rw [lintegral_const_mul _ (by fun_prop), setLIntegral_abs_cos_sub_rpow, mul_comm]

/-- The kernel
$`\operatorname{edist}(\operatorname{planeLineProj}(\theta, x), \operatorname{planeLineProj}(\theta, y))^{-\alpha}`
is jointly measurable in the direction $`\theta` and the points $`x` and $`y`. -/
theorem measurable_edist_planeLineProj_rpow (α : ℝ) :
    Measurable fun q : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) =>
      edist (planeLineProj q.1.1 q.1.2) (planeLineProj q.1.1 q.2) ^ (-α) :=
  (measurable_edist.pow_const _).comp
    (f := fun q : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) =>
      (planeLineProj q.1.1 q.1.2, planeLineProj q.1.1 q.2)) (by fun_prop)

/-- For an s-finite measure {lean}`μ`, the energy of the projection of {lean}`μ` depends measurably
on the direction. -/
theorem measurable_energy_map_planeLineProj (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    (α : ℝ) : Measurable fun θ => energy α (μ.map (planeLineProj θ)) := by
  simp_rw [energy_map (planeLineProj _).measurable]
  exact (measurable_edist_planeLineProj_rpow α).lintegral_prod_right'.lintegral_prod_right'

/-- *The averaging identity for energies*: for an s-finite measure {lean}`μ` on the plane and any
real {lean}`α`, the integral over the directions $`\theta \in [0, \pi)` of the {lean}`α`-energy of
the projected measure
{forward_lean (ns := TauCeti)}`(μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).map (planeLineProj θ)`
is $`\int_{[0, \pi)} \operatorname{ofReal}(|\cos \theta|)^{-\alpha} \, d\theta` times the
{lean}`α`-energy of {lean}`μ`. -/
theorem setLIntegral_energy_map_planeLineProj (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    (α : ℝ) :
    ∫⁻ θ in Ico 0 π, energy α (μ.map (planeLineProj θ)) =
      (∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-α)) * energy α μ := by
  have hF := measurable_edist_planeLineProj_rpow α
  simp_rw [energy_map (planeLineProj _).measurable]
  rw [lintegral_lintegral_swap hF.lintegral_prod_right'.aemeasurable]
  have hinner (x : EuclideanSpace ℝ (Fin 2)) :
      ∫⁻ θ in Ico 0 π, ∫⁻ y, edist (planeLineProj θ x) (planeLineProj θ y) ^ (-α) ∂μ =
        (∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-α)) * ∫⁻ y, edist x y ^ (-α) ∂μ := by
    have hFx :
        Measurable (uncurry fun θ y => edist (planeLineProj θ x) (planeLineProj θ y) ^ (-α)) :=
      hF.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ((p.1, x), p.2)) (by fun_prop)
    rw [lintegral_lintegral_swap hFx.aemeasurable]
    simp_rw [setLIntegral_edist_planeLineProj_rpow]
    exact lintegral_const_mul _ ((measurable_const.edist measurable_id).pow_const _)
  simp_rw [hinner]
  rw [energy_def]
  exact lintegral_const_mul _ (measurable_edist.pow_const _).lintegral_prod_right'

/-- The projections of a measure in the directions {lean}`θ` and $`\theta + \pi`, reflections of
each other, have the same energy. -/
theorem energy_map_planeLineProj_add_pi (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    (θ α : ℝ) :
    energy α (μ.map (planeLineProj (θ + π))) = energy α (μ.map (planeLineProj θ)) := by
  rw [energy_map (planeLineProj _).measurable, energy_map (planeLineProj _).measurable,
    planeLineProj_add_pi]
  simp only [neg_apply, edist_neg_neg]

/-- *Kaufman's projection theorem for energies.* If $`\alpha < 1` and an s-finite measure {lean}`μ`
on the plane has finite {lean}`α`-energy, then for almost every direction $`\theta` the projection
{forward_lean (ns := TauCeti)}`(μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).map (planeLineProj θ)`
has finite {lean}`α`-energy. -/
theorem ae_energy_map_planeLineProj_lt_top (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    {α : ℝ} (hα : α < 1) (hμ : energy α μ ≠ ∞) :
    ∀ᵐ θ, energy α (μ.map (planeLineProj θ)) < ∞ := by
  refine Function.Periodic.ae_lt_top (fun θ => energy_map_planeLineProj_add_pi μ θ α) Real.pi_pos
    (measurable_energy_map_planeLineProj μ α).aemeasurable (t := 0) ?_
  rw [zero_add, ← setLIntegral_congr Ico_ae_eq_Ioc, setLIntegral_energy_map_planeLineProj]
  exact ENNReal.mul_ne_top ((setLIntegral_abs_cos_rpow_lt_top_iff α).2 hα).ne hμ

end TauCeti
