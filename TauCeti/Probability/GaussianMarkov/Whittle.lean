/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Whittle's equation in spectral form

Whittle's equation $`(\kappa^2 - \Delta)^{\alpha/2} x = W` on $`\mathbb{R}^d`, with $`W` Gaussian
white noise and $`\alpha = \nu + d/2`, links the Matérn fields to Gaussian Markov random fields. The
operator $`(\kappa^2 - \Delta)^{\alpha/2}` is the Fourier multiplier
$`(\kappa^2 + \|k\|^2)^{\alpha/2}` and the spectral measure of white noise is $`(2\pi)^{-d}` times
Lebesgue measure, so a stationary field with spectral measure $`F` solves the equation when
$`(\kappa^2 + \|k\|^2)^{\alpha} F = (2\pi)^{-d}\, dk`. This file states that spectral form and
solves it: for $`\kappa \ne 0`, the only solution is the measure with the Whittle density
$`(2\pi)^{-d} (\kappa^2 + \|k\|^2)^{-\alpha}`.

## Main definitions

* {forward_lean}`TauCeti.Probability.whittleDensity d ν κ`: the spectral density
  $`k \mapsto (2\pi)^{-d} (\kappa^2 + \|k\|^2)^{-(\nu + d/2)}` on $`\mathbb{R}^d`.
* {forward_lean}`TauCeti.Probability.IsWhittleSpectral d ν κ F`: the measure $`F` solves Whittle's
  equation in spectral form.

## Main results

* {forward}`TauCeti.Probability.isWhittleSpectral_iff`: for $`\kappa \ne 0`, a measure solves
  Whittle's equation in spectral form if and only if it is the measure with density
  {forward_lean (ns := TauCeti.Probability.IsWhittleSpectral)}`whittleDensity d ν κ`.
* {forward}`TauCeti.Probability.IsWhittleSpectral.unique`: for $`\kappa \ne 0`, the solution is
  unique.

For a unit vector $`e`, the exponentials $`x \mapsto \exp(\kappa \langle e, x \rangle)` solve the
integer-order equation $`(\kappa^2 - \Delta) u = 0`
({name (scope := "TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple")}`TauCeti.helmholtz_exp_inner`),
so for a positive integer $`\alpha/2` adding them to a stationary solution gives nonstationary
solutions.

## References

* F. Lindgren, H. Rue and J. Lindström, *An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach*, J. R. Stat. Soc.
  Ser. B 73 (2011), 423–498, equations (2)–(4), pp. 426–427.
* J.-P. Chilès and P. Delfiner, _Geostatistics: Modeling Spatial Uncertainty_, 2nd ed., Wiley,
  2012, p. 91 and p. 213.

Adapted from the file MSSS/Lattice/SPDE.lean of B. Braams,
[lean-MSSS](https://github.com/bjbraams/lean-MSSS) ({url}`https://github.com/bjbraams/lean-MSSS`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {d : ℕ} {ν κ : ℝ}

/-- The *Whittle spectral density* $`(2\pi)^{-d} (\kappa^2 + \|k\|^2)^{-(\nu + d/2)}` on
$`\mathbb{R}^d`. -/
def whittleDensity (d : ℕ) (ν κ : ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) * (κ ^ 2 + ‖k‖ ^ 2) ^ (-(ν + d / 2))

/-- The defining formula of the Whittle density. -/
theorem whittleDensity_def (d : ℕ) (ν κ : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    whittleDensity d ν κ k = (2 * Real.pi) ^ (-(d : ℝ)) * (κ ^ 2 + ‖k‖ ^ 2) ^ (-(ν + d / 2)) :=
  (rfl)

/-- The Whittle density depends on {lean}`κ` only through $`\kappa^2`. -/
@[simp]
theorem whittleDensity_neg_kappa (d : ℕ) (ν κ : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    whittleDensity d ν (-κ) k = whittleDensity d ν κ k := by
  rw [whittleDensity_def, whittleDensity_def, neg_sq]

/-- The value of the Whittle density at the origin. -/
@[simp]
theorem whittleDensity_zero (d : ℕ) (ν κ : ℝ) :
    whittleDensity d ν κ 0 = (2 * Real.pi) ^ (-(d : ℝ)) * (κ ^ 2) ^ (-(ν + d / 2)) := by
  rw [whittleDensity_def, norm_zero, zero_pow two_ne_zero, add_zero]

/-- The Whittle density is nonnegative, for all parameters. -/
theorem whittleDensity_nonneg (d : ℕ) (ν κ : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    0 ≤ whittleDensity d ν κ k := by
  rw [whittleDensity_def]
  positivity

/-- The Whittle density is positive when $`\kappa \ne 0`. -/
theorem whittleDensity_pos (d : ℕ) (ν : ℝ) (hκ : κ ≠ 0) (k : EuclideanSpace ℝ (Fin d)) :
    0 < whittleDensity d ν κ k := by
  rw [whittleDensity_def]
  positivity

/-- The Whittle density is measurable, for all parameters. -/
@[fun_prop]
theorem measurable_whittleDensity (d : ℕ) (ν κ : ℝ) : Measurable (whittleDensity d ν κ) := by
  unfold whittleDensity
  fun_prop

/-- A measure {lean}`F` on $`\mathbb{R}^d` *solves Whittle's equation in spectral form*:
$`(\kappa^2 + \|k\|^2)^{\nu + d/2} F = (2\pi)^{-d}\, dk`. -/
def IsWhittleSpectral (d : ℕ) (ν κ : ℝ) (F : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  F.withDensity (fun k ↦ ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2))) =
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) • volume

/-- The defining equation of {name}`IsWhittleSpectral`. -/
theorem isWhittleSpectral_def (d : ℕ) (ν κ : ℝ) (F : Measure (EuclideanSpace ℝ (Fin d))) :
    IsWhittleSpectral d ν κ F ↔
      F.withDensity (fun k ↦ ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2))) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) • volume :=
  Iff.rfl

/-- *For $`\kappa \ne 0`, the spectral equation has a unique solution*: a measure solves Whittle's
equation in spectral form if and only if it has the density {lean}`whittleDensity d ν κ`. -/
theorem isWhittleSpectral_iff (hκ : κ ≠ 0) (F : Measure (EuclideanSpace ℝ (Fin d))) :
    IsWhittleSpectral d ν κ F ↔
      F = volume.withDensity fun k ↦ ENNReal.ofReal (whittleDensity d ν κ k) := by
  have hpos (k : EuclideanSpace ℝ (Fin d)) : 0 < (κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hm : Measurable fun k : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2)) := by fun_prop
  have h0 (k : EuclideanSpace ℝ (Fin d)) :
      ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (hpos k)).ne'
  have hw : (fun k ↦ ENNReal.ofReal (whittleDensity d ν κ k)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) •
        fun k : EuclideanSpace ℝ (Fin d) ↦
          (ENNReal.ofReal ((κ ^ 2 + ‖k‖ ^ 2) ^ (ν + d / 2)))⁻¹ := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, whittleDensity_def, ENNReal.ofReal_mul (by positivity),
      Real.rpow_neg (add_nonneg (sq_nonneg κ) (sq_nonneg ‖k‖)),
      ENNReal.ofReal_inv_of_pos (hpos k)]
  rw [isWhittleSpectral_def, withDensity_eq_iff_eq_withDensity_inv hm.aemeasurable
    hm.aemeasurable (.of_forall h0) (.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
    withDensity_smul_measure, hw,
    withDensity_smul _ (by fun_prop)]

/-- For $`\kappa \ne 0`, Whittle's equation in spectral form has at most one solution. -/
theorem IsWhittleSpectral.unique (hκ : κ ≠ 0) {F G : Measure (EuclideanSpace ℝ (Fin d))}
    (hF : IsWhittleSpectral d ν κ F) (hG : IsWhittleSpectral d ν κ G) : F = G := by
  rw [(isWhittleSpectral_iff hκ F).1 hF, (isWhittleSpectral_iff hκ G).1 hG]

end TauCeti.Probability
