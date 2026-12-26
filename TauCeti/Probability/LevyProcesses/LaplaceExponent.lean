/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
public import TauCeti.Probability.InfinitelyDivisible.LevyTriplet
import scripts.DocRoles

set_option doc.verso true

/-!
# Subordinator Laplace exponent

We define {forward (full := TauCeti.laplaceExponent)}`laplaceExponent` from a
{forward_lean (ns := TauCeti)}`LevyTriplet` and identify its formula with
{forward_lean (ns := TauCeti)}`bernsteinLevyKhintchineExponent` using
{name}`MeasureTheory.integral_map_toNNReal_of_ae_nonneg` to transport the jump integral.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The subordinator Laplace exponent formula from Sato, *Lévy Processes and Infinitely Divisible
Distributions*, Theorem 24.11, using the compensated drift obtained by subtracting the first moment
of jumps in {lean}`Ioc 0 1`. For nonnegative {lean}`s`, this is the Laplace exponent of a
subordinator when {lean}`T.gaussVar = 0`, {lean}`T.levyMeasure` is carried by {lean}`Ici 0`,
{lean}`∫⁻ x, ENNReal.ofReal (min 1 x) ∂T.levyMeasure < ⊤`, and the compensated drift
{lean}`T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure` is nonnegative.

The formula ignores {lean}`T.gaussVar`. Each Bochner integral evaluates to $`0` if its integrand
is not integrable against the corresponding measure. In particular, for negative {lean}`s` the
jump integral can diverge even for a subordinator triplet. -/
noncomputable def laplaceExponent (T : LevyTriplet) (s : ℝ) : ℝ :=
  (T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) * s +
    ∫ x, (1 - Real.exp (-(s * x))) ∂T.levyMeasure

/-- The compensated drift and jump integral giving {name}`laplaceExponent`. -/
@[simp]
lemma laplaceExponent_apply (T : LevyTriplet) (s : ℝ) :
    laplaceExponent T s =
      (T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) * s +
        ∫ x, (1 - Real.exp (-(s * x))) ∂T.levyMeasure := (rfl)

/-- If the jump measure of {lean}`T` is carried by {lean}`Ici 0`, its Laplace exponent formula
agrees with the Bernstein Lévy–Khintchine formula with zero killing, the compensated drift, and the
pushforward of the jump measure along {name}`Real.toNNReal`. -/
theorem laplaceExponent_eq_bernsteinLevyKhintchineExponent (T : LevyTriplet)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (s : ℝ) :
    laplaceExponent T s =
      bernsteinLevyKhintchineExponent 0 (T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure)
        (T.levyMeasure.map Real.toNNReal) s := by
  simp only [laplaceExponent_apply, bernsteinLevyKhintchineExponent_apply,
    bernsteinLevyJumpExponent_apply, zero_add]
  rw [integral_map_toNNReal_of_ae_nonneg hν (fun x ↦ 1 - Real.exp (-(s * x)))]

end TauCeti
