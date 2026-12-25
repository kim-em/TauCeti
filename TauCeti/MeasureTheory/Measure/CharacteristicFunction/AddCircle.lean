/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier moments of a real measure wrapped onto the circle

For a real measure $`\mu` wrapped onto {forward_lean}`AddCircle (T : ℝ)` and translated by $`m`,
the integer Fourier moments are {forward_lean}`fourier n m` times the characteristic function of
$`\mu` at the frequency $`2 \cdot \pi \cdot n / T`
({forward (full := MeasureTheory.integral_fourier_map_add_coe)}`integral_fourier_map_add_coe`). This
computes the Fourier moments of the wrapped laws, such as the wrapped Cauchy and wrapped normal
laws, from the characteristic function of the underlying real law.
-/

public section

noncomputable section

open Real

namespace MeasureTheory

/-- The integer Fourier moments of a real measure {lean}`μ`, read modulo {lean}`T` and translated by
{lean}`m`, are the character {lean}`AddCircle.fourier n m` of the location {lean}`m` times the
characteristic function of {lean}`μ` at the frequency $`2 \cdot \pi \cdot n / T`. -/
theorem integral_fourier_map_add_coe {T : ℝ} (μ : Measure ℝ) (m : AddCircle T) (n : ℤ) :
    ∫ θ, AddCircle.fourier n θ ∂μ.map (fun x : ℝ ↦ m + (x : AddCircle T)) =
      AddCircle.fourier n m * charFun μ (2 * π * n / T) := by
  rw [integral_map (by fun_prop) (by fun_prop), charFun_apply_real, ← integral_const_mul]
  congr 1; funext x
  rw [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
    ← AddCircle.fourier_apply, ← AddCircle.fourier_apply, AddCircle.fourier_coe_apply]
  congr 2; push_cast; ring

end MeasureTheory
