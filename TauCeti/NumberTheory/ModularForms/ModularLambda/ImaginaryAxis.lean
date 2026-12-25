/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.Theta
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.ImaginaryAxis
import scripts.DocRoles

set_option doc.verso true

/-!
# Modular lambda on the imaginary axis

The value $`\lambda(it)` is real for every real $`t` ({forward}`Real.conj_modularLambda_I_mul`, and
in the form $`\operatorname{Re}(\lambda(it)) = \lambda(it)` (the real part, cast back to
$`\mathbb{C}`), {forward}`Real.ofReal_re_modularLambda_I_mul`), since $`\eta` commutes with
conjugation up to the reflection $`z \mapsto -\overline{z}`, which fixes $`it`. For $`t > 0`, the
identity $`\lambda(it) = k(it)^2` places $`\lambda(it)` in the real interval $`(0, 1)`. The function
is continuous for $`t > 0` and tends to $`1` at zero and to $`0` at infinity.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace TauCeti.ModularForm

/-- Modular lambda is real on the imaginary axis: $`\lambda(it)` is real for every real {lean}`t`.
-/
@[simp] theorem _root_.Real.conj_modularLambda_I_mul (t : ℝ) :
    conj (modularLambda (I * t)) = modularLambda (I * t) := by
  simp [modularLambda_def, conj_eta, map_ofNat, mul_left_comm (2 : ℂ), neg_div]

/-- $`\lambda(it)` is the complex number of its real part, for real {lean}`t`. -/
@[simp] theorem _root_.Real.ofReal_re_modularLambda_I_mul (t : ℝ) :
    ((modularLambda (I * t)).re : ℂ) = modularLambda (I * t) :=
  conj_eq_iff_re.1 (Real.conj_modularLambda_I_mul t)

/-- The real part of $`\lambda(it)` lies strictly between zero and one for $`t > 0`. -/
theorem modularLambda_I_mul_re_mem_Ioo {t : ℝ} (ht : 0 < t) :
    (modularLambda (I * t)).re ∈ Ioo (0 : ℝ) 1 := by
  rw [modularLambda_eq_thetaModulus_sq (by simpa using ht),
    ← Real.ofReal_re_thetaModulus_I_mul, ← ofReal_pow, ofReal_re]
  have hk := thetaModulus_I_mul_re_pos ht
  exact ⟨pow_pos hk _, pow_lt_one₀ hk.le t.thetaModulus_I_mul_re_lt_one (by decide)⟩

/-- Modular lambda varies continuously along the positive imaginary axis. -/
theorem continuousOn_modularLambda_I_mul :
    ContinuousOn (fun t : ℝ ↦ modularLambda (I * t)) (Ioi 0) := fun t ht ↦
  ((differentiableAt_modularLambda (by simpa using ht)).continuousAt.comp
    (by fun_prop)).continuousWithinAt

/-- $`\lambda(it) \to 0` as $`t \to \infty`. -/
theorem tendsto_modularLambda_I_mul_atTop :
    Tendsto (fun t : ℝ ↦ modularLambda (I * t)) atTop (𝓝 0) :=
  tendsto_modularLambda.comp tendsto_I_mul_comap_im_atTop

/-- $`\lambda(it) \to 1` as $`t \to 0^+`, since $`k(it) = k'(i/t)`. -/
theorem tendsto_modularLambda_I_mul_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ modularLambda (I * t)) (𝓝[>] 0) (𝓝 1) := by
  have h := ((tendsto_thetaComplModulus_comap_im_atTop.comp
    tendsto_I_mul_comap_im_atTop).comp tendsto_inv_nhdsGT_zero).pow 2
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [modularLambda_eq_thetaModulus_sq (by simpa using ht), ← Real.thetaComplModulus_I_mul_inv]
  rfl

end TauCeti.ModularForm
