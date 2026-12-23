/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Riccati
import TauCeti.Analysis.ODE.DiracSystem.Constant
import scripts.DocRoles

set_option doc.verso true

/-!
# The scattering functions of a constant potential

For the constant potential $`q = c`, a spectral parameter $`z` and $`\kappa \ne 0` with
$`\kappa^2 = |c|^2 - z^2`, the fundamental matrix is
$`M_c(t, z) = \cosh(t\kappa) + (\sinh(t\kappa) / \kappa) K` for the constant Dirac coefficient $`K`
({name}`TauCeti.diracFundamentalMatrix_const`). Conjugating by the change of basis and the gauge of
the scattering matrix gives the scattering matrix ({forward}`TauCeti.diracScatteringMatrix_const`)
and the scattering functions in closed form ({forward}`TauCeti.diracScatteringA_const`,
{forward}`TauCeti.diracScatteringB_const`, {forward}`TauCeti.diracScatteringRho_const`):

* $`a(t, z) = e^{itz} (\cosh(t\kappa) - iz \sinh(t\kappa) / \kappa)`,
* $`b(t, z) = e^{itz} c \sinh(t\kappa) / \kappa`,
* $`\rho(t, z) = c \sinh(t\kappa) / (\kappa \cosh(t\kappa) - iz \sinh(t\kappa))`.

For $`z^2 = |c|^2` the fundamental matrix is $`1 + t K`
({name}`TauCeti.diracFundamentalMatrix_const_of_sq_eq`), and the same computation gives
$`a(t, z) = e^{itz} (1 - izt)`, $`b(t, z) = e^{itz} t c` and $`\rho(t, z) = c t / (1 - izt)`
({forward}`TauCeti.diracScatteringMatrix_const_of_sq_eq`,
{forward}`TauCeti.diracScatteringA_const_of_sq_eq`,
{forward}`TauCeti.diracScatteringB_const_of_sq_eq`,
{forward}`TauCeti.diracScatteringRho_const_of_sq_eq`).

At $`z = 0` and $`\kappa = |c|` the scattering matrix is
$`\cosh(t|c|) + (\sinh(t|c|) / |c|) \begin{pmatrix} 0 & \operatorname{conj}(c) \\ c & 0 \end{pmatrix}`
({forward}`TauCeti.diracScatteringMatrix_const_zero`), so $`a(t, 0) = \cosh(t|c|)` and
$`b(t, 0) = (c / |c|) \sinh(t|c|)` ({forward}`TauCeti.diracScatteringA_const_zero`,
{forward}`TauCeti.diracScatteringB_const_zero`).
-/

public section

open Complex Matrix MeasureTheory Set ComplexConjugate

namespace TauCeti

/-- The scattering matrix of a constant potential whose fundamental matrix is $`C + S K` for the
constant Dirac coefficient $`K` is
$`\begin{pmatrix} e^{-itz} (C + iz S) & e^{-itz} S \operatorname{conj}(c) \\ e^{itz} S c & e^{itz} (C - iz S) \end{pmatrix}`.
-/
private theorem diracScatteringMatrix_const_of_eq (c z C S : ℂ) (t : ℝ)
    (hM : diracFundamentalMatrix (fun _ ↦ c) t z = C • 1 + S • diracCoeff (fun _ ↦ c) z 0) :
    diracScatteringMatrix (fun _ ↦ c) t z =
      !![exp (-I * (t * z)) * (C + I * z * S), exp (-I * (t * z)) * S * conj c;
        exp (I * (t * z)) * S * c, exp (I * (t * z)) * (C - I * z * S)] := by
  rw [diracScatteringMatrix_eq_mul_diracFundamentalMatrix_mul continuousOn_const.integrableOn_uIcc,
    hM, diracCoeff_def]
  generalize exp (-I * (t * z)) = e₁
  generalize exp (I * (t * z)) = e₂
  have hc : (c.re : ℂ) + c.im * I = c := re_add_im c
  have hcc : (c.re : ℂ) - c.im * I = conj c := by apply Complex.ext <;> simp
  rw [Matrix.one_fin_two]
  simp only [Matrix.smul_of, smul_cons, smul_eq_mul, Matrix.smul_empty, of_add_of, cons_add_cons,
    empty_add_empty, Matrix.mul_fin_two, mul_one, mul_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val_zero, cons_val_one]
  · linear_combination (e₁ * S * c.re - e₁ * C) / 2 * I_sq
  · linear_combination (e₁ * C - e₁ * S * c.re) / 2 * I_sq + e₁ * S * hcc
  · linear_combination (e₂ * C - e₂ * S * c.re) / 2 * I_sq + e₂ * S * hc
  · linear_combination (e₂ * S * c.re - e₂ * C) / 2 * I_sq

/-- *The scattering matrix of a constant potential.* If $`\kappa \ne 0` and
$`\kappa^2 = |c|^2 - z^2`, then with $`C = \cosh(t\kappa)` and $`S = \sinh(t\kappa) / \kappa`,
$`G(t, z)` is
$`\begin{pmatrix} e^{-itz} (C + iz S) & e^{-itz} S \operatorname{conj}(c) \\ e^{itz} S c & e^{itz} (C - iz S) \end{pmatrix}`.
-/
theorem diracScatteringMatrix_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracScatteringMatrix (fun _ ↦ c) t z =
      !![exp (-I * (t * z)) * (cosh (t * κ) + I * z * (sinh (t * κ) / κ)),
          exp (-I * (t * z)) * (sinh (t * κ) / κ) * conj c;
        exp (I * (t * z)) * (sinh (t * κ) / κ) * c,
          exp (I * (t * z)) * (cosh (t * κ) - I * z * (sinh (t * κ) / κ))] :=
  diracScatteringMatrix_const_of_eq c z _ _ t (diracFundamentalMatrix_const c z hκ hκ2 t)

/-- *The transmission function of a constant potential*:
$`a(t, z) = e^{itz} (\cosh(t\kappa) - iz \sinh(t\kappa) / \kappa)` for $`\kappa \ne 0` with
$`\kappa^2 = |c|^2 - z^2`. -/
theorem diracScatteringA_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracScatteringA (fun _ ↦ c) t z =
      exp (I * (t * z)) * (cosh (t * κ) - I * z * (sinh (t * κ) / κ)) := by
  rw [diracScatteringA_def, diracScatteringMatrix_const c z hκ hκ2]
  simp

/-- *The reflection numerator of a constant potential*:
$`b(t, z) = e^{itz} c \sinh(t\kappa) / \kappa` for $`\kappa \ne 0` with $`\kappa^2 = |c|^2 - z^2`.
-/
theorem diracScatteringB_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracScatteringB (fun _ ↦ c) t z = exp (I * (t * z)) * (sinh (t * κ) / κ) * c := by
  rw [diracScatteringB_def, diracScatteringMatrix_const c z hκ hκ2]
  simp

/-- *The reflection coefficient of a constant potential*:
$`\rho(t, z) = c \sinh(t\kappa) / (\kappa \cosh(t\kappa) - iz \sinh(t\kappa))` for $`\kappa \ne 0`
with $`\kappa^2 = |c|^2 - z^2`. -/
theorem diracScatteringRho_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracScatteringRho (fun _ ↦ c) t z =
      c * sinh (t * κ) / (κ * cosh (t * κ) - I * z * sinh (t * κ)) := by
  rw [diracScatteringRho_def, diracScatteringA_const c z hκ hκ2, diracScatteringB_const c z hκ hκ2,
    mul_assoc, mul_div_mul_left _ _ (exp_ne_zero _)]
  field_simp

/-- *The scattering matrix of a constant potential at $`z^2 = |c|^2`.* Then $`G(t, z)` is
$`\begin{pmatrix} e^{-itz} (1 + izt) & e^{-itz} t \operatorname{conj}(c) \\ e^{itz} t c & e^{itz} (1 - izt) \end{pmatrix}`.
-/
theorem diracScatteringMatrix_const_of_sq_eq (c z : ℂ) (hz : z ^ 2 = (‖c‖ : ℂ) ^ 2) (t : ℝ) :
    diracScatteringMatrix (fun _ ↦ c) t z =
      !![exp (-I * (t * z)) * (1 + I * z * t), exp (-I * (t * z)) * t * conj c;
        exp (I * (t * z)) * t * c, exp (I * (t * z)) * (1 - I * z * t)] :=
  diracScatteringMatrix_const_of_eq c z 1 t t (by
    rw [diracFundamentalMatrix_const_of_sq_eq c z hz t, one_smul])

/-- *The transmission function of a constant potential at $`z^2 = |c|^2`*:
$`a(t, z) = e^{itz} (1 - izt)`. -/
theorem diracScatteringA_const_of_sq_eq (c z : ℂ) (hz : z ^ 2 = (‖c‖ : ℂ) ^ 2) (t : ℝ) :
    diracScatteringA (fun _ ↦ c) t z = exp (I * (t * z)) * (1 - I * z * t) := by
  rw [diracScatteringA_def, diracScatteringMatrix_const_of_sq_eq c z hz]
  simp

/-- *The reflection numerator of a constant potential at $`z^2 = |c|^2`*:
$`b(t, z) = e^{itz} t c`. -/
theorem diracScatteringB_const_of_sq_eq (c z : ℂ) (hz : z ^ 2 = (‖c‖ : ℂ) ^ 2) (t : ℝ) :
    diracScatteringB (fun _ ↦ c) t z = exp (I * (t * z)) * t * c := by
  rw [diracScatteringB_def, diracScatteringMatrix_const_of_sq_eq c z hz]
  simp

/-- *The reflection coefficient of a constant potential at $`z^2 = |c|^2`*:
$`\rho(t, z) = c t / (1 - izt)`. -/
theorem diracScatteringRho_const_of_sq_eq (c z : ℂ) (hz : z ^ 2 = (‖c‖ : ℂ) ^ 2) (t : ℝ) :
    diracScatteringRho (fun _ ↦ c) t z = c * t / (1 - I * z * t) := by
  rw [diracScatteringRho_def, diracScatteringA_const_of_sq_eq c z hz,
    diracScatteringB_const_of_sq_eq c z hz, mul_assoc, mul_div_mul_left _ _ (exp_ne_zero _),
    mul_comm (t : ℂ)]

/-- *Constant potentials at $`z = 0`.* For the constant potential $`q = c`, the scattering matrix at
$`z = 0` is
$`G(t, 0) = \cosh(t|c|) + (\sinh(t|c|) / |c|) \begin{pmatrix} 0 & \operatorname{conj}(c) \\ c & 0 \end{pmatrix}`.
-/
theorem diracScatteringMatrix_const_zero (c : ℂ) (t : ℝ) :
    diracScatteringMatrix (fun _ ↦ c) t 0 =
      (Real.cosh (t * ‖c‖) : ℂ) • 1 + (Real.sinh (t * ‖c‖) / ‖c‖ : ℂ) • !![0, conj c; c, 0] := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [← Pi.zero_def]
  rw [diracScatteringMatrix_const c 0 (κ := ‖c‖) (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    (by ring)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- *Constant potentials at $`z = 0`.* For the constant potential $`q = c`,
$`a(t, 0) = \cosh(t|c|)`.
-/
theorem diracScatteringA_const_zero (c : ℂ) (t : ℝ) :
    diracScatteringA (fun _ ↦ c) t 0 = Real.cosh (t * ‖c‖) := by
  rw [diracScatteringA_def, diracScatteringMatrix_const_zero]
  simp

/-- *Constant potentials at $`z = 0`.* For the constant potential $`q = c`,
$`b(t, 0) = (c / |c|) \sinh(t|c|)`. -/
theorem diracScatteringB_const_zero (c : ℂ) (t : ℝ) :
    diracScatteringB (fun _ ↦ c) t 0 = c / ‖c‖ * Real.sinh (t * ‖c‖) := by
  rw [diracScatteringB_def, diracScatteringMatrix_const_zero]
  simp [div_mul_comm]

end TauCeti
