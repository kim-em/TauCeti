/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Basic
import TauCeti.Analysis.ODE.Propagator.CoshSinh
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental matrix of a constant potential

For the constant potential $`q = c` and a spectral parameter $`z`, the Dirac coefficient $`K`
({name}`TauCeti.diracCoeff`) is constant in time ({name}`TauCeti.diracCoeff_const_apply`), so the
fundamental matrix is the propagator of the constant coefficient $`K`
({forward}`TauCeti.toEuclideanCLM_diracFundamentalMatrix_const`). Since $`K^2 = |c|^2 - z^2`
({name}`TauCeti.diracCoeff_mul_self`), for $`\kappa \ne 0` with $`\kappa^2 = |c|^2 - z^2` the
fundamental matrix is $`M_c(t, z) = \cosh(t\kappa) + (\sinh(t\kappa) / \kappa) K`
({forward}`TauCeti.diracFundamentalMatrix_const`), and for $`z^2 = |c|^2` it is $`1 + t K`
({forward}`TauCeti.diracFundamentalMatrix_const_of_sq_eq`). At $`z = 0` and $`\kappa = |c|` this is
$`M_c(t, 0) = \cosh(t|c|) + (\sinh(t|c|) / |c|) K` with
$`K = [[\operatorname{Re} c, -\operatorname{Im} c], [-\operatorname{Im} c, -\operatorname{Re} c]]`
({forward}`TauCeti.diracFundamentalMatrix_const_zero`).
-/

public section

open Complex Matrix

namespace TauCeti

/-- For a constant potential the fundamental matrix is the propagator of the constant Dirac
coefficient. -/
theorem toEuclideanCLM_diracFundamentalMatrix_const (c z : ℂ) (t : ℝ) :
    toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix (fun _ ↦ c) t z) =
      propagator (fun _ ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z 0))
        t 0 := by
  rw [toEuclideanCLM_diracFundamentalMatrix]
  exact congrArg (propagator · t 0) (funext fun s ↦ by rw [diracCoeff_const_apply])

/-- *The fundamental matrix of a constant potential.* If $`\kappa \ne 0` and
$`\kappa^2 = |c|^2 - z^2`, then $`M_c(t, z) = \cosh(t\kappa) + (\sinh(t\kappa) / \kappa) K` for the
constant Dirac coefficient $`K`. -/
theorem diracFundamentalMatrix_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) t z =
      cosh (t * κ) • 1 + (sinh (t * κ) / κ) • diracCoeff (fun _ ↦ c) z 0 := by
  apply EquivLike.injective (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [toEuclideanCLM_diracFundamentalMatrix_const, propagator_const_eq_ccosh_add_csinh hκ
    (by rw [← map_mul, diracCoeff_mul_self, hκ2, map_smul, map_one]), sub_zero]
  simp only [map_add, map_smul, map_one]

/-- *The fundamental matrix of a constant potential at $`z^2 = |c|^2`.* Then the Dirac coefficient
$`K` squares to zero and $`M_c(t, z) = 1 + t K`. -/
theorem diracFundamentalMatrix_const_of_sq_eq (c z : ℂ) (hz : z ^ 2 = (‖c‖ : ℂ) ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) t z = 1 + (t : ℂ) • diracCoeff (fun _ ↦ c) z 0 := by
  apply EquivLike.injective (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [toEuclideanCLM_diracFundamentalMatrix_const,
    propagator_const_eq_one_add_of_mul_self_eq_zero
      (by rw [← map_mul, diracCoeff_mul_self, hz, sub_self, zero_smul, map_zero]), sub_zero]
  simp only [map_add, map_smul, map_one, RCLike.ofReal_eq_complex_ofReal]

/-- *A constant potential at $`z = 0`.* For a constant {lean}`c`,
$`M_c(t, 0) = \cosh(t|c|) + (\sinh(t|c|)/|c|) \Omega Q_c`, with
$`\Omega Q_c = [[\operatorname{Re} c, -\operatorname{Im} c], [-\operatorname{Im} c, -\operatorname{Re} c]]`;
for $`c = 0` both sides are $`1`. -/
theorem diracFundamentalMatrix_const_zero (c : ℂ) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) t 0 =
      (Real.cosh (t * ‖c‖) : ℂ) • 1 + ((Real.sinh (t * ‖c‖) / ‖c‖ : ℝ) : ℂ) •
        !![(c.re : ℂ), -(c.im : ℂ); -(c.im : ℂ), -(c.re : ℂ)] := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [← Pi.zero_def, diracFundamentalMatrix_zero_potential, ← Matrix.one_fin_two]
  rw [diracFundamentalMatrix_const c 0 (κ := ‖c‖) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    (by ring), diracCoeff_const_zero]
  norm_cast

end TauCeti
