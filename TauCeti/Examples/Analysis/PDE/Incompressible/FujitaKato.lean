/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato
import scripts.DocRoles

set_option doc.verso true

/-!
# Scale invariance of the Fujita–Kato smallness conditions

If $`u` solves the Navier–Stokes equations, so does
$`u_\lambda(t, x) = \lambda u(\lambda^2 t, \lambda x)` for every $`\lambda > 0`. Its initial datum
is $`\lambda u_0(\lambda \cdot)`. This file checks that the smallness conditions of the Fujita–Kato
theorems in {module}`TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato` are invariant
under $`u_0 \mapsto \lambda u_0(\lambda \cdot)` when $`E` has dimension three.

On $`L^2(E; E)` with $`d = \operatorname{finrank}(\mathbb{R}, E)`, the datum
$`\lambda u_0(\lambda \cdot)` is $`\lambda^{1 - d/2}` times the normalized dilation of $`u_0` by
$`\lambda^{-1}` ({name}`TauCeti.ae_eq_rpow_smul_dilateLp`). Since normalized dilations scale
$`|\cdot|_{\dot H^s}` by a power,
$`|\lambda u_0(\lambda \cdot)|_{\dot H^s} = \lambda^{s + 1 - d/2} |u_0|_{\dot H^s}`
({name}`TauCeti.eHomogeneousSobolevNorm_rpow_smul_dilateLp`, in
{module}`TauCeti.Analysis.Sobolev.Homogeneous.Basic`). In dimension three:

* $`|u_0|_{\dot H^{1/2}}` and $`\|u_0\|_{L^3}` are unchanged
  ({forward (full := TauCeti.eHomogeneousSobolevNorm_half_rpow_smul_dilateLp)}`eHomogeneousSobolevNorm_half_rpow_smul_dilateLp`,
  {forward (full := TauCeti.eLpNorm_three_smul_comp_smul)}`eLpNorm_three_smul_comp_smul`), so the
  conditions $`|u_0|_{\dot H^{1/2}} \le c \nu` and $`\|u_0\|_3 \le c \nu` are dimensionally
  consistent;
* $`|u_0|_{\dot H^1}`, the $`L^2` norm of $`\nabla u_0`, is multiplied by $`\lambda^{1/2}`
  ({forward (full := TauCeti.eHomogeneousSobolevNorm_one_rpow_smul_dilateLp)}`eHomogeneousSobolevNorm_one_rpow_smul_dilateLp`),
  and $`\|u_0\|_2` by $`\lambda^{-1/2}`;
* hence the existence time $`c \nu^3 / \|\nabla u_0\|_2^4` for data in $`H^1` becomes
  $`T / \lambda^2`:
  $`(T / \lambda^2) |\lambda u_0(\lambda \cdot)|^4_{\dot H^1} = T |u_0|^4_{\dot H^1}`
  ({forward (full := TauCeti.ofReal_div_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp_pow_four)}`ofReal_div_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp_pow_four`),
  and the condition $`\|u_0\|_2 |u_0|_{\dot H^1} \le c \nu^2` for global solutions is unchanged
  ({forward (full := TauCeti.enorm_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp)}`enorm_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp`).
-/

public section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {l : ℝ}

variable (hE : finrank ℝ E = 3)
include hE

/-- *The critical seminorm is scale-invariant.* In dimension three,
$`|\lambda u_0(\lambda \cdot)|_{\dot H^{1/2}} = |u_0|_{\dot H^{1/2}}`. -/
theorem eHomogeneousSobolevNorm_half_rpow_smul_dilateLp (hl : 0 < l)
    (u₀ : Lp E 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀))
        (1 / 2) =
      Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀)
        (1 / 2) := by
  rw [eHomogeneousSobolevNorm_rpow_smul_dilateLp hl, hE]
  norm_num

/-- *The gradient norm scales by $`\lambda^{1/2}`.* In dimension three,
$`|\lambda u_0(\lambda \cdot)|_{\dot H^1} = \lambda^{1/2} |u_0|_{\dot H^1}`. -/
theorem eHomogeneousSobolevNorm_one_rpow_smul_dilateLp (hl : 0 < l)
    (u₀ : Lp E 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
        (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀)) 1 =
      ENNReal.ofReal (l ^ (1 / 2 : ℝ)) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 := by
  rw [eHomogeneousSobolevNorm_rpow_smul_dilateLp hl, hE]
  norm_num

/-- *The critical Lebesgue norm is scale-invariant.* In dimension three,
$`\|\lambda u_0(\lambda \cdot)\|_{L^3} = \|u_0\|_{L^3}` for every function {lean}`u₀`. -/
theorem eLpNorm_three_smul_comp_smul (hl : 0 < l) (u₀ : E → E) :
    eLpNorm (fun x ↦ l • u₀ (l • x)) 3 volume = eLpNorm u₀ 3 volume := by
  have h := Measure.eLpNorm_rpow_neg_smul_comp_inv_smul volume u₀ (inv_pos.2 hl) 1 3
  simp only [Real.rpow_neg_one, inv_inv, hE, ENNReal.toReal_ofNat] at h
  rw [h]
  norm_num

/-- *The existence time for data in $`H^1` scales like $`\lambda^{-2}`.* In dimension three,
$`(T / \lambda^2) |\lambda u_0(\lambda \cdot)|^4_{\dot H^1} = T |u_0|^4_{\dot H^1}`, so the
condition $`T |u_0|^4_{\dot H^1} \le c \nu^3` of
{name}`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_mul_pow_four_le` holds for
$`(T, u_0)` exactly when it holds for $`(T / \lambda^2, \lambda u_0(\lambda \cdot))`. -/
theorem ofReal_div_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp_pow_four (hl : 0 < l)
    (T : ℝ) (u₀ : Lp E 2 (volume : Measure E)) :
    ENNReal.ofReal (T / l ^ 2) * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
          (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀))
        1 ^ 4 =
      ENNReal.ofReal T * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 ^ 4 := by
  have hpow : (l ^ (1 / 2 : ℝ)) ^ 4 = l ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    norm_num
  rw [eHomogeneousSobolevNorm_one_rpow_smul_dilateLp hE hl, mul_pow, ← mul_assoc,
    ← ENNReal.ofReal_pow (by positivity), hpow, ← ENNReal.ofReal_mul' (by positivity),
    div_mul_cancel₀ _ (by positivity)]

/-- *The smallness condition for global solutions with data in $`H^1` is scale-invariant.* In
dimension three,
$`\|\lambda u_0(\lambda \cdot)\|_2 |\lambda u_0(\lambda \cdot)|_{\dot H^1} = \|u_0\|_2 |u_0|_{\dot H^1}`,
so the condition $`\|u_0\|_2 |u_0|_{\dot H^1} \le c \nu^2` of
{name}`TauCeti.exists_memLp_four_isNavierStokesMildSolutionAE_of_enorm_mul_le` is unchanged. -/
theorem enorm_mul_eHomogeneousSobolevNorm_one_rpow_smul_dilateLp (hl : 0 < l)
    (u₀ : Lp E 2 (volume : Measure E)) :
    ‖l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀‖ₑ *
        Lp.eHomogeneousSobolevNorm ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume
          (l ^ (1 - (finrank ℝ E : ℝ) / 2) • Measure.dilateLp volume ℝ 2 l⁻¹ (inv_pos.2 hl) u₀))
          1 =
      ‖u₀‖ₑ * Lp.eHomogeneousSobolevNorm
        ((WithLp.complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume u₀) 1 := by
  rw [eHomogeneousSobolevNorm_one_rpow_smul_dilateLp hE hl, eNorm_smul,
    LinearIsometryEquiv.eNorm_map, mul_mul_mul_comm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  norm_num [Real.abs_rpow_of_nonneg hl.le, abs_of_pos hl, ← Real.rpow_add hl, hE]

end TauCeti
