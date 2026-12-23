/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Norm
public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
import TauCeti.Analysis.Fourier.BooleanCube.Noise.Vector
import scripts.DocRoles

set_option doc.verso true

/-!
# Hypercontractive moment comparison for Rademacher sums

For $`1 < p \le q` and a finite family $`y` in a real seminormed space,
$`K_q(y) \le \sqrt{(q - 1) / (p - 1)}\, K_p(y)`, where $`K_p` is the Rademacher moment
{name}`TauCeti.rademacherMoment`. The constant depends only on the exponents, not on the space, on
the family, or on its length.

Read on the Boolean cube, the random sum $`\sum_i \varepsilon_i y_i` is the function
$`x \mapsto \sum_i \operatorname{walsh}(\{i\}, x) \cdot y_i` of Walsh degree one, and $`K_p(y)` is
the uniform $`L^p` norm of its norm
({forward}`TauCeti.cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment`). Vector noise with
parameter $`\rho` multiplies this function by $`\rho`. For {forward_lean}`ρ = √((p - 1) / (q - 1))`
hypercontractivity of vector noise ({name}`TauCeti.cubeNorm_norm_cubeNoise_le_of_sq_mul_le`) gives
$`\rho K_q(y) \le K_p(y)`.

## Main results

* {forward}`TauCeti.cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment`: $`K_p(y)` as a cube
  norm of a sum of degree one.
* {forward}`TauCeti.rademacherMoment_le_sqrt_mul`: $`K_q(y) \le \sqrt{(q - 1) / (p - 1)}\, K_p(y)`
  for $`1 < p \le q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces II_,
  Springer, 2017, §6.2, 6.2.4, pp. 21–22.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]

/-- The Rademacher {lean}`p`-th moment of {lean}`y` is the uniform cube $`L^p` norm of the norm of
the sum {lean}`fun x ↦ ∑ i, walsh {i} x • y i` of Walsh degree one. -/
theorem cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment [Module ℝ E] (p : ℝ)
    (y : ι → E) :
    cubeNorm p (fun x ↦ ‖∑ i, walsh {i} x • y i‖) = rademacherMoment p y := by
  rw [cubeNorm_def, rademacherMoment_def, one_div]
  congr 1
  refine (Fintype.expect_equiv (signCubeEquiv ι) (fun ε ↦ ‖∑ i, ε i • y i‖ ^ p)
    (fun x ↦ |‖∑ i, walsh {i} x • y i‖| ^ p) fun ε ↦ ?_).symm
  simp [Units.smul_def, Int.cast_smul_eq_zsmul]

/-- *Hypercontractive moment comparison for Rademacher sums.* For $`1 < p \le q`, the
Rademacher moments of every finite family in a real seminormed space satisfy
$`K_q(y) \le \sqrt{(q - 1) / (p - 1)}\, K_p(y)`. -/
theorem rademacherMoment_le_sqrt_mul [NormedSpace ℝ E] {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (y : ι → E) :
    rademacherMoment q y ≤ √((q - 1) / (p - 1)) * rademacherMoment p y := by
  have hp₁ : 0 < p - 1 := sub_pos.2 hp
  have hq₁ : 0 < q - 1 := hp₁.trans_le (by linarith)
  set ρ := √((p - 1) / (q - 1)) with hρ_def
  have hρ : 0 < ρ := sqrt_pos.2 (div_pos hp₁ hq₁)
  have hρq : ρ ^ 2 * (q - 1) = p - 1 := by
    rw [sq_sqrt (div_pos hp₁ hq₁).le, div_mul_cancel₀ _ hq₁.ne']
  have key := cubeNorm_norm_cubeNoise_le_of_sq_mul_le hpq (by linarith) hρq.le
    (fun x ↦ ∑ i, walsh {i} x • y i)
  rw [cubeNoise_sum_walsh_singleton_smul,
    cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment] at key
  have hscale : cubeNorm q (fun x ↦ ‖ρ • ∑ i, walsh {i} x • y i‖) =
      ρ * rademacherMoment q y := by
    have h : (fun x ↦ ‖ρ • ∑ i, walsh {i} x • y i‖) =
        ρ • fun x ↦ ‖∑ i, walsh {i} x • y i‖ := by
      ext x
      simp [norm_smul, abs_of_pos hρ]
    rw [h, cubeNorm_smul (by linarith), abs_of_pos hρ,
      cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment]
  rw [hscale] at key
  have hinv : √((q - 1) / (p - 1)) = ρ⁻¹ := by
    rw [hρ_def, ← sqrt_inv, inv_div]
  rw [hinv]
  exact (le_inv_mul_iff₀ hρ).2 key

end TauCeti
