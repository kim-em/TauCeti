/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Quadratic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight-two division values at quadratic points

For an integral quadratic point $`\tau`, multiplication matrices act on the residue indexing a
single-residue weight-two Eisenstein series by multiplying its division point in
$`\mathbb{Z} \tau + \mathbb{Z}`. The formula
{forward}`TauCeti.EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply` expresses
this action as a value of the Weierstrass function. It supplies the division-value calculation for
multiplication matrices acting on Fricke functions.

## References

* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §2, for the
  multiplication matrices in the basis $`(\tau, 1)`.
-/

public noncomputable section

open PeriodPair QuadraticAlgebra
open scoped Matrix UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- *Multiplication matrices multiply division points.* Let $`\tau \in \mathbb{H}` satisfy
$`\tau^2 + B \tau + C = 0` and let {lean}`(z : QuadraticAlgebra ℤ (-C) (-B))`, with image $`s =`
{lean}`(z.re : ℂ) + z.im * (τ : ℂ)` in $`\mathbb{Z} \tau + \mathbb{Z}`. If $`M` is the reduction
modulo {lean}`N` of the multiplication matrix of {lean}`z`, the division value of the residue $`a M`
at {lean}`τ` is $`N^{-2} \wp(s (a_0 \tau + a_1) / N; \mathbb{Z} \tau + \mathbb{Z})`: the matrix $`M`
multiplies the division point $`(a_0 \tau + a_1) / N` by $`s`. -/
theorem EisensteinSeries.weightedG2_single_vecMul_map_periodMulMatrix_apply {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (z : QuadraticAlgebra ℤ (-C) (-B)) (a : Fin 2 → ZMod N) :
    EisensteinSeries.weightedG2
        (Pi.single (a ᵥ* z.periodMulMatrix.map (Int.castRingHom (ZMod N))) (1 : ℂ)) τ =
      ((N : ℂ) ^ 2)⁻¹ *
        ℘[τ.periodPair] ((z.re + z.im * τ) * (((a 0).val * (τ : ℂ) + (a 1).val) / N)) := by
  -- Lift `a` to integers; the integral multiplication matrix then reduces to `M`.
  let r : Fin 2 → ℤ := fun i ↦ ((a i).val : ℤ)
  have hr : a ᵥ* z.periodMulMatrix.map (Int.castRingHom (ZMod N)) =
      fun i ↦ (((r ᵥ* z.periodMulMatrix) i : ℤ) : ZMod N) := by
    ext i
    simp [r, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h := τ.quadraticOrderEquiv_mul_divisionPoint hτ z r N
  rw [UpperHalfPlane.coe_quadraticOrderEquiv] at h
  simp only [r, Int.cast_natCast] at h
  rw [EisensteinSeries.weightedG2_single_apply, h,
    UpperHalfPlane.weierstrassP_periodPair_div_eq_val, hr]

end TauCeti
