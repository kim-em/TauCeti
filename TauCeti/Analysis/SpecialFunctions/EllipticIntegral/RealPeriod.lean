/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.OneRealRoot
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Cubic
import scripts.DocRoles

set_option doc.verso true

/-!
# The real period of a Weierstrass curve in closed form

This file evaluates the real period {name}`WeierstrassCurve.realPeriod` of a Weierstrass curve $`W`
over $`\mathbb{R}` by the complete elliptic integral of the first kind and by the
arithmetic-geometric mean, in both cases of the factorization of its $`2`-torsion polynomial
{name}`WeierstrassCurve.Ψ₂Sq` over $`\mathbb{R}`. The AGM forms are how the real period in the
Birch–Swinnerton-Dyer quotient is computed in practice, the AGM converging quadratically.

*Three real roots.* If $`\Psi_2^{\mathrm{Sq}}(x) = 4 (x - e_1)(x - e_2)(x - e_3)` with
$`e_3 < e_2 < e_1`, the case of a curve whose real points have two components, then
{name}`WeierstrassCurve.Ψ₂Sq` is positive exactly on $`(e_3, e_2) \cup (e_1, \infty)`
({name}`TauCeti.Real.setOf_cubic_pos`), and the evaluation of the cubic integral over each of these
intervals gives

  $`\Omega(W) = 4 K(k) / \sqrt{e_1 - e_3} = 2\pi / M(\sqrt{e_1 - e_3}, \sqrt{e_1 - e_2})`,

where {forward_lean}`k = √((e₂ - e₃) / (e₁ - e₃))` and $`M` is the arithmetic-geometric mean.

*One real root.* If $`\Psi_2^{\mathrm{Sq}}(x) = 4 (x - e_1)((x - a)^2 + b^2)` with $`b \ne 0`, the
case of a curve whose real points are connected, then $`\Omega(W)` is twice the cubic integral over
$`(e_1, \infty)` ({name}`WeierstrassCurve.realPeriod_eq_integral_of_one_real_root`), and its
evaluation gives

  $`\Omega(W) = 2 K(k) / \sqrt{A} = 2\pi / M(2\sqrt{A}, \sqrt{2A + 2(e_1 - a)})`,

where $`A = \sqrt{(e_1 - a)^2 + b^2}` and $`k = \sqrt{(A + a - e_1) / (2A)}`.

## Main results

* {forward}`WeierstrassCurve.realPeriod_eq_four_mul_agmIntegral_of_three_real_roots`:
  $`\Omega(W) = 4 \cdot \operatorname{agmIntegral}(\sqrt{e_1 - e_2}, \sqrt{e_1 - e_3})`.
* {forward}`WeierstrassCurve.realPeriod_eq_of_three_real_roots`:
  $`\Omega(W) = 4 K(k) / \sqrt{e_1 - e_3}`.
* {forward}`WeierstrassCurve.realPeriod_eq_two_mul_pi_div_agm_of_three_real_roots`:
  $`\Omega(W) = 2\pi / M(\sqrt{e_1 - e_3}, \sqrt{e_1 - e_2})`.
* {forward}`WeierstrassCurve.realPeriod_eq_of_one_real_root`: $`\Omega(W) = 2 K(k) / \sqrt{A}`.
* {forward}`WeierstrassCurve.realPeriod_eq_two_mul_pi_div_agm_of_one_real_root`:
  $`\Omega(W) = 2\pi / M(2\sqrt{A}, \sqrt{2A + 2(e_1 - a)})`.

## References

* J. E. Cremona, _Algorithms for Modular Elliptic Curves_, 2nd ed., Cambridge, 1997, §3.7.
-/

public section

open MeasureTheory Set
open NNReal (agm)
open Real TauCeti TauCeti.Real
open scoped Real

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ) {e₁ e₂ e₃ a b : ℝ}

/-- With three real roots $`e_3 < e_2 < e_1`, the real period integral splits as the cubic integrals
over $`(e_3, e_2)` and over $`(e_1, \infty)`. -/
private theorem realPeriodLIntegral_eq_add_of_three_real_roots (h₃₂ : e₃ < e₂) (h₂₁ : e₂ < e₁)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e₁) * (x - e₂) * (x - e₃)) :
    W.realPeriodLIntegral =
      (∫⁻ x in Ioo e₃ e₂, ENNReal.ofReal (√(4 * (x - e₁) * (x - e₂) * (x - e₃)))⁻¹) +
        ∫⁻ x in Ioi e₁, ENNReal.ofReal (√(4 * (x - e₁) * (x - e₂) * (x - e₃)))⁻¹ := by
  simp only [realPeriodLIntegral_def, hW]
  rw [setOf_cubic_pos h₃₂ h₂₁, lintegral_union measurableSet_Ioi
    (disjoint_left.2 fun x hx hx' ↦ by linarith [hx.2, mem_Ioi.1 hx'])]

/-- *The real period with three real roots, by the AGM integral.* If
$`\Psi_2^{\mathrm{Sq}}(x) = 4 (x - e_1)(x - e_2)(x - e_3)` with $`e_3 < e_2 < e_1`, then
$`\Omega(W)` is four times the AGM integral of the axes $`\sqrt{e_1 - e_2}` and $`\sqrt{e_1 - e_3}`.
-/
theorem realPeriod_eq_four_mul_agmIntegral_of_three_real_roots (h₃₂ : e₃ < e₂) (h₂₁ : e₂ < e₁)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e₁) * (x - e₂) * (x - e₃)) :
    W.realPeriod = 4 * agmIntegral √(e₁ - e₂) √(e₁ - e₃) := by
  rw [realPeriod_def, W.realPeriodLIntegral_eq_add_of_three_real_roots h₃₂ h₂₁ hW,
    lintegral_Ioo_inv_sqrt_cubic_eq_agmIntegral h₃₂ h₂₁,
    lintegral_Ioi_inv_sqrt_cubic_eq_agmIntegral h₂₁ (h₃₂.trans h₂₁), ← two_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (agmIntegral_pos (sqrt_pos.2 (by linarith)) (sqrt_pos.2 (by linarith))).le,
    ENNReal.toReal_ofNat]
  ring

/-- *The real period with three real roots, by the complete elliptic integral.* If
$`\Psi_2^{\mathrm{Sq}}(x) = 4 (x - e_1)(x - e_2)(x - e_3)` with $`e_3 < e_2 < e_1`, then
$`\Omega(W) = 4 K(k) / \sqrt{e_1 - e_3}` with modulus {forward_lean}`k = √((e₂ - e₃) / (e₁ - e₃))`.
-/
theorem realPeriod_eq_of_three_real_roots (h₃₂ : e₃ < e₂) (h₂₁ : e₂ < e₁)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e₁) * (x - e₂) * (x - e₃)) :
    W.realPeriod = 4 * legendreK √((e₂ - e₃) / (e₁ - e₃)) / √(e₁ - e₃) := by
  rw [W.realPeriod_eq_four_mul_agmIntegral_of_three_real_roots h₃₂ h₂₁ hW,
    agmIntegral_sqrt_sub_eq_legendreK h₃₂.le h₂₁, mul_div_assoc]

/-- *The real period with three real roots, by the AGM.* If
$`\Psi_2^{\mathrm{Sq}}(x) = 4 (x - e_1)(x - e_2)(x - e_3)` with $`e_3 < e_2 < e_1`, then
$`\Omega(W) = 2\pi / M(\sqrt{e_1 - e_3}, \sqrt{e_1 - e_2})`, where $`M` is the arithmetic-geometric
mean. -/
theorem realPeriod_eq_two_mul_pi_div_agm_of_three_real_roots (h₃₂ : e₃ < e₂) (h₂₁ : e₂ < e₁)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e₁) * (x - e₂) * (x - e₃)) :
    W.realPeriod = 2 * π / agm (√(e₁ - e₃)).toNNReal (√(e₁ - e₂)).toNNReal := by
  have hagm := agmIntegral_eq_pi_div_two_div_agm
    (a := (√(e₁ - e₃)).toNNReal) (b := (√(e₁ - e₂)).toNNReal)
  rw [Real.coe_toNNReal _ (sqrt_nonneg _), Real.coe_toNNReal _ (sqrt_nonneg _),
    agmIntegral_comm] at hagm
  rw [W.realPeriod_eq_four_mul_agmIntegral_of_three_real_roots h₃₂ h₂₁ hW, hagm]
  ring

/-- *The real period with one real root, by the complete elliptic integral.* If
$`\Psi_2^{\mathrm{Sq}}(x) = 4 (x - e_1)((x - a)^2 + b^2)` with $`b \ne 0`, then
$`\Omega(W) = 2 K(k) / \sqrt{A}`, where $`A = \sqrt{(e_1 - a)^2 + b^2}` is the distance from
{lean}`e₁` to the nonreal roots $`a \pm b i` and the modulus is $`k = \sqrt{(A + a - e_1) / (2A)}`.
-/
theorem realPeriod_eq_of_one_real_root (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e₁) * ((x - a) ^ 2 + b ^ 2)) :
    W.realPeriod = 2 * legendreK √((√((e₁ - a) ^ 2 + b ^ 2) + a - e₁) /
      (2 * √((e₁ - a) ^ 2 + b ^ 2))) / √(√((e₁ - a) ^ 2 + b ^ 2)) := by
  have hq := sqrt_add_sub_div_two_mul_sqrt_mem_Ico (e₁ := e₁) (a := a) (Or.inl hb)
  have hK := legendreK_pos (by rw [sq_sqrt hq.1]; exact hq.2)
  rw [realPeriod_def, W.realPeriodLIntegral_eq_of_one_real_root hb hW,
    lintegral_Ioi_inv_sqrt_mul_sq_add_sq_eq_legendreK (Or.inl hb),
    ENNReal.toReal_ofReal (div_nonneg hK.le (sqrt_nonneg _)), mul_div_assoc]

/-- *The real period with one real root, by the AGM.* If
$`\Psi_2^{\mathrm{Sq}}(x) = 4 (x - e_1)((x - a)^2 + b^2)` with $`b \ne 0`, then
$`\Omega(W) = 2\pi / M(2\sqrt{A}, \sqrt{2A + 2(e_1 - a)})`, where $`A = \sqrt{(e_1 - a)^2 + b^2}`
and $`M` is the arithmetic-geometric mean. -/
theorem realPeriod_eq_two_mul_pi_div_agm_of_one_real_root (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e₁) * ((x - a) ^ 2 + b ^ 2)) :
    W.realPeriod = 2 * π / agm (2 * √(√((e₁ - a) ^ 2 + b ^ 2))).toNNReal
      (√(2 * √((e₁ - a) ^ 2 + b ^ 2) + 2 * (e₁ - a))).toNNReal := by
  have hq := sqrt_add_sub_div_two_mul_sqrt_mem_Ico (e₁ := e₁) (a := a) (Or.inl hb)
  rw [W.realPeriod_eq_of_one_real_root hb hW]
  have hA : 0 < √((e₁ - a) ^ 2 + b ^ 2) := sqrt_pos.2 (by positivity)
  set A := √((e₁ - a) ^ 2 + b ^ 2)
  clear_value A
  set q := (A + a - e₁) / (2 * A)
  have hk : √q ^ 2 < 1 := by rw [sq_sqrt hq.1]; exact hq.2
  -- Scaled by `2√A`, the complementary modulus `√(1 - q)` is `√(2A + 2(e₁ - a))`.
  have hk' : √(2 * A + 2 * (e₁ - a)) = 2 * √A * √(1 - √q ^ 2) := by
    rw [eq_comm, ← sqrt_sq (by positivity : 0 ≤ 2 * √A * √(1 - √q ^ 2)), mul_pow, mul_pow,
      sq_sqrt hA.le, sq_sqrt hq.1, sq_sqrt (by linarith [hq.2])]
    congr 1
    simp only [q]
    field_simp
    ring
  have hagm : agm (2 * √A).toNNReal (2 * √A * √(1 - √q ^ 2)).toNNReal =
      (2 * √A).toNNReal * agm 1 (√(1 - √q ^ 2)).toNNReal := by
    rw [toNNReal_mul (p := 2 * √A) (q := √(1 - √q ^ 2)) (by positivity),
      ← NNReal.agm_mul_distrib, mul_one]
  have hM : (0 : ℝ) < agm 1 (√(1 - √q ^ 2)).toNNReal :=
    NNReal.agm_pos one_pos (toNNReal_pos.2 (sqrt_pos.2 (by linarith)))
  rw [legendreK_eq_pi_div_two_mul_agm hk, hk', hagm, NNReal.coe_mul,
    coe_toNNReal _ (by positivity)]
  field_simp

end WeierstrassCurve
