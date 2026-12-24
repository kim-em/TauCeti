/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Erf.IncompleteGamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# Incomplete Gamma special values at one half

For real $`x \ge 0`, the upper incomplete Gamma function at shape $`1/2` satisfies
$`\Gamma(1/2, x) = \sqrt{\pi} \cdot \operatorname{erfc}(\sqrt{x})`. For complex $`z` with
$`\operatorname{Re} z > 0`, it satisfies
$`\Gamma(1/2, z^2) = \sqrt{\pi} \cdot \operatorname{erfc}(z)` (DLMF 8.4.6). These identities relate
the complementary error function to the upper incomplete Gamma family.

This file also proves {forward}`Complex.regularizedGamma_one_half`
($`P(\tfrac{1}{2}, z) = \operatorname{erf}(z^{1/2})` for every complex $`z`, with the principal
square root), {forward}`Complex.tricomiIncompleteGamma_one_half_neg_sq` (the Dawson form of
$`\gamma^*(\tfrac{1}{2}, -z^2)`, DLMF 8.4.3), and
{forward}`Complex.regularizedGammaQ_natCast_add_one_half` (DLMF 8.4.14, in terms of the principal
square root for every complex argument). Substituting $`z^2` with $`\operatorname{Re} z > 0`
recovers the squared-argument forms via {name}`Complex.sq_cpow_two_inv`.

The latter special values are adapted from
[DLMF/IncompleteGamma/SpecialValues.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/IncompleteGamma/SpecialValues.lean)
(the source's Tricomi half negative-square lemma, the source's lemma on the regularized incomplete
Gamma Q at half-integers) of [lean-DLMF](https://github.com/bjbraams/lean-DLMF).
-/

public section

open Filter Set Finset
open scoped Real

namespace Complex

/-- The upper incomplete Gamma at shape $`1/2` and nonnegative real argument {lean}`x` equals
$`\sqrt{\pi}` times the complementary error function at $`\sqrt{x}` (DLMF 8.4.6). -/
theorem upperIncompleteGamma_half_ofReal_eq_erfc {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma (1 / 2) (x : ℂ) =
      (Real.sqrt Real.pi * TauCeti.Real.erfc (Real.sqrt x) : ℝ) := by
  have hre : 0 < (1 / 2 : ℂ).re := by norm_num
  have hP := regularizedGamma_ofReal (s := 1 / 2) (by norm_num) hx
  push_cast at hP
  have herf := TauCeti.Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg x)
  rw [Real.sq_sqrt hx] at herf
  have hlower : partialGamma (1 / 2) x =
      (Real.sqrt Real.pi : ℂ) * (TauCeti.Real.erf (Real.sqrt x) : ℂ) := calc
    _ = lowerIncompleteGamma (1 / 2) x :=
      (lowerIncompleteGamma_ofReal_eq_partialGamma _ hre hx).symm
    _ = _ := by rw [lowerIncompleteGamma_def, Gamma_one_half_eq_sqrt, hP, ← herf]
  have hsum := partialGamma_add_upperIncompleteGamma hre hx
  rw [hlower, Gamma_one_half_eq_sqrt] at hsum
  rw [TauCeti.Real.erfc_def]
  push_cast
  linear_combination hsum

/-- *DLMF 8.4.6*: on the right half-plane, $`\Gamma(1/2, z^2) = \sqrt{\pi} \operatorname{erfc}(z)`.
-/
theorem upperIncompleteGamma_half_sq_eq_erfc {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma (1 / 2) (z ^ 2) =
      (Real.sqrt Real.pi : ℂ) * TauCeti.Complex.erfc z := by
  let U : Set ℂ := {w | 0 < w.re}
  have hsquare : MapsTo (fun w : ℂ => w ^ 2) U slitPlane := by
    intro w (hw : 0 < w.re)
    simpa only [pow_two] using TauCeti.mul_mem_slitPlane_of_re_pos hw hw
  have hΓ : AnalyticOnNhd ℂ (fun w : ℂ => upperIncompleteGamma (1 / 2) (w ^ 2)) U :=
    (analyticOnNhd_upperIncompleteGamma _).comp (by fun_prop) hsquare
  have hE : AnalyticOnNhd ℂ (fun w => (Real.sqrt Real.pi : ℂ) * TauCeti.Complex.erfc w) U :=
    analyticOnNhd_const.mul (fun w _ => TauCeti.Complex.differentiable_erfc.analyticAt w)
  have h₁ : ((1 : ℝ) : ℂ) ∈ U := by
    norm_num [U]
  refine hΓ.differentiableOn.eqOn_of_frequently_ofReal_eq hE.differentiableOn
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected h₁ ?_ hz
  refine (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).mono ?_)).frequently
  intro x hx
  simpa only [ofReal_pow, ofReal_mul, Real.sqrt_sq hx.le, TauCeti.Complex.erfc_ofReal]
    using upperIncompleteGamma_half_ofReal_eq_erfc (sq_nonneg x)

/-- The regularized lower Gamma function at shape $`\tfrac{1}{2}` is $`\operatorname{erf}(z^{1/2})`,
with the principal square root, for every complex {lean}`z` (DLMF 8.4.1). -/
theorem regularizedGamma_one_half (z : ℂ) :
    regularizedGamma (1 / 2) z = TauCeti.Complex.erf (z ^ (1 / 2 : ℂ)) := by
  rw [TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma]
  simp only [one_div, cpow_ofNat_inv_pow, regularizedGamma_def]

/-- *DLMF 8.4.3*: $`\gamma^*(\tfrac{1}{2}, -z^2) = 2 e^{z^2} F(z)/(z\sqrt{\pi})` for $`z \ne 0`,
with Dawson's integral {forward_lean}`F = TauCeti.dawson`. -/
theorem tricomiIncompleteGamma_one_half_neg_sq {z : ℂ} (hz : z ≠ 0) :
    tricomiIncompleteGamma (1 / 2) (-z ^ 2) =
      2 * cexp (z ^ 2) / (z * Real.sqrt π) * TauCeti.dawson z := by
  have h := TauCeti.Complex.erf_I_mul z
  rw [TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma, mul_pow, I_sq, neg_one_mul] at h
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero hz)
  rw [h]
  field_simp

/-- *DLMF 8.4.14*: for $`n : \mathbb{N}` and every complex {lean}`z`, with the principal square root
$`r`,
$`Q(n + \tfrac{1}{2}, z) = \operatorname{erfc}(r) + \frac{r e^{-z}}{\sqrt{\pi}} \sum_{k<n} \frac{z^k}{(\tfrac{1}{2})_{k+1}}`,
where the rising factorial is $`(\tfrac{1}{2})_{k+1}`, the {name}`Polynomial.eval` at
$`\tfrac{1}{2}` of {name}`ascPochhammer` $`\mathbb{C}` $`(k + 1)`. -/
theorem regularizedGammaQ_natCast_add_one_half (n : ℕ) (z : ℂ) :
    regularizedGammaQ (n + 1 / 2) z = TauCeti.Complex.erfc (z ^ (1 / 2 : ℂ)) +
      z ^ (1 / 2 : ℂ) * cexp (-z) / Real.sqrt π *
        ∑ k ∈ range n, z ^ k / (ascPochhammer ℂ (k + 1)).eval (1 / 2) := by
  by_cases hz : z = 0
  · subst z
    have ha0 : (n : ℂ) + 1 / 2 ≠ 0 :=
      ne_zero_of_re_pos (by simpa using (by positivity : (0 : ℝ) < n + 2⁻¹))
    rw [regularizedGammaQ_def, regularizedGamma_def, zero_cpow ha0,
      zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)]
    simp
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have ha := ne_neg_natCast_of_re_pos (by norm_num : 0 < (1 / 2 : ℂ).re)
  rw [add_comm (n : ℂ), regularizedGammaQ_add_natCast _ hz]
  simp only [regularizedGammaQ_def, regularizedGamma_one_half, ← TauCeti.Complex.erfc_def]
  apply congrArg (TauCeti.Complex.erfc (z ^ (1 / 2 : ℂ)) + ·)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hG := Gamma_add_natCast_eq_ascPochhammer_eval_mul ha (k + 1)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Gamma_one_half_eq_sqrt] at hG
  have hp := TauCeti.ascPochhammer_eval_ne_zero ha (k + 1)
  rw [hG]
  field_simp

end Complex
