/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of coordinates of second-order operators on the line

Under a change of coordinates $`y = \kappa(x)` a pseudodifferential operator of order $`m` stays one
of order $`m`, and its principal symbol transforms as a function on the cotangent bundle,
$`\sigma(x, \xi) = \sigma(\kappa x, \xi / \kappa'(x))`
({name (scope := "TauCeti.Analysis.Pseudodifferential.CoordinateChange.Chart")}`TauCeti.ClassicalSymbol.exists_smul_quantizeSchwartzValue_comp_eq`
in {module -checked}`TauCeti.Analysis.Pseudodifferential.CoordinateChange.Chart`). The lower-order
terms of the full symbol do not transform in this way. This file computes the full symbol after a
change of coordinates for the second-order operators $`a(y) D_y^2` on $`\mathbb{R}`,
$`D_y = -i \partial_y`, of left symbol $`a(y) \eta^2`. By the chain rule, $`u = g \circ \kappa` has
$`u'' = \kappa'^2 (g'' \circ \kappa) + \kappa'' (g' \circ \kappa)`, so

$`\operatorname{Op}(a(y) \eta^2)\, g(\kappa(x)) = \operatorname{Op}(c_2(x) \xi^2 + c_1(x) i \xi)\, u(x)`,

with $`c_2 = (a \circ \kappa) / \kappa'^2` and $`c_1 = (a \circ \kappa) \kappa'' / \kappa'^3`
({forward}`TauCeti.quantizeSchwartzValue_mul_sq_comp_eq`). The term $`c_2 \xi^2` is the transformed
principal symbol; the first-order term $`c_1 i \xi` vanishes only where $`\kappa'' = 0` or
$`a \circ \kappa = 0`.

For $`y = e^x` and $`a(y) = y^2`, the principal symbol $`y^2 \eta^2` becomes
$`e^{2x} (\xi / e^x)^2 = \xi^2`, the symbol of $`D_x^2`. Quantizing $`y^2 \eta^2` in the coordinate
$`y` and reading the result in $`x` nevertheless gives
$`\operatorname{Op}(\xi^2 + i \xi) = -\partial_x^2 + \partial_x`
({forward}`TauCeti.quantizeSchwartzValue_sq_mul_sq_comp_exp`). This is the quantized form of the
acceptance check
{name (scope := "TauCeti.Examples.Analysis.Pseudodifferential.GlobalQuantization")}`TauCeti.GlobalQuantizationExample.neg_exp_sq_mul_deriv_deriv_eq`
in {module -checked}`TauCeti.Examples.Analysis.Pseudodifferential.GlobalQuantization`, which also
evaluates both operators on $`f(x) = x` and shows that the first-order difference $`i \xi` is not
smoothing.

## Main results

* {forward}`TauCeti.quantizeSchwartzValue_mul_sq_comp_eq`: the full symbol of $`a(y) D_y^2` in the
  coordinate $`x`, for $`y = \kappa(x)` with $`\kappa'(x) \ne 0`.
* {forward}`TauCeti.quantizeSchwartzValue_sq_mul_sq_comp_exp`: for $`y = e^x`, $`y^2 D_y^2` becomes
  $`\operatorname{Op}(\xi^2 + i \xi) = -\partial_x^2 + \partial_x`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8,
  (8.1)–(8.3) (the transformation of symbols under changes of coordinates).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  Theorem 18.1.17 (invariance of pseudodifferential operators under changes of coordinates).
-/

public section

noncomputable section

open Complex Filter
open scoped SchwartzMap Topology

namespace TauCeti

/-- *The full symbol of a second-order operator after a change of coordinates.* Let {lean}`κ` be a
function on $`\mathbb{R}`, $`C^2` near {lean}`x` with $`\kappa'(x) \ne 0`, and let
$`u = g \circ \kappa` near {lean}`x` for Schwartz functions {lean}`u` and {lean}`g`. Then the
operator $`a(y) D_y^2`, of left symbol $`a(y) \eta^2`, applied to {lean}`g` at {lean}`κ x`, is the
operator of left symbol $`c_2 \xi^2 + c_1 i \xi` applied to {lean}`u` at {lean}`x`, with
$`c_2 = a(\kappa x) / \kappa'(x)^2` and $`c_1 = a(\kappa x) \kappa''(x) / \kappa'(x)^3`. The first
term is the transformed principal symbol $`a(\kappa x) (\xi / \kappa'(x))^2`; the second is a
first-order correction. -/
theorem quantizeSchwartzValue_mul_sq_comp_eq (a : ℝ → ℂ) {κ : ℝ → ℝ} {g u : 𝓢(ℝ, ℂ)} {x : ℝ}
    (hu : (u : ℝ → ℂ) =ᶠ[𝓝 x] g ∘ κ) (hκ : ContDiffAt ℝ 2 κ x) (hx : deriv κ x ≠ 0) :
    quantizeSchwartzValue (fun p : ℝ × ℝ ↦ (a p.1 * (p.2 : ℂ) ^ 2) • (1 : ℂ →L[ℂ] ℂ)) g (κ x) =
      quantizeSchwartzValue (fun p : ℝ × ℝ ↦
        (a (κ p.1) / ((deriv κ p.1 : ℝ) : ℂ) ^ 2 * (p.2 : ℂ) ^ 2 +
          a (κ p.1) * ((deriv (deriv κ) p.1 : ℝ) : ℂ) / ((deriv κ p.1 : ℝ) : ℂ) ^ 3 * (I * p.2)) •
          (1 : ℂ →L[ℂ] ℂ)) u x := by
  rw [quantizeSchwartzValue_mul_sq, quantizeSchwartzValue_mul_sq_add_mul_I_mul
    (fun y ↦ a (κ y) / ((deriv κ y : ℝ) : ℂ) ^ 2)
    (fun y ↦ a (κ y) * ((deriv (deriv κ) y : ℝ) : ℂ) / ((deriv κ y : ℝ) : ℂ) ^ 3)]
  -- The chain rule for `u = g ∘ κ` near `x`, once and twice.
  have hu' : deriv u x = deriv κ x • deriv g (κ x) := by
    rw [hu.deriv_eq, deriv.scomp x g.differentiableAt (hκ.differentiableAt (by norm_num))]
  have hu'' : deriv (deriv u) x =
      deriv κ x ^ 2 • deriv (deriv g) (κ x) + deriv (deriv κ) x • deriv g (κ x) := by
    have h := iteratedDeriv_scomp_two (g.smooth 2).contDiffAt hκ
    simpa [iteratedDeriv_succ, ← hu.deriv.deriv_eq] using h
  rw [hu', hu'']
  simp only [Complex.real_smul, ofReal_pow]
  have hx' : ((deriv κ x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  field_simp
  ring

/-- *The coordinate change $`y = e^x`.* The operator $`y^2 D_y^2 = -y^2 \partial_y^2`, of left
symbol $`y^2 \eta^2`, read in the coordinate {lean}`x` with $`y = e^x`, is the operator
$`-\partial_x^2 + \partial_x` of left symbol $`\xi^2 + i \xi`, although its principal symbol
$`e^{2x} (\xi / e^x)^2 = \xi^2` is that of $`-\partial_x^2`. Here $`u = g \circ \exp` near
{lean}`x`. -/
theorem quantizeSchwartzValue_sq_mul_sq_comp_exp {g u : 𝓢(ℝ, ℂ)} {x : ℝ}
    (hu : (u : ℝ → ℂ) =ᶠ[𝓝 x] g ∘ Real.exp) :
    quantizeSchwartzValue (fun p : ℝ × ℝ ↦ ((p.1 : ℂ) ^ 2 * (p.2 : ℂ) ^ 2) • (1 : ℂ →L[ℂ] ℂ)) g
        (Real.exp x) =
      quantizeSchwartzValue (fun p : ℝ × ℝ ↦ ((p.2 : ℂ) ^ 2 + I * p.2) • (1 : ℂ →L[ℂ] ℂ)) u x := by
  rw [quantizeSchwartzValue_mul_sq_comp_eq (fun y ↦ (y : ℂ) ^ 2) hu Real.contDiff_exp.contDiffAt
    (by simp [Real.exp_ne_zero])]
  congr 1
  funext p
  have he : (Real.exp p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_ne_zero _)
  simp only [Real.deriv_exp]
  congr 1
  field_simp

end TauCeti
