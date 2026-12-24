/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.NormSq
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for quasi-invariant measures

Worked examples of the densities $`\rho` of quasi-invariant measures,
$`\operatorname{map}(g \cdot {-})(\mu) = \operatorname{withDensity}(\mu, \rho(g))`.

* _Left Haar measure._ For a group acting on itself by left multiplication, a left Haar measure is
  quasi-invariant with density $`1`
  ({forward (full := TauCeti.QuasiInvariantChecks.isQuasiInvariantWith_one_of_isMulLeftInvariant)}`isQuasiInvariantWith_one_of_isMulLeftInvariant`).
* _Translation on $`\mathbb{R}`._ The measure $`e^x dx` on $`\mathbb{R}`, with $`\mathbb{R}` acting
  on itself by translation (written multiplicatively as {lean}`Multiplicative ℝ`), is
  quasi-invariant with the densities $`\rho(g, x) = e^{-g}`, constant in $`x`
  ({forward (full := TauCeti.QuasiInvariantChecks.isQuasiInvariantWith_withDensity_exp)}`isQuasiInvariantWith_withDensity_exp`),
  and the cocycle identity reads $`e^{-(g + h)} = e^{-g} e^{-h}`.
* _The upper half-plane._ For $`g = [[2, 3], [1, 2]] \in \operatorname{SL}(2, \mathbb{R})` and
  $`z = 0.4 + 1.3 i`, the density $`|a - c z|^{-4}` of the Lebesgue measure on $`\mathbb{H}` is
  $`|2 - z|^{-4} = 16/289 \approx 0.05536`
  ({forward (full := TauCeti.QuasiInvariantChecks.density_specialLinearGroup_example)}`density_specialLinearGroup_example`);
  the value $`|c z + d|^{-4} = |z + 2|^{-4} = 400/22201 \approx 0.01802`, the Jacobian factor of
  $`g` rather than of $`g^{-1}`, is a different number
  ({forward (full := TauCeti.QuasiInvariantChecks.density_specialLinearGroup_example_ne)}`density_specialLinearGroup_example_ne`).
-/

public section

open MeasureTheory Measure

open scoped ENNReal MatrixGroups

namespace TauCeti.QuasiInvariantChecks

/-- A left Haar measure of {lean}`G`, acting on itself by left multiplication, is quasi-invariant
with density $`1`. -/
theorem isQuasiInvariantWith_one_of_isMulLeftInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    μ.IsQuasiInvariantWith (1 : G → G → ℝ≥0∞) :=
  isQuasiInvariantWith_one

/-- The measure $`e^x dx` on $`\mathbb{R}`, with $`\mathbb{R}` acting on itself by translation, is
quasi-invariant with the constant densities $`\rho(g, x) = e^{-g}`. -/
theorem isQuasiInvariantWith_withDensity_exp :
    (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp x)).IsQuasiInvariantWith
      fun (g : Multiplicative ℝ) _ ↦ ENNReal.ofReal (Real.exp (-g.toAdd)) := by
  -- `g • x = g.toAdd + x` for `g : Multiplicative ℝ` acting on `ℝ`.
  have : MeasurableConstSMul (Multiplicative ℝ) ℝ :=
    ⟨fun g ↦ by simpa only [← toAdd_vadd, vadd_eq_add] using measurable_const_add g.toAdd⟩
  have : SMulInvariantMeasure (Multiplicative ℝ) ℝ volume :=
    ⟨fun g s _ ↦ by
      simpa only [← toAdd_vadd, vadd_eq_add] using measure_preimage_add volume g.toAdd s⟩
  refine (isQuasiInvariantWith_withDensity (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ ENNReal.ofReal_ne_top)).congr fun g ↦ ae_of_all _ fun x ↦ ?_
  · simp [Real.exp_pos]
  · dsimp only
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos x), ← Real.exp_sub, ← toAdd_vadd, vadd_eq_add,
      toAdd_inv]
    ring_nf

/-- The element $`[[2, 3], [1, 2]]` of $`\operatorname{SL}(2, \mathbb{R})`. -/
def g₀ : SL(2, ℝ) :=
  ⟨!![2, 3; 1, 2], by norm_num [Matrix.det_fin_two]⟩

/-- The point $`0.4 + 1.3 i` of the upper half-plane. -/
def z₀ : UpperHalfPlane :=
  ⟨⟨0.4, 1.3⟩, by norm_num⟩

/-- The density $`|a - c z|^{-4}` of the Lebesgue measure on $`\mathbb{H}` at
$`g_0 = [[2, 3], [1, 2]]` and $`z_0 = 0.4 + 1.3 i` is $`|2 - z_0|^{-4} = 16/289`. -/
theorem density_specialLinearGroup_example :
    (‖(g₀ 0 0 : ℂ) - g₀ 1 0 * z₀‖ₑ ^ 4)⁻¹ = ENNReal.ofReal (16 / 289) := by
  rw [Complex.eNorm_pow_four_eq_ofReal_normSq_sq]
  norm_num [g₀, z₀, Complex.normSq_apply, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_inv_of_pos]

/-- Negative control: the Jacobian factor $`|c z + d|^{-4}` of {name}`g₀` itself, instead of
$`g_0^{-1}`, is not the density at {name}`z₀`. -/
theorem density_specialLinearGroup_example_ne :
    (‖(g₀ 1 0 : ℂ) * z₀ + g₀ 1 1‖ₑ ^ 4)⁻¹ ≠ ENNReal.ofReal (16 / 289) := by
  rw [Complex.eNorm_pow_four_eq_ofReal_normSq_sq]
  norm_num [g₀, z₀, Complex.normSq_apply, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_inv_of_pos]

end TauCeti.QuasiInvariantChecks
