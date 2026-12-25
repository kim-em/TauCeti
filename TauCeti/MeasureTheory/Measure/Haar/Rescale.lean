/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost-everywhere equalities under rescaling

For an additive Haar measure $`\mu` on a finite-dimensional real normed space, a rescaling
$`x \mapsto c \cdot x` with $`c \ne 0` is quasi-measure-preserving (Mathlib's
{name}`MeasureTheory.Measure.quasiMeasurePreserving_smul`), so it transports $`\mu`-almost
everywhere equalities. With the factor $`c` in front, $`x \mapsto c \cdot f (c \cdot x)` depends on
$`f` only up to $`\mu`-null sets for every $`c`, the zero scale included, where both sides vanish.
On the real line, with $`c = h^{-1}`, this is the bandwidth rescaling $`t \mapsto h^{-1} f(t / h)`
of a density $`f`; in dimension $`d > 1` the rescaling of a density by $`c` carries the factor
$`|c|^d` instead, which this file does not treat.

## Main results

* {forward}`MeasureTheory.Measure.smul_comp_smul_ae_eq`: if $`f =_{\mu\text{-a.e.}} g`, then
  $`(x \mapsto c \cdot f(c \cdot x)) =_{\mu\text{-a.e.}} (x \mapsto c \cdot g(c \cdot x))` for every
  real $`c`.
* {forward}`Filter.EventuallyEq.inv_mul_comp_div`: the real-line form for the rescaling
  $`t \mapsto h^{-1} f(t / h)` of a density by a bandwidth $`h`.
-/

public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Zero F] [SMulWithZero ℝ F]

/-- If {lean}`f` and {lean}`g` agree almost everywhere for an additive Haar measure {lean}`μ`, then
so do their rescalings $`x \mapsto c \cdot f (c \cdot x)` and $`x \mapsto c \cdot g (c \cdot x)`,
for every real {lean}`c`. For $`c = 0` both rescalings are zero. -/
theorem smul_comp_smul_ae_eq (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → F}
    (hfg : f =ᵐ[μ] g) (c : ℝ) : (fun x ↦ c • f (c • x)) =ᵐ[μ] fun x ↦ c • g (c • x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  filter_upwards [(quasiMeasurePreserving_smul μ hc).ae_eq_comp hfg] with x hx
  rw [Function.comp_apply, Function.comp_apply] at hx
  rw [hx]

end MeasureTheory.Measure

namespace Filter.EventuallyEq

/-- If two real functions agree Lebesgue-almost everywhere, so do their rescalings
$`t \mapsto h^{-1} f(t / h)`, for every real {lean}`h`. For $`h = 0` both rescalings are zero. -/
theorem inv_mul_comp_div {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (h : ℝ) :
    (fun t ↦ h⁻¹ * f (t / h)) =ᵐ[volume] fun t ↦ h⁻¹ * g (t / h) := by
  filter_upwards [volume.smul_comp_smul_ae_eq hfg h⁻¹] with t ht
  simpa only [smul_eq_mul, div_eq_inv_mul] using ht

end Filter.EventuallyEq
