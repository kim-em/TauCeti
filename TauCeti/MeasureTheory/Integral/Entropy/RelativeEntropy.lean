/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import scripts.DocRoles

set_option doc.verso true

/-!
# Functional entropy as a relative entropy

Under a probability measure $`\mu`, the entropy
$`\operatorname{Ent}_\mu(g) = \int g \log g \, d\mu - m \log m`, $`m = \int g \, d\mu`, of an a.e.
nonnegative function $`g` with $`g` and $`g \log g` integrable is $`m` times the relative entropy of
the probability measure $`\nu = (g / m) \mu` with respect to $`\mu`. This is how statements about
the entropy functional, such as its subadditivity on product spaces, become statements about
relative entropies of marginals.

## Main results

* {forward}`MeasureTheory.Measure.entropy_eq_mul_toReal_klDiv`:
  $`\operatorname{Ent}_\mu(g) = m \cdot D(\nu \| \mu)` with $`\nu = (g / m) \mu`. For $`m = 0` both
  sides are $`0`.

## References

* S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, §4.6, p. 106.
-/

public section

open MeasureTheory InformationTheory Real

namespace MeasureTheory.Measure

/-- *Entropy is a relative entropy.* Under a probability measure {lean}`μ`, the entropy of an a.e.
nonnegative function {lean}`g` with {lean}`g` and $`g \log g` integrable is
$`m \cdot D(\nu \| \mu)`, where $`m = \int g \, d\mu` and $`\nu` is the measure with density
$`g / m` with respect to {lean}`μ`. For $`m = 0` both sides are $`0`. -/
theorem entropy_eq_mul_toReal_klDiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ)
    (hlog : Integrable (fun x ↦ g x * log (g x)) μ) :
    entropy μ g = (∫ x, g x ∂μ) *
      (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x / ∫ y, g y ∂μ)) μ).toReal := by
  rcases (integral_nonneg_of_ae hg).eq_or_lt with hm | hm
  · have hg0 : g =ᵐ[μ] fun _ ↦ 0 := (integral_eq_zero_iff_of_nonneg_ae hg hgi).mp hm.symm
    rw [← hm, zero_mul, entropy_congr_ae μ hg0, entropy_zero]
  set m := ∫ x, g x ∂μ
  have hmul : Integrable (fun x ↦ g x * log m) μ := hgi.mul_const (log m)
  have hlin : Integrable (fun x ↦ g x * log (g x) - g x * log m) μ := hlog.sub hmul
  have hlin' : Integrable (fun x ↦ g x * log (g x) - g x * log m - g x) μ := hlin.sub hgi
  rw [toReal_klDiv_withDensity_ofReal (hg.mono fun x hx ↦ div_nonneg hx hm.le) (hgi.div_const m),
    ← integral_const_mul]
  simp_rw [TauCeti.mul_klFun_div hm.ne']
  simp [integral_add, integral_sub, integral_mul_const, hmul, hlin, hlin', hlog, hgi, entropy_def]
  ring

end MeasureTheory.Measure
