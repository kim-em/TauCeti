/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
public import Mathlib.Analysis.InnerProductSpace.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# The scalar weak Leibniz rule in gradient form

For real-valued functions $`f` and $`g` on an inner product space whose weak derivatives are given
by weak gradients $`a` and $`b`, that is $`Df = \langle a, \cdot \rangle` and
$`Dg = \langle b, \cdot \rangle`, the product $`f g` has weak gradient

$`\nabla(f g) = f b + g a`

under the Hölder integrability hypotheses of {name}`TauCeti.HasWeakFDerivOn.bilin_of_memLp` on
compact subsets of the domain ({forward}`TauCeti.HasWeakFDerivOn.mul_innerSL_of_memLp`). This is the
bilinear rule for multiplication $`\mathbb{R} \times \mathbb{R} \to \mathbb{R}`, rewritten from
derivatives to gradients.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.2.3 (weak product rules).
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- *The scalar weak Leibniz rule in gradient form.* If {lean}`f` and {lean}`g` have weak gradients
{lean}`a` and {lean}`b` on {lean}`Ω`, and {lean}`f`, {lean}`a`, {lean}`g`, {lean}`b` lie in $`L^p`,
$`L^{p'}`, $`L^q`, $`L^{q'}` on compact subsets of {lean}`Ω` for Hölder-compatible finite exponents,
then $`f g` has weak gradient {lean}`f • b + g • a` on {lean}`Ω`. -/
theorem HasWeakFDerivOn.mul_innerSL_of_memLp {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [Fact (1 ≤ q)] [Fact (1 ≤ q')] (hp : p ≠ ⊤) (hp' : p' ≠ ⊤) (hq : q ≠ ⊤) (hq' : q' ≠ ⊤)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp'q : p'⁻¹ + q⁻¹ ≤ 1) (hpq' : p⁻¹ + q'⁻¹ ≤ 1)
    {f g : E → ℝ} {a b : E → E}
    (hf : HasWeakFDerivOn μ Ω f fun x ↦ innerSL ℝ (a x))
    (hg : HasWeakFDerivOn μ Ω g fun x ↦ innerSL ℝ (b x))
    (hfp : ∀ K, IsCompact K → K ⊆ Ω → MemLp f p (μ.restrict K))
    (hap : ∀ K, IsCompact K → K ⊆ Ω → MemLp a p' (μ.restrict K))
    (hgq : ∀ K, IsCompact K → K ⊆ Ω → MemLp g q (μ.restrict K))
    (hbq : ∀ K, IsCompact K → K ⊆ Ω → MemLp b q' (μ.restrict K)) :
    HasWeakFDerivOn μ Ω (fun x ↦ f x * g x) fun x ↦ innerSL ℝ (f x • b x + g x • a x) := by
  have h := hf.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) hp hp' hq hq' hpq hp'q hpq' hg hfp
    (fun K hK hKΩ ↦ (innerSL ℝ).comp_memLp' (hap K hK hKΩ)) hgq
    (fun K hK hKΩ ↦ (innerSL ℝ).comp_memLp' (hbq K hK hKΩ))
  simp only [ContinuousLinearMap.mul_apply'] at h
  refine h.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
  ext y
  simp
  ring

end TauCeti
