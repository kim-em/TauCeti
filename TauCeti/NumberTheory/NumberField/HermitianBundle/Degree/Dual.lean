/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Tensor
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Dual
public import Mathlib.RingTheory.PicardGroup

import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.PicardGroup.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Arakelov degree of the dual of a hermitian line

Let $`(E, h)` be a hermitian line over the ring of integers $`\mathcal{O} K` of a number field: $`E`
an invertible $`\mathcal{O} K`-module. For nonzero sections $`s : E` and $`f : E^\vee` with
$`f s \ne 0`, the degrees computed with $`f` on the dual line and with $`s` on $`E` add up to zero
({forward}`TauCeti.HermitianMetric.sectionDegree_dual_add_sectionDegree`):

$`\deg(\overline{E}^\vee) = -\deg(\overline{E})`.

The section $`s` need not generate $`E`. The proof goes through the tensor product
$`E^\vee \otimes E`. On one side, the degree is additive on tensor products
({name}`TauCeti.HermitianMetric.sectionDegree_tmul`). On the other, the contraction
$`E^\vee \otimes E \simeq \mathcal{O} K`, $`f \otimes s \mapsto f s`, carries the lattice
$`\mathcal{O} K (f \otimes s)` to the ideal $`(f s)`, and the norms satisfy
$`\|f\|_{\sigma} \|s\|_{\sigma} = |\sigma(f s)|`
({name}`TauCeti.HermitianMetric.norm_dual_one_tmul_mul_norm`), the Cauchy–Schwarz equality in the
complex fibre of a line. So the degree of $`E^\vee \otimes E` computed with $`f \otimes s` is that
of the trivial line $`\overline{O}_K` computed with $`f s`, which is $`0` by the product formula.

## Main results

* {forward}`TauCeti.HermitianMetric.sectionDegree_dual_tmul_eq_zero`: the degree of
  $`E^\vee \otimes E` computed with $`f \otimes s` is $`0`.
* {forward}`TauCeti.HermitianMetric.sectionDegree_dual_add_sectionDegree`:
  $`\deg(\overline{E}^\vee) + \deg(\overline{E}) = 0`.
* {forward}`TauCeti.HermitianMetric.sectionDegree_dual_eq_neg`:
  $`\deg(\overline{E}^\vee) = -\deg(\overline{E})`.
* {forward}`TauCeti.HermitianMetric.lineDegree_dual`:
  $`\widehat{\deg}(\overline{E}^\vee) = -\widehat{\deg}(\overline{E})` for the section-free degree.

## References

* J.-B. Bost, _Périodes et isogénies des variétés abéliennes sur les corps de nombres_,
  Séminaire Bourbaki 795, Appendice A.3, p. 147.
* L. Szpiro, _Degrés, intersections, hauteurs_, Astérisque 127, §1.2, Corollaire, p. 14.
-/

public noncomputable section

open scoped TensorProduct
open NumberField NumberField.ComplexEmbedding

namespace TauCeti.HermitianMetric

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module (𝓞 K) E]
  (h : HermitianMetric K E)

/-- *The degree of $`E^\vee \otimes E` computed with $`f \otimes s` is zero*, for a hermitian line
{lean}`E` and {lean}`f s ≠ 0`. -/
theorem sectionDegree_dual_tmul_eq_zero [Module.Invertible (𝓞 K) E] {s : E}
    {f : Module.Dual (𝓞 K) E} (hfs : f s ≠ 0) : (h.dual.tmul h).sectionDegree (f ⊗ₜ s) = 0 := by
  have hE := Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] E)
  have hcard : Submodule.cardQuot (Submodule.span (𝓞 K) {f ⊗ₜ[𝓞 K] s}) =
      (Submodule.span (𝓞 K) {f s}).cardQuot := by
    rw [← Submodule.cardQuot_span_singleton_map_equiv (Module.Invertible.linearEquiv (𝓞 K) E),
      Module.Invertible.linearEquiv_tmul]
  have hnorm (σ : K →+* ℂ) :
      (h.dual.tmul h).norm σ (1 ⊗ₜ (f ⊗ₜ s)) = (trivial K).norm σ (1 ⊗ₜ f s) := by
    rw [norm_tmul_tmul, h.norm_dual_one_tmul_mul_norm σ hE s, norm_trivial_tmul]
  have key : (h.dual.tmul h).sectionDegree (f ⊗ₜ s) = (trivial K).sectionDegree (f s) := by
    simp only [sectionDegree_def, hcard, hnorm]
  rw [key]
  exact HermitianBundle.sectionDegree_trivial hfs

/-- *The degree of the dual of a hermitian line*: for nonzero sections $`s : E` and $`f : E^\vee`
with {lean}`f s ≠ 0`, $`\deg(\overline{E}^\vee) + \deg(\overline{E}) = 0`, computed with {lean}`f`
and {lean}`s`. -/
theorem sectionDegree_dual_add_sectionDegree [Module.Invertible (𝓞 K) E] {s : E}
    {f : Module.Dual (𝓞 K) E} (hfs : f s ≠ 0) :
    h.dual.sectionDegree f + h.sectionDegree s = 0 := by
  have hs : s ≠ 0 := ne_zero_of_map hfs
  have hf : f ≠ 0 := by
    rintro rfl
    exact hfs (LinearMap.zero_apply s)
  have : Finite (Module.Dual (𝓞 K) E ⧸ Submodule.span (𝓞 K) {f}) :=
    Module.finite_quotient_span_singleton_of_finrank_eq_one (F := K)
      (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] Module.Dual (𝓞 K) E)) hf
  rw [← h.dual.sectionDegree_tmul h hf hs, sectionDegree_dual_tmul_eq_zero h hfs]

/-- $`\deg(\overline{E}^\vee) = -\deg(\overline{E})` for a hermitian line, computed with {lean}`f`
and {lean}`s` with {lean}`f s ≠ 0`. -/
theorem sectionDegree_dual_eq_neg [Module.Invertible (𝓞 K) E] {s : E}
    {f : Module.Dual (𝓞 K) E} (hfs : f s ≠ 0) :
    h.dual.sectionDegree f = -h.sectionDegree s :=
  eq_neg_of_add_eq_zero_left (h.sectionDegree_dual_add_sectionDegree hfs)

/-- *The Arakelov degree of the dual line*:
$`\widehat{\deg}(\overline{E}^\vee) = -\widehat{\deg}(\overline{E})` for a hermitian line
{forward_lean}`Ē`. -/
@[simp]
theorem lineDegree_dual [Module.Invertible (𝓞 K) E] : h.dual.lineDegree = -h.lineDegree := by
  have := Module.Invertible.nontrivial (𝓞 K) E
  obtain ⟨s, hs⟩ := exists_ne (0 : E)
  obtain ⟨f, hfs⟩ := Module.Projective.exists_dual_ne_zero (𝓞 K) hs
  have hf : f ≠ 0 := by
    rintro rfl
    exact hfs (LinearMap.zero_apply s)
  rw [h.dual.lineDegree_eq_sectionDegree_of_invertible hf, h.sectionDegree_dual_eq_neg hfs,
    h.lineDegree_eq_sectionDegree_of_invertible hs]

end TauCeti.HermitianMetric
