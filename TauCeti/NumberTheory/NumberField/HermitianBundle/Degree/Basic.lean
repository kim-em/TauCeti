/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Arakelov.SectionDegree
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Basic
public import Mathlib.RingTheory.FractionalIdeal.Norm

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.FractionalIdeal.Basic
import TauCeti.RingTheory.FractionalIdeal.Norm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import scripts.DocRoles

set_option doc.verso true

/-!
# The Arakelov degree of a hermitian line

For a hermitian metric $`h` on an $`\mathcal{O} K`-module $`E` and a section $`s : E`, the
expression $`\deg(s) = \log \#(E / \mathcal{O} K \cdot s) - \sum_{\sigma} \log \|s\|_{\sigma}`,
summed over the complex embeddings $`\sigma`, is the Arakelov degree of the hermitian line $`(E, h)`
when $`E` has rank one and $`s \ne 0`. Summed over the infinite places it is
$`\log \#(E / \mathcal{O} K \cdot s) - \sum_{v} \operatorname{mult}(v) \log \|s\|_{v}`, the
multiplicity $`\operatorname{mult}(v)` counting the embeddings inducing $`v`. It is
{name}`TauCeti.sectionDegreeOfNorms` for the norms $`x \mapsto \|1 \otimes x\|_{\sigma}`.

## Main definitions

* {forward}`TauCeti.HermitianMetric.sectionDegree`: the degree computed with a section.

## Main statements

* {forward}`TauCeti.HermitianMetric.sectionDegree_eq_sum_infinitePlace`: the sum over infinite
  places.
* {forward}`TauCeti.HermitianMetric.sectionDegree_trivial_one`: $`\deg(\overline{O}_K) = 0`.
* {forward}`TauCeti.HermitianMetric.sectionDegree_rescale`:
  $`\deg(\overline{E}(c)) = \deg(\overline{E}) + [K : \mathbb{Q}]\, c`.
* {forward}`TauCeti.HermitianMetric.IsometryEquiv.sectionDegree_map`: isometric lines have equal
  degree.
* {forward}`TauCeti.HermitianMetric.sectionDegree_fractionalIdeal`:
  $`\deg(\mathfrak{a}, e^{-\lambda_v} |\cdot|_v) = -\log N(\mathfrak{a}) + \sum_{v} \operatorname{mult}(v) \lambda_v`.
* {forward}`TauCeti.HermitianMetric.sectionDegree_eq_sectionDegree`,
  {forward}`TauCeti.HermitianBundle.sectionDegree_eq_sectionDegree`: on a line, any two nonzero
  sections compute the same degree (the product formula).
* {forward}`TauCeti.HermitianMetric.sectionDegree_map_eq_add_log_cardQuot_range`: the lattice index
  term $`\deg(L') = \deg(L) + \log \#(L' / L)`.
* {forward}`TauCeti.HermitianBundle.sectionDegree_trivial`: every nonzero section of
  $`\overline{O}_K` has degree $`0`.

## References

* P. Deligne, _Preuves des conjectures de Tate et de Shafarevitch_, Séminaire Bourbaki 616,
  §1.1, pp. 25–26, and §2.1, p. 36.
* L. Szpiro, _Degrés, intersections, hauteurs_, Astérisque 127, §1.1–1.2, Corollaire, p. 14.
* J.-B. Bost, _Périodes et isogénies des variétés abéliennes sur les corps de nombres_,
  Séminaire Bourbaki 795, Appendice A.3, p. 147.
-/

public noncomputable section

open scoped TensorProduct nonZeroDivisors
open NumberField NumberField.ComplexEmbedding

namespace TauCeti.HermitianMetric

variable {K : Type*} [Field K] [NumberField K] {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E]
  [AddCommGroup F] [Module (𝓞 K) F] (h : HermitianMetric K E)

/-- The expression $`\log \#(E / \mathcal{O} K \cdot s) - \sum_{\sigma} \log \|s\|_{\sigma}`
attached to a section {lean}`s`, the sum running over all field embeddings $`\sigma` of type
{lean}`K →+* ℂ`. For a nonzero section of a hermitian line bundle this is its Arakelov degree. -/
def sectionDegree (s : E) : ℝ :=
  sectionDegreeOfNorms (fun σ x => h.norm σ (1 ⊗ₜ x)) s

/-- The degree computed with {lean}`s` is
$`\log \#(E / \mathcal{O} K \cdot s) - \sum_{\sigma} \log \|s\|_{\sigma}`. -/
theorem sectionDegree_def (s : E) : h.sectionDegree s =
    Real.log (Submodule.span (𝓞 K) {s}).cardQuot - ∑ σ : K →+* ℂ, Real.log (h.norm σ (1 ⊗ₜ s)) :=
  sectionDegreeOfNorms_def _ _

/-- The degree computed with {lean}`s`, summed over the infinite places with their multiplicities:
$`\log \#(E / \mathcal{O} K \cdot s) - \sum_{v} \operatorname{mult}(v) \log \|s\|_{v}`. -/
theorem sectionDegree_eq_sum_infinitePlace (s : E) : h.sectionDegree s =
    Real.log (Submodule.span (𝓞 K) {s}).cardQuot -
      ∑ v : InfinitePlace K, v.mult * Real.log (h.placeNorm v s) := by
  rw [sectionDegree_def]
  congr 1
  simp_rw [← h.placeNorm_mk]
  simpa only [nsmul_eq_mul] using
    InfinitePlace.sum_comp_mk (fun v ↦ Real.log (h.placeNorm v s))

/-- Rescaling the metric by $`e^{-c}` adds $`[K : \mathbb{Q}] c` to the degree computed with a
nonzero section of a flat module. -/
theorem sectionDegree_rescale [Module.Flat (𝓞 K) E] (c : ℝ) {s : E} (hs : s ≠ 0) :
    (h.rescale c).sectionDegree s = h.sectionDegree s + Module.finrank ℚ K * c := by
  simp only [sectionDegree, norm_rescale]
  exact sectionDegreeOfNorms_exp_neg_mul _ c fun σ =>
    (h.norm_pos (Codomain.one_tmul_ne_zero σ hs)).ne'

/-- Isometric bundles have the same degree: the degree computed with {lean}`e s` is the degree
computed with {lean}`s`. -/
@[simp]
theorem _root_.TauCeti.HermitianMetric.IsometryEquiv.sectionDegree_map {h' : HermitianMetric K F}
    (e : IsometryEquiv h h') (s : E) : h'.sectionDegree (e s) = h.sectionDegree s := by
  have hcard : (Submodule.span (𝓞 K) {e s}).cardQuot = (Submodule.span (𝓞 K) {s}).cardQuot :=
    Submodule.cardQuot_span_singleton_map_equiv e.toLinearEquiv s
  simp only [sectionDegree_def, hcard, e.norm_tmul_map]

/-- The degree of $`\overline{O}_K` computed with the section $`1` is zero. -/
@[simp]
theorem sectionDegree_trivial_one : (trivial K).sectionDegree 1 = 0 :=
  sectionDegreeOfNorms_eq_zero Ideal.span_singleton_one fun σ => by simp

/-- The degree of the hermitian line $`(\mathfrak{a}, e^{-\lambda_v} |\cdot|_v)` of a nonzero
fractional ideal, computed with any nonzero section, is
$`-\log N(\mathfrak{a}) + \sum_{v} \operatorname{mult}(v) \lambda_v`. -/
theorem sectionDegree_fractionalIdeal {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0)
    (w : InfinitePlace K → ℝ) {s : (I : Submodule (𝓞 K) K)} (hs : s ≠ 0) :
    (fractionalIdeal I hI w).sectionDegree s =
      -Real.log (FractionalIdeal.absNorm I) + ∑ v : InfinitePlace K, v.mult * w v := by
  have hs' : (s : K) ≠ 0 := fun h => hs (Subtype.ext h)
  have hN : (0 : ℝ) < |(Algebra.norm ℚ (s : K) : ℝ)| := by
    exact_mod_cast abs_pos.2 ((Algebra.norm_ne_zero_iff).2 hs')
  have hA : (0 : ℝ) < FractionalIdeal.absNorm I := by
    exact_mod_cast FractionalIdeal.absNorm_pos hI
  have hcard : ((Submodule.span (𝓞 K) {s}).cardQuot : ℝ) =
      |(Algebra.norm ℚ (s : K) : ℝ)| / FractionalIdeal.absNorm I := by
    have := congrArg (fun q : ℚ => (q : ℝ)) (cardQuot_span_singleton_fractionalIdeal hs)
    push_cast at this
    exact this
  have hprod : ∑ v : InfinitePlace K, v.mult * Real.log (v (s : K)) =
      Real.log |(Algebra.norm ℚ (s : K) : ℝ)| := by
    have h := InfinitePlace.prod_eq_abs_norm (s : K)
    push_cast at h
    rw [← h, Real.log_prod fun v _ => pow_ne_zero _ (v.pos_iff.2 hs').ne']
    simp only [Real.log_pow]
  have hlog v :
      Real.log ((fractionalIdeal I hI w).placeNorm v s) = -w v + Real.log (v (s : K)) := by
    rw [placeNorm_fractionalIdeal, Real.log_mul (Real.exp_pos _).ne' (v.pos_iff.2 hs').ne',
      Real.log_exp]
  rw [sectionDegree_eq_sum_infinitePlace, hcard, Real.log_div hN.ne' hA.ne', ← hprod]
  simp only [hlog, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

omit [NumberField K] in
/-- An integer {lean}`a` of {lean}`K` scales the norm at {lean}`σ` by $`|\sigma(a)|`:
$`\|a \cdot x\|_{\sigma} = |\sigma(a)| \|x\|_{\sigma}`. -/
theorem norm_one_tmul_smul (σ : K →+* ℂ) (a : 𝓞 K) (x : E) :
    h.norm σ (1 ⊗ₜ (a • x)) = ‖σ (algebraMap (𝓞 K) K a)‖ * h.norm σ (1 ⊗ₜ x) := by
  rw [Codomain.tmul_smul, norm_smul]

/-- *Independence of the multiple.* On a line, the degree computed with $`a \cdot s` equals the one
computed with {lean}`s`, for every nonzero integer {lean}`a` of {lean}`K`. -/
theorem sectionDegree_smul [Module.Finite (𝓞 K) E] [Module.Flat (𝓞 K) E]
    (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {a : 𝓞 K} (ha : a ≠ 0) (s : E) :
    h.sectionDegree (a • s) = h.sectionDegree s := by
  obtain rfl | hs := eq_or_ne s 0
  · rw [smul_zero]
  unfold sectionDegree
  exact sectionDegreeOfNorms_smul hE (h.norm_one_tmul_smul) hs
    (fun σ ↦ (h.norm_pos (Codomain.one_tmul_ne_zero σ hs)).ne') ha

/-- *Independence of the section.* On a line, any two nonzero sections compute the same degree
$`\log \#(E / \mathcal{O} K \cdot s) - \sum_{\sigma} \log \|s\|_{\sigma}`. This is the product
formula; it makes the expression an invariant of the hermitian line, its Arakelov degree. -/
theorem sectionDegree_eq_sectionDegree [Module.Finite (𝓞 K) E] [Module.Flat (𝓞 K) E]
    (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {s t : E} (hs : s ≠ 0) (ht : t ≠ 0) :
    h.sectionDegree s = h.sectionDegree t := by
  unfold sectionDegree
  exact sectionDegreeOfNorms_eq_of_finrank_eq_one hE (h.norm_one_tmul_smul)
    (fun σ _ hx ↦ (h.norm_pos (Codomain.one_tmul_ne_zero σ hx)).ne') hs ht

/-- *Lattice index term.* Let $`f : E \to F` be an injective {lean}`𝓞 K`-linear map preserving the
norms, so that {lean}`E` is a sublattice of {lean}`F` with the same metrics. For a section {lean}`s`
of {lean}`E` generating a sublattice of finite index, and $`F / f(E)` finite, the degree of
{lean}`F` computed with {lean}`f s` is the degree of {lean}`E` computed with {lean}`s` plus
$`\log \#(F / f(E))`.
-/
theorem sectionDegree_map_eq_add_log_cardQuot_range {g : HermitianMetric K F}
    (f : E →ₗ[𝓞 K] F) (hf : Function.Injective f)
    (hnorm : ∀ σ x, g.norm σ (1 ⊗ₜ f x) = h.norm σ (1 ⊗ₜ x)) (s : E)
    [Finite (E ⧸ Submodule.span (𝓞 K) {s})] [Finite (F ⧸ LinearMap.range f)] :
    g.sectionDegree (f s) = h.sectionDegree s + Real.log (LinearMap.range f).cardQuot := by
  unfold sectionDegree
  exact sectionDegreeOfNorms_map_eq_add_log_cardQuot_range f hf hnorm s

end TauCeti.HermitianMetric

namespace TauCeti.HermitianBundle

variable {K : Type*} [Field K] [NumberField K]

/-- *Independence of the section* for a hermitian line bundle: if {lean}`Ē` has rank one, any two
nonzero sections compute the same degree. -/
theorem sectionDegree_eq_sectionDegree (Ē : HermitianBundle K) (hĒ : Ē.rank = 1) {s t : Ē}
    (hs : s ≠ 0) (ht : t ≠ 0) : Ē.metric.sectionDegree s = Ē.metric.sectionDegree t :=
  Ē.metric.sectionDegree_eq_sectionDegree (Ē.rank_eq_finrank_tensorProduct ▸ hĒ) hs ht

/-- Every nonzero section of $`\overline{O}_K` has degree $`0`. -/
theorem sectionDegree_trivial {s : 𝓞 K} (hs : s ≠ 0) : (trivial K).metric.sectionDegree s = 0 :=
  ((trivial K).sectionDegree_eq_sectionDegree (rank_trivial K) (t := (1 : 𝓞 K)) hs
    (one_ne_zero (α := 𝓞 K))).trans
    (HermitianMetric.sectionDegree_trivial_one)

end TauCeti.HermitianBundle
