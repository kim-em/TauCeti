/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Count
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathcal{l}^p` and $`L^p` of the counting measure on an arbitrary index type

Let $`\alpha` carry the counting measure. On a countable $`\alpha` with measurable singletons, a
function $`f : \alpha \to E` lies in Mathlib's sequence space $`\mathcal{l}^p` exactly when it lies
in the Bochner space $`L^p(\operatorname{count}; E)`. Without countability this can fail at the
infinity endpoint: the Bochner space only contains strongly measurable functions, and a function on
a discrete measurable space is strongly measurable exactly when its range is separable, which
bounded families over an uncountable index type need not be.

For an a.e. strongly measurable $`f`, membership in $`L^p(\operatorname{count}; E)` is membership in
$`\mathcal{l}^p`, whatever the σ-algebra
({forward}`MeasureTheory.AEStronglyMeasurable.memLp_count_iff`). On a discrete measurable space, a
function therefore lies in $`L^p(\operatorname{count}; E)` exactly when it lies in $`\mathcal{l}^p`
and has separable range ({forward}`MeasureTheory.memLp_count_iff`). For finite $`p` a sequence in
$`\mathcal{l}^p` vanishes outside a countable set, so it is strongly measurable as soon as
singletons are measurable, and the two spaces have the same members
({forward}`MeasureTheory.memLp_count_iff_memℓp`). For $`p = \infty` and uncountable $`\alpha` they
can differ, whatever the σ-algebra: for the codomain $`E = \ell^{\infty}(\alpha; F)`, the coordinate
vectors $`i \mapsto` {name}`lp.single`$`(\infty, i, x)`, for a fixed $`x \ne 0`, have norm $`\|x\|`
and are pairwise at distance at least $`\|x\|`, so they form a bounded family whose range is not
separable ({forward}`MeasureTheory.exists_memℓp_infty_not_memLp_count`).

## Main results

* {forward}`MeasureTheory.AEStronglyMeasurable.memLp_count_iff`:
  $`\operatorname{MemLp}(f, p, \operatorname{count}) \iff \operatorname{Mem\ell p}(f, p)` for an
  a.e. strongly measurable $`f`.
* {forward}`MeasureTheory.memLp_count_iff`:
  $`\operatorname{MemLp}(f, p, \operatorname{count}) \iff \operatorname{Mem\ell p}(f, p) \land \operatorname{IsSeparable}(\operatorname{range}(f))`
  on a discrete measurable space.
* {forward}`MeasureTheory.memLp_count_iff_memℓp`:
  $`\operatorname{MemLp}(f, p, \operatorname{count}) \iff \operatorname{Mem\ell p}(f, p)` for
  $`p < \infty` on a type with measurable singletons ({name}`MeasurableSingletonClass` $`\alpha`).
* {forward}`MeasureTheory.exists_memℓp_infty_not_memLp_count`: over an uncountable index type
  $`\alpha` and for a nontrivial normed group $`F`, the sequence space $`\mathcal{l}^{\infty}` with
  values in $`\ell^{\infty}(\alpha; F)` contains a function that is not in Bochner $`L^{\infty}` of
  the counting measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, _Analysis in Banach Spaces_, Vol. I, Springer,
  2016, Section 1.1 (strong measurability and separable range) and the discussion of atomic
  measure spaces preceding Proposition 1.3.3.
-/

public section

open Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p : ℝ≥0∞} {f : α → E}

/-- An a.e. strongly measurable function lies in $`L^p` of the counting measure exactly when it lies
in $`\mathcal{l}^p`, for every exponent {lean}`p` and with no assumption on the σ-algebra: strong
measurability makes the support and the functions $`\|f(\cdot)\|_e^p` measurable, which is all the
comparison uses. -/
theorem AEStronglyMeasurable.memLp_count_iff
    (hf : AEStronglyMeasurable f Measure.count) : MemLp f p Measure.count ↔ Memℓp f p := by
  have hf' := aestronglyMeasurable_count_iff.1 hf
  rcases eq_or_ne p 0 with rfl | hp
  · rw [memLp_exponent_zero hf, Measure.count_apply_lt_top' hf'.measurableSet_support,
      memℓp_zero_iff, Function.support]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [memℓp_infty_iff, memLp_exponent_top hf, eLpNormEssSup_count, ← ofReal_norm,
      ← coe_nnNorm, ENNReal.ofReal_coe_nnreal, ENNReal.iSup_coe_lt_top, ← NNReal.bddAbove_coe,
      ← range_comp']
  have hr := ENNReal.toReal_pos hp hp_top
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp hp_top hf,
    lintegral_count' (hf'.eNorm.pow_const _), memℓp_gen_iff hr]
  simp only [eNorm_eq_nnNorm, ← ENNReal.coe_rpow_of_nonneg _ hr.le, lt_top_iff_ne_top,
    ENNReal.tsum_coe_ne_top_iff_summable_coe, NNReal.coe_rpow, coe_nnNorm]

/-- On a discrete measurable space, a function lies in $`L^p` of the counting measure exactly when
it lies in $`\mathcal{l}^p` and has separable range. For finite {lean}`p` the second condition
follows from the first ({forward}`MeasureTheory.memLp_count_iff_memℓp`); for $`p = \infty` it can
fail ({forward}`MeasureTheory.exists_memℓp_infty_not_memLp_count`). -/
theorem memLp_count_iff [DiscreteMeasurableSpace α] :
    MemLp f p Measure.count ↔ Memℓp f p ∧ IsSeparable (range f) := by
  refine ⟨fun h ↦ ?_, fun ⟨hℓ, hsep⟩ ↦ ?_⟩
  · have hf := h.aestronglyMeasurable
    exact ⟨hf.memLp_count_iff.1 h, aestronglyMeasurable_count_iff_isSeparable_range.1 hf⟩
  · exact (aestronglyMeasurable_count_iff_isSeparable_range.2 hsep).memLp_count_iff.2 hℓ

/-- On a type with measurable singletons, for finite {lean}`p`, a function lies in $`L^p` of the
counting measure exactly when it lies in $`\mathcal{l}^p`, with no countability assumption on the
index type: a sequence in $`\mathcal{l}^p` vanishes outside a countable set, so it is measurable and
has separable range. -/
theorem memLp_count_iff_memℓp [MeasurableSingletonClass α] (hp : p ≠ ∞) :
    MemLp f p Measure.count ↔ Memℓp f p := by
  refine ⟨fun h ↦ h.aestronglyMeasurable.memLp_count_iff.1 h, fun hℓ ↦ ?_⟩
  have hs : (Function.support f).Countable := hℓ.countable_dsupport hp
  borelize E
  refine (StronglyMeasurable.aestronglyMeasurable ?_).memLp_count_iff.2 hℓ
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨?_, ?_⟩
  · exact measurable_const.measurable_of_countable_ne (hs.mono fun _ h ↦ Ne.symm h)
  · exact ((hs.image f).insert 0).isSeparable.mono (Function.range_subset_insert_image_support f)

/-- *The sequence-space infinity endpoint is not Bochner $`L^{\infty}`.* Over an uncountable index
type {lean}`α`, with any σ-algebra, and for any nonzero normed group {lean}`F`, there is a bounded
function $`f : \alpha \to \ell^{\infty}(\alpha; F)` that is not in $`L^{\infty}` of the counting
measure. One can take $`f(i)` equal to {name}`lp.single`$`(\infty, i, x)` for any $`x \ne 0`: these
vectors have norm $`\|x\|` and are pairwise at distance at least $`\|x\|`, so the range of $`f` is
not separable. -/
theorem exists_memℓp_infty_not_memLp_count [Uncountable α]
    (F : Type*) [NormedAddCommGroup F] [Nontrivial F] :
    ∃ f : α → lp (fun _ : α ↦ F) ∞, Memℓp f ∞ ∧ ¬ MemLp f ∞ Measure.count := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  set f : α → lp (fun _ : α ↦ F) ∞ := fun i ↦ lp.single ∞ i x
  have hnorm (i : α) : ‖f i‖ = ‖x‖ := lp.norm_single (E := fun _ : α ↦ F) ENNReal.zero_lt_top i x
  have hdist {i j : α} (hij : i ≠ j) : ‖x‖ ≤ dist (f i) (f j) := by
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (f i - f j) i
    rwa [FunLike.coe_sub, Pi.sub_apply, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : α ↦ F) ∞ j x hij, sub_zero, ← dist_eq_norm] at h
  refine ⟨f, memℓp_infty_iff.2 ⟨‖x‖, ?_⟩, fun h ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hnorm i).le
  have hsep : IsSeparable (range f) :=
    (aestronglyMeasurable_count_iff.1 h.aestronglyMeasurable).isSeparable_range
  -- For the discrete topology on `α`, the `‖x‖`-separated map `f` is an embedding, so separability
  -- of its range makes `α` separable, hence countable.
  let : TopologicalSpace α := ⊥
  have := discreteTopology_bot α
  have he := Metric.isClosedEmbedding_of_pairwise_le_dist (f := f) (norm_pos_iff.2 hx)
    fun _ _ hij ↦ hdist hij
  have := he.isEmbedding.isSeparable_preimage hsep
  rw [preimage_range, isSeparable_univ_iff, separableSpace_iff_countable] at this
  exact not_countable (α := α) this

end MeasureTheory
