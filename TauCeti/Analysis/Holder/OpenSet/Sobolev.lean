/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.Classical
import scripts.DocRoles

set_option doc.verso true

/-!
# $`C^{k,\alpha}` functions are $`W^{k,\infty}` functions

Let $`\Omega` be an open subset of a finite-dimensional real inner product space $`E`. A function
$`g` that agrees on $`\Omega` with an element $`f` of the Hölder space $`C^{k,\alpha}(\Omega, F)` of
{name}`TauCeti.CkHolderSpaceOn` is $`C^k` on $`\Omega`, with derivatives through order $`k` bounded
on $`\Omega` by the supremum norms of the derivative fields of $`f`. So for every continuous linear
functional $`\mathcal{l}` on $`F`, the scalar function $`\mathcal{l} \circ g` represents an element
of $`W^{k,\infty}(\Omega)` ({forward}`TauCeti.Wkp.exists_value_ae_eq_of_ckHolderSpaceOn`), of norm
at most $`\|\mathcal{l}\| \|f\|` ({forward}`TauCeti.Wkp.norm_le_of_value_ae_eq_ckHolderSpaceOn`),
since the $`W^{k,\infty}` norm is at most the sum of the essential suprema of these derivatives and
the $`C^{k,\alpha}` norm is at least the sum of their suprema. No regularity of $`\Omega` is needed.
This is the inclusion $`C^k_B(\Omega) \subseteq W^{k,\infty}(\Omega)` of bounded $`C^k` functions,
through which embeddings into $`C^k` spaces become embeddings into $`W^{k,\infty}`.

## Main results

* {forward}`TauCeti.Wkp.exists_value_ae_eq_of_ckHolderSpaceOn`: components of $`C^{k,\alpha}`
  functions are $`W^{k,\infty}` functions.
* {forward}`TauCeti.Wkp.norm_le_of_value_ae_eq_ckHolderSpaceOn`: their $`W^{k,\infty}` norms are
  controlled by the $`C^{k,\alpha}` norm.

## References

* R. A. Adams and J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Academic Press (2003), §1.29
  (the spaces $`C^m_B(\Omega)`) and Theorem 4.12 (embeddings into $`W^{j,\infty}`).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0}

namespace Wkp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function $`\mathcal{l} \circ g` is $`C^k` on {lean}`Ω`. -/
private theorem contDiffOn_clm_comp (f : CkHolderSpaceOn k α Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x = f x) (ℓ : F →L[ℝ] ℝ) : ContDiffOn ℝ k (fun y ↦ ℓ (g y)) Ω :=
  ℓ.contDiff.comp_contDiffOn (f.contDiffOn hg)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of order $`i \le k` of $`\mathcal{l} \circ g` is bounded on {lean}`Ω` by
$`\|\mathcal{l}\|` times the supremum norm of the derivative field of order {lean}`i` of {lean}`f`.
-/
private theorem norm_iteratedFDeriv_clm_comp_le (f : CkHolderSpaceOn k α Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x = f x) (ℓ : F →L[ℝ] ℝ) (i : Fin (k + 1)) {y : E} (hy : y ∈ Ω) :
    ‖iteratedFDeriv ℝ i (fun y ↦ ℓ (g y)) y‖ ≤ ‖ℓ‖ * ‖f.iteratedFDeriv i‖ := by
  -- `ContinuousLinearMap.iteratedFDeriv_comp_left` is stated for the composition `ℓ ∘ g`.
  rw [show (fun y ↦ ℓ (g y)) = ℓ ∘ g from rfl,
    ℓ.iteratedFDeriv_comp_left ((f.contDiffOn hg).contDiffAt (Ω.isOpen.mem_nhds hy))
      (by exact_mod_cast Nat.lt_succ_iff.1 i.isLt),
    f.iteratedFDeriv_eq hg i ⟨y, hy⟩]
  exact (ℓ.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left ((f.iteratedFDeriv i).norm_coe_le_norm _) (norm_nonneg ℓ))

omit [μ.IsAddHaarMeasure] in
/-- The derivatives through order {lean}`k` of $`\mathcal{l} \circ g` are essentially bounded on
{lean}`Ω`. -/
private theorem memLp_iteratedFDeriv_clm_comp (f : CkHolderSpaceOn k α Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x = f x) (ℓ : F →L[ℝ] ℝ) (i : Fin (k + 1)) :
    MemLp (iteratedFDeriv ℝ i fun y ↦ ℓ (g y)) ∞ (μ.restrict Ω) ∧
      lpNorm (iteratedFDeriv ℝ i fun y ↦ ℓ (g y)) ∞ (μ.restrict Ω) ≤
        ‖ℓ‖ * ‖f.iteratedFDeriv i‖ := by
  have hae : ∀ᵐ y ∂μ.restrict Ω,
      ‖iteratedFDeriv ℝ i (fun y ↦ ℓ (g y)) y‖ ≤ ‖ℓ‖ * ‖f.iteratedFDeriv i‖ :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦
      norm_iteratedFDeriv_clm_comp_le f hg ℓ i hy
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i fun y ↦ ℓ (g y)) (μ.restrict Ω) :=
    (ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_clm_comp f hg ℓ) Ω.isOpen
      (by exact_mod_cast Nat.lt_succ_iff.1 i.isLt)).aestronglyMeasurable Ω.isOpen.measurableSet
  refine ⟨memLp_top_of_bound hmeas _ hae, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hmeas]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound hae)

/-- *$`C^{k,\alpha}` functions are $`W^{k,\infty}` functions.* If {lean}`g` agrees on the open set
{lean}`Ω` with an element of $`C^{k,\alpha}(\Omega, F)`, then for every continuous linear functional
{lean}`ℓ` on {lean}`F` the function $`\mathcal{l} \circ g` represents an element of
$`W^{k,\infty}(\Omega)`. -/
theorem exists_value_ae_eq_of_ckHolderSpaceOn (f : CkHolderSpaceOn k α Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x = f x) (ℓ : F →L[ℝ] ℝ) :
    ∃ u : Wkp μ Ω ∞ k, (value k u : E → ℝ) =ᵐ[μ.restrict Ω] fun y ↦ ℓ (g y) :=
  exists_value_ae_eq_of_contDiffOn k (contDiffOn_clm_comp f hg ℓ) fun i hi ↦
    (memLp_iteratedFDeriv_clm_comp f hg ℓ ⟨i, Nat.lt_succ_of_le hi⟩).1

/-- *The $`W^{k,\infty}` norm of a $`C^{k,\alpha}` function.* If {lean}`g` agrees on the open set
{lean}`Ω` with an element {lean}`f` of $`C^{k,\alpha}(\Omega, F)` and {lean}`ℓ` is a continuous
linear functional on {lean}`F`, then every element of $`W^{k,\infty}(\Omega)` represented by
$`\mathcal{l} \circ g` has norm at most $`\|\mathcal{l}\| \|f\|`. -/
theorem norm_le_of_value_ae_eq_ckHolderSpaceOn (f : CkHolderSpaceOn k α Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x = f x) (ℓ : F →L[ℝ] ℝ) {u : Wkp μ Ω ∞ k}
    (hu : (value k u : E → ℝ) =ᵐ[μ.restrict Ω] fun y ↦ ℓ (g y)) : ‖u‖ ≤ ‖ℓ‖ * ‖f‖ := by
  refine (norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k u (contDiffOn_clm_comp f hg ℓ)
    hu).trans ?_
  rw [Finset.sum_range fun i ↦ lpNorm (iteratedFDeriv ℝ i fun y ↦ ℓ (g y)) ∞ (μ.restrict Ω)]
  calc ∑ i : Fin (k + 1), lpNorm (iteratedFDeriv ℝ i fun y ↦ ℓ (g y)) ∞ (μ.restrict Ω)
      ≤ ∑ i : Fin (k + 1), ‖ℓ‖ * ‖f.iteratedFDeriv i‖ :=
        Finset.sum_le_sum fun i _ ↦ (memLp_iteratedFDeriv_clm_comp f hg ℓ i).2
    _ ≤ ‖ℓ‖ * ‖f‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left f.sum_norm_iteratedFDeriv_le (norm_nonneg ℓ)

end Wkp

end TauCeti
