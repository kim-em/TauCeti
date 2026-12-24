/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Frozen.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for row codes and frozen tilings

Write $`M_1`, $`M_2`, $`M_3` ({forward_lean (ns := TauCeti.Examples.LozengeFrozen)}`frozen 0`,
{forward_lean (ns := TauCeti.Examples.LozengeFrozen)}`frozen 1`,
{forward_lean (ns := TauCeti.Examples.LozengeFrozen)}`frozen 2`) for the tilings by a single type of
lozenge, and $`M_{\varepsilon}` for the row tiling of
$`\varepsilon : \mathbb{Z} \to \operatorname{Bool}`.

* {forward_lean (ns := TauCeti.Examples.LozengeFrozen)}`rowCode` sends $`M_1` to the constant
  {name}`true` and both $`M_2` and $`M_3` to the constant {name}`false`, so it is not injective on
  plane tilings; $`\Phi_2` contains $`M_3` but not $`M_2`
  ({forward (full := TauCeti.Examples.LozengeFrozen.rowCode_frozen_zero)}`rowCode_frozen_zero`,
  {forward (full := TauCeti.Examples.LozengeFrozen.rowCode_frozen_one)}`rowCode_frozen_one`,
  {forward (full := TauCeti.Examples.LozengeFrozen.rowCode_frozen_two)}`rowCode_frozen_two`,
  {forward (full := TauCeti.Examples.LozengeFrozen.frozen_two_mem_typeTwoFreeTilings)}`frozen_two_mem_typeTwoFreeTilings`,
  {forward (full := TauCeti.Examples.LozengeFrozen.frozen_one_notMem_typeTwoFreeTilings)}`frozen_one_notMem_typeTwoFreeTilings`,
  {forward (full := TauCeti.Examples.LozengeFrozen.not_injOn_rowCode)}`not_injOn_rowCode`).
* Shift direction: for $`\varepsilon = 1_{[0,\infty)}`,
  $`e_1 +_v M_{\varepsilon} = M_{1_{[1,\infty)}}`, whose code $`1_{[1,\infty)}` is
  $`\sigma \varepsilon = (x \mapsto \varepsilon (x - 1))`
  ({forward (full := TauCeti.Examples.LozengeFrozen.vadd_rowTiling_step)}`vadd_rowTiling_step`,
  {forward (full := TauCeti.Examples.LozengeFrozen.rowCode_vadd_rowTiling_step)}`rowCode_vadd_rowTiling_step`).
* The row tiling $`M_{\varepsilon}` with $`\varepsilon = 1_{[0,\infty)}` lies in $`\Phi_2` and its
  point mass is lozenge Gibbs, but it is not translation-invariant: Gibbs measures concentrated on
  $`\Phi_2` need not be invariant
  ({forward (full := TauCeti.Examples.LozengeFrozen.isLozengeGibbs_dirac_rowTiling_step)}`isLozengeGibbs_dirac_rowTiling_step`,
  {forward (full := TauCeti.Examples.LozengeFrozen.not_vaddInvariantMeasure_dirac_rowTiling_step)}`not_vaddInvariantMeasure_dirac_rowTiling_step`).
* $`2\delta_{M_3}` satisfies the cylinder identities and is carried by plane tilings, but it has
  mass $`2`, so it is not lozenge Gibbs: the probability clause is needed
  ({forward (full := TauCeti.Examples.LozengeFrozen.cylinder_two_smul_dirac_frozen)}`cylinder_two_smul_dirac_frozen`,
  {forward (full := TauCeti.Examples.LozengeFrozen.not_isLozengeGibbs_two_smul_dirac_frozen)}`not_isLozengeGibbs_two_smul_dirac_frozen`).
* The three frozen tilings are fixed by every translation, and their point masses are invariant
  lozenge Gibbs measures, since their completion sets are singletons
  ({name}`TauCeti.vadd_decide_k_eq`, {name}`TauCeti.dirac_decide_k_eq_mem_lozengeGibbsInvariant`);
  so is the average $`(\delta_{M_1} + \delta_{M_2} + \delta_{M_3}) / 3`
  ({forward (full := TauCeti.Examples.LozengeFrozen.frozenAverage_mem_lozengeGibbsInvariant)}`frozenAverage_mem_lozengeGibbsInvariant`),
  which is not ergodic: the invariant event $`\{M_1\}` has mass $`1/3`
  ({forward (full := TauCeti.Examples.LozengeFrozen.not_ergodicVAdd_frozenAverage)}`not_ergodicVAdd_frozenAverage`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.LozengeFrozen

/-- The frozen tiling by lozenges of the single type $`k + 1`: all edges of direction {lean}`k`. -/
abbrev frozen (k : Fin 3) (e : TriEdge) : Bool :=
  decide (e.k = k)

theorem isFrozenTiling_frozen (k : Fin 3) : IsFrozenTiling (frozen k) :=
  isFrozenTiling_decide_k_eq k

/-- {forward_lean}`rowCode M₁` is the constant {name}`true`. -/
theorem rowCode_frozen_zero : rowCode (frozen 0) = fun _ => true := by
  funext x
  simp [frozen]

/-- {forward_lean}`rowCode M₂` is the constant {name}`false`. -/
theorem rowCode_frozen_one : rowCode (frozen 1) = fun _ => false := by
  funext x
  simp [frozen]

/-- {forward_lean}`rowCode M₃` is the constant {name}`false`. -/
theorem rowCode_frozen_two : rowCode (frozen 2) = fun _ => false := by
  funext x
  simp [frozen]

theorem frozen_two_mem_typeTwoFreeTilings : frozen 2 ∈ typeTwoFreeTilings :=
  mem_typeTwoFreeTilings.2 ⟨(isFrozenTiling_frozen 2).isTiling,
    fun v => by simp [frozen]⟩

theorem frozen_one_notMem_typeTwoFreeTilings : frozen 1 ∉ typeTwoFreeTilings :=
  fun h => by simpa [frozen] using (mem_typeTwoFreeTilings.1 h).2 0

/-- The row code is not injective on plane tilings: $`M_2` and $`M_3` have the same code. -/
theorem not_injOn_rowCode :
    ¬ InjOn rowCode {ω : TriEdge → Bool | IsTiling univ {e | ω e = true}} := fun h => by
  have h12 := h (isFrozenTiling_frozen 1).isTiling (isFrozenTiling_frozen 2).isTiling
    (rowCode_frozen_one.trans rowCode_frozen_two.symm)
  simpa [frozen] using congrFun h12 ⟨0, 1⟩

/-- The step sequence $`1_{[0,\infty)}`. -/
def step : ℤ → Bool := fun x => decide (0 ≤ x)

/-- $`e_1 +_v M_{1_{[0,\infty)}} = M_{1_{[1,\infty)}}`. -/
theorem vadd_rowTiling_step :
    ((1, 0) : ℤ × ℤ) +ᵥ rowTiling step = rowTiling fun x => decide (1 ≤ x) := by
  rw [rowTiling_vadd_one_zero]
  congr 1
  funext x
  simp only [step, decide_eq_decide]
  omega

/-- The code of $`e_1 +_v M_{\varepsilon}` is
$`\sigma \varepsilon = (x \mapsto \varepsilon (x - 1))`, here $`1_{[1,\infty)}`; the opposite shift
$`x \mapsto \varepsilon (x + 1)` would give $`1_{[-1,\infty)}`. -/
theorem rowCode_vadd_rowTiling_step :
    (rowCode (((1, 0) : ℤ × ℤ) +ᵥ rowTiling step) = fun x => step (x - 1)) ∧
      ((fun x => step (x - 1)) = fun x => decide (1 ≤ x)) := by
  refine ⟨by rw [rowCode_vadd_mk_zero, rowCode_rowTiling], ?_⟩
  funext x
  simp only [step, decide_eq_decide]
  omega

/-- The point mass at $`M_{1_{[0,\infty)}}`, a member of $`\Phi_2`, is lozenge Gibbs. -/
theorem isLozengeGibbs_dirac_rowTiling_step : IsLozengeGibbs (Measure.dirac (rowTiling step)) :=
  (isFrozenTiling_of_mem_typeTwoFreeTilings
    (rowTiling_mem_typeTwoFreeTilings step)).isLozengeGibbs_dirac

/-- The point mass at $`M_{1_{[0,\infty)}}` is not translation-invariant: the edge $`((0, 0), 1)` is
in $`M_{\varepsilon}` but $`((-1, 0), 1)` is not. -/
theorem not_vaddInvariantMeasure_dirac_rowTiling_step :
    ¬ VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (Measure.dirac (rowTiling step)) := by
  intro h
  have hA : MeasurableSet {ω : TriEdge → Bool | ω ⟨0, 0⟩ = true} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have := h.measure_preimage_vadd ((1, 0) : ℤ × ℤ) hA
  rw [Measure.dirac_apply' _ (hA.preimage (measurable_const_vadd _)),
    Measure.dirac_apply' _ hA] at this
  simp [step] at this

/-- $`2\delta_{M_3}` satisfies the cylinder identities of {name}`IsLozengeGibbs`. -/
theorem cylinder_two_smul_dirac_frozen {F E : Finset TriEdge} {ω ω' : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hF : ∀ e ∉ F, ω e = ω' e)
    (hE : ∀ e ∈ F, ∀ (f : TriFace) (e' : TriEdge), e ∈ f.edges → e' ∈ f.edges → e' ∈ E) :
    ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) {η | ∀ e ∈ E, η e = ω e} =
      ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) {η | ∀ e ∈ E, η e = ω' e} := by
  refine measure_cylinder_eq_of_ae_isFrozenTiling ?_ hω hω' hF hE
  rw [Measure.ae_ennreal_smul_measure_eq two_ne_zero, ae_dirac_eq]
  exact isFrozenTiling_frozen 2

/-- $`2\delta_{M_3}` is carried by plane tilings but has mass $`2`, so it is not lozenge Gibbs. -/
theorem not_isLozengeGibbs_two_smul_dirac_frozen :
    ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) univ = 2 ∧
      ¬ IsLozengeGibbs ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) := by
  have huniv : ((2 : ℝ≥0∞) • Measure.dirac (frozen 2)) univ = 2 := by simp
  refine ⟨huniv, fun h => ?_⟩
  have := h.isProbabilityMeasure.measure_univ
  rw [huniv] at this
  norm_num at this

/-- The average of the three frozen point masses. -/
def frozenAverage : Measure (TriEdge → Bool) :=
  (3 : ℝ≥0∞)⁻¹ • (Measure.dirac (frozen 0) + Measure.dirac (frozen 1) + Measure.dirac (frozen 2))

theorem frozenAverage_def : frozenAverage = (3 : ℝ≥0∞)⁻¹ •
    (Measure.dirac (frozen 0) + Measure.dirac (frozen 1) + Measure.dirac (frozen 2)) :=
  (rfl)

/-- $`(\delta_{M_1} + \delta_{M_2} + \delta_{M_3}) / 3` is an invariant lozenge Gibbs measure. -/
theorem frozenAverage_mem_lozengeGibbsInvariant : frozenAverage ∈ lozengeGibbsInvariant := by
  have hprob : IsProbabilityMeasure frozenAverage := ⟨by
    simp only [frozenAverage, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  refine mem_lozengeGibbsInvariant_iff.2 ⟨isLozengeGibbs_of_ae_isFrozenTiling ?_, ?_⟩
  · rw [frozenAverage, Measure.ae_ennreal_smul_measure_eq (by simp), ae_add_measure_iff,
      ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq, ae_dirac_eq]
    exact ⟨⟨isFrozenTiling_frozen 0, isFrozenTiling_frozen 1⟩, isFrozenTiling_frozen 2⟩
  · unfold frozenAverage
    infer_instance

/-- $`(\delta_{M_1} + \delta_{M_2} + \delta_{M_3}) / 3` is not ergodic: the invariant event
$`\{M_1\}` has mass $`1/3`. -/
theorem not_ergodicVAdd_frozenAverage :
    ¬ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) frozenAverage := by
  intro h
  have hc := aeconst_of_forall_preimage_vadd_ae_eq (μ := frozenAverage) (ℤ × ℤ)
    (measurableSet_singleton (frozen 0)).nullMeasurableSet fun w => by
      rw [preimage_vadd_singleton_decide_k_eq w 0]
  have h01 : frozen 0 ≠ frozen 1 := decide_k_eq_injective.ne (by decide)
  rcases Filter.eventuallyEmptyOrUniv_iff.1 hc with h1 | h1
  · have := measure_mono_null (show ({frozen 1} : Set (TriEdge → Bool)) ⊆
      {x | ¬ x ∈ ({frozen 0} : Set (TriEdge → Bool))} by simpa using h01.symm) (ae_iff.1 h1)
    simp [frozenAverage] at this
  · have := ae_iff.1 h1
    simp only [mem_singleton_iff, not_not, ofPred_eq_eq_singleton] at this
    simp [frozenAverage] at this

end TauCeti.Examples.LozengeFrozen
