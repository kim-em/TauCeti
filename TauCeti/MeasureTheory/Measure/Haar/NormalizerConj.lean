/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Instances.NNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugations preserving the Haar measure of a closed subgroup

Let $`U` be a closed locally compact subgroup of a topological group $`G` and $`\mu` a regular Haar
measure on $`U`. Conjugation $`u \mapsto t u t^{-1}` by an element $`t` of the normaliser of $`U` is
a continuous automorphism of $`U` ({name}`Subgroup.normalizerConj`), so it scales $`\mu` by a
positive factor $`\chi(t)` ({name}`MeasureTheory.mulEquivHaarChar`), and $`t \mapsto \chi(t)` is
multiplicative on the normaliser
({forward}`MeasureTheory.Measure.mulEquivHaarChar_normalizerConj_mul`).

Let $`T` be a subgroup of the normaliser and $`S \subseteq G` a compact set, and suppose that every
$`t \in T` is conjugate, by an element of the normaliser, into $`S`. As $`\chi` takes values in a
commutative group, $`\chi(t) = \chi(d^{-1} t d)`, and the factors $`\chi(s)` for $`s \in S` are
bounded, since conjugation by $`s \in S` maps a compact neighbourhood of $`1` in $`U` into one fixed
compact set. A bounded subgroup of the positive reals is trivial, so $`\chi = 1` on $`T`:
conjugation by every $`t \in T` preserves $`\mu`
({forward}`MeasureTheory.Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem`). For
$`T = U` this says that $`\mu` is right invariant
({forward}`MeasureTheory.Measure.isMulRightInvariant_of_forall_exists_conj_mem`).

Typical applications are to unipotent groups, which are conjugated into a compact set by
dilations, and to compact groups normalising $`U`.

## Main results

* {forward}`MeasureTheory.Measure.measure_preimage_mul_normalizerConj` computes the measure of a
  preimage under a conjugation followed by a left translation.

* {forward}`MeasureTheory.Measure.mulEquivHaarChar_normalizerConj_mul`: the factor of a conjugation
  is multiplicative in the conjugating element.
* {forward}`MeasureTheory.Measure.exists_forall_mulEquivHaarChar_normalizerConj_le`: the factors by
  which conjugations by the elements of a compact set scale Haar measures of $`U` are bounded.
* {forward}`MeasureTheory.Measure.measurePreserving_normalizerConj_of_forall_exists_conj_mem`:
  conjugation by the elements of $`T` preserves every regular Haar measure of $`U`.
* {forward}`MeasureTheory.Measure.isMulRightInvariant_of_forall_exists_conj_mem`: if every element
  of $`U` is conjugate into a compact set by an element of the normaliser, every regular Haar
  measure of $`U` is right invariant.

## References

* The argument is adapted from the Lean project grh-lean, in the community repository
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean) at revision [bc0e48a9c6][riemannhypothesis-bc0e48a], file
  [src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean][UnipotentHaarMeasure], declarations the
  source's lemma giving a normalizer element of bounded norm with a prescribed conjugation map and
  the source's lemma that conjugation preserves the Haar measure of the Bessel subgroup. There it is
  stated for the Bessel subgroup of a real unitary group, with the norm of matrices bounding the
  conjugates; here $`G`, $`U` and $`T` are arbitrary and the bound is a compact set.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[UnipotentHaarMeasure]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean
-/

public section

open MeasureTheory Set Subgroup Topology
open scoped NNReal ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Subgroup G}
  [IsClosed (U : Set G)] [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U]

omit [IsClosed (U : Set G)] in
/-- Left translation after conjugation scales the measure of a preimage by
the reciprocal of the Haar character of the conjugation. -/
theorem measure_preimage_mul_normalizerConj (μ : Measure U) [μ.IsHaarMeasure] [μ.Regular]
    (a : U) (g : normalizer (U : Set G)) (S : Set U) :
    μ (((a * ·) ∘ U.normalizerConj g) ⁻¹' S) =
      (mulEquivHaarChar (U.normalizerConj g) : ℝ≥0∞)⁻¹ * μ S := by
  rw [Set.preimage_comp]
  have he := mulEquivHaarChar_smul_preimage μ (X := (a * ·) ⁻¹' S) (U.normalizerConj g)
  rw [ENNReal.smul_def, smul_eq_mul, measure_preimage_mul] at he
  rw [← he, ENNReal.inv_mul_cancel_left
    (by exact_mod_cast (mulEquivHaarChar_pos (U.normalizerConj g)).ne') ENNReal.coe_ne_top]

omit [IsClosed (U : Set G)] in
/-- *Conjugation factors are multiplicative.* The factor by which conjugation by $`a \cdot b` scales
Haar measures of {lean}`U` is the product of the factors of the conjugations by {lean}`a` and by
{lean}`b`. -/
theorem mulEquivHaarChar_normalizerConj_mul (a b : normalizer (U : Set G)) :
    mulEquivHaarChar (U.normalizerConj (a * b)) =
      mulEquivHaarChar (U.normalizerConj a) * mulEquivHaarChar (U.normalizerConj b) := by
  rw [normalizerConj_mul, mulEquivHaarChar_trans, mul_comm]

/-- *Conjugation factors are bounded on compact sets.* Let {lean}`U` be a closed locally compact
subgroup of a topological group {lean}`G` and $`S \subseteq G` a compact set. The factors by which
conjugations by the elements of {lean}`S` normalising {lean}`U` scale Haar measures of {lean}`U` are
bounded. -/
theorem exists_forall_mulEquivHaarChar_normalizerConj_le {S : Set G} (hS : IsCompact S) :
    ∃ M : ℝ≥0, ∀ s : normalizer (U : Set G), (s : G) ∈ S →
      mulEquivHaarChar (U.normalizerConj s) ≤ M := by
  have hU : IsClosed (U : Set G) := ‹_›
  -- Conjugation by `s ∈ S` maps a compact neighbourhood `K` of `1` into the compact set `K'`, so
  -- it scales Haar measure by at most `μ K' / μ K`.
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : U)
  let C : Set G := (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) '' (S ×ˢ (Subtype.val '' K))
  have hK' : IsCompact (Subtype.val ⁻¹' C : Set U) :=
    hU.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hS.prod (hK.image continuous_subtypeVal)).image (by fun_prop))
  let μ : Measure U := haar
  have hμK : 0 < (μ K).toNNReal :=
    ENNReal.toNNReal_pos (measure_pos_of_mem_nhds μ hK1).ne' hK.measure_ne_top
  refine ⟨(μ (Subtype.val ⁻¹' C)).toNNReal / (μ K).toNNReal, fun s hsS ↦ ?_⟩
  have h := mulEquivHaarChar_smul_preimage μ (U.normalizerConj s) (X := Subtype.val ⁻¹' C)
  rw [ENNReal.smul_def, smul_eq_mul] at h
  have h_le : (mulEquivHaarChar (U.normalizerConj s) : ℝ≥0∞) * μ K ≤ μ (Subtype.val ⁻¹' C) := by
    rw [← h]
    gcongr
    exact fun u hu ↦ ⟨(s, u), ⟨hsS, u, hu, rfl⟩, (coe_normalizerConj_apply U s u).symm⟩
  rw [← ENNReal.coe_toNNReal hK.measure_ne_top, ← ENNReal.coe_toNNReal hK'.measure_ne_top,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h_le
  exact (le_div_iff₀ hμK).2 h_le

/-- *Conjugations that move into a compact set preserve Haar measure.* Let {lean}`U` be a closed
locally compact subgroup of a topological group {lean}`G`, {lean}`T` a subgroup of {lean}`G`
normalising {lean}`U` and $`S \subseteq G` a compact set such that every $`t \in T` has a conjugate
$`d^{-1} t d \in S` by some $`d` normalising {lean}`U`. Then conjugation by every $`t \in T`
preserves every regular Haar measure {lean}`μ` of {lean}`U`. -/
theorem measurePreserving_normalizerConj_of_forall_exists_conj_mem (μ : Measure U)
    [μ.IsHaarMeasure] [μ.Regular] {T : Subgroup G} (hT : T ≤ normalizer (U : Set G)) {S : Set G}
    (hS : IsCompact S) (hTS : ∀ t ∈ T, ∃ d ∈ normalizer (U : Set G), d⁻¹ * t * d ∈ S) {t : G}
    (ht : t ∈ T) : MeasurePreserving (U.normalizerConj ⟨t, hT ht⟩) μ μ := by
  -- `χ g` is the factor by which conjugation by `g` scales Haar measures of `U`.
  let χ : normalizer (U : Set G) →* ℝ≥0 :=
    { toFun g := mulEquivHaarChar (U.normalizerConj g)
      map_one' := by rw [normalizerConj_one, mulEquivHaarChar_refl]
      map_mul' := mulEquivHaarChar_normalizerConj_mul }
  obtain ⟨M, hM⟩ := exists_forall_mulEquivHaarChar_normalizerConj_le (U := U) hS
  -- `χ x = χ (d⁻¹ x d) ≤ M` for `x ∈ T`, as `χ` takes values in a commutative monoid.
  have hχM : ∀ x ∈ T.subgroupOf (normalizer (U : Set G)), χ x ≤ M := fun x hx ↦ by
    obtain ⟨d, hd, hdS⟩ := hTS x (mem_subgroupOf.1 hx)
    have h_conj : χ x = χ (⟨d, hd⟩⁻¹ * x * ⟨d, hd⟩) :=
      isConj_iff_eq.1 (χ.map_isConj (isConj_iff.2 ⟨⟨d, hd⟩⁻¹, by rw [inv_inv]⟩))
    exact h_conj ▸ hM _ hdS
  have h_one : mulEquivHaarChar (U.normalizerConj ⟨t, hT ht⟩) = 1 :=
    χ.eq_one_of_mem_of_forall_le hχM (mem_subgroupOf.2 ht)
  refine ⟨by fun_prop, ?_⟩
  simpa [h_one] using mulEquivHaarChar_smul_map μ (U.normalizerConj ⟨t, hT ht⟩)

/-- *A subgroup conjugated into a compact set is unimodular.* Let {lean}`U` be a closed locally
compact subgroup of a topological group {lean}`G` and $`S \subseteq G` a compact set such that every
$`u \in U` has a conjugate $`d^{-1} u d \in S` by some $`d` normalising {lean}`U`. Then every
regular Haar measure of {lean}`U` is right invariant. -/
theorem isMulRightInvariant_of_forall_exists_conj_mem (μ : Measure U) [μ.IsHaarMeasure]
    [μ.Regular] {S : Set G} (hS : IsCompact S)
    (hUS : ∀ u ∈ U, ∃ d ∈ normalizer (U : Set G), d⁻¹ * u * d ∈ S) : μ.IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  -- `x * g = g * (g⁻¹ x g)`: conjugation by `g⁻¹` followed by left multiplication by `g`.
  have h := (measurePreserving_normalizerConj_of_forall_exists_conj_mem μ le_normalizer hS hUS
    (inv_mem g.property)).mul_left μ g
  convert h.map_eq using 2
  ext x
  simp [mul_assoc]

end MeasureTheory.Measure
