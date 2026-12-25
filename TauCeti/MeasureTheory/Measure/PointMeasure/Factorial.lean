/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FactorialMeasure
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
import scripts.DocRoles

set_option doc.verso true

/-!
# Factorial powers of point measures

The $`n`th factorial power $`\xi^{(n)}` of a point measure $`\xi`
({name}`MeasureTheory.Measure.factorialMeasure`) counts the ordered $`n`-tuples of distinct points
of $`\xi`, a point of mass $`m` counting as $`m` separate points. On a product
$`B_{c 0} \times \cdots \times B_{c (n - 1)}` of disjoint windows of finite mass it is the factorial
count moment $`\prod_j \xi(B_j)^{(n_j)}` ({name}`TauCeti.PointMeasure.factorialCountMoment`), where
$`n_j` is the number of indices $`i` with $`c(i) = j`: the $`n_j` entries in the window $`B_j` are
an injective tuple of the $`\xi(B_j)` points there. This identity is what turns the factorial moment
measures $`B \mapsto \mathbb{E} N^{(n)}(B)` of a point process into the factorial moments of its
counts.

The proof restricts $`\xi` to the union $`W` of the windows, which is a finite integer-valued
measure and hence, on a standard Borel space, a finite sum of point masses; the factorial powers
commute with the restriction to $`W^n`, and the injective tuples into disjoint windows are counted
cell by cell.

## Main statements

* {forward}`TauCeti.PointMeasure.factorialMeasure_pi_eq_factorialCountMoment`: on products of
  disjoint measurable windows of finite mass, the factorial power of a point measure is the
  factorial count moment.

## References

* G. Last and M. Penrose, _Lectures on the Poisson Process_, Cambridge University Press, 2018,
  (4.6)–(4.7), p. 28.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- *Factorial powers on disjoint windows.* On the product
$`B_{c 0} \times \cdots \times B_{c (n - 1)}` of pairwise disjoint measurable windows of finite
mass, the {lean}`n`th factorial power of an s-finite point measure {lean}`ξ` on a standard Borel
space is the factorial count moment $`\prod_j \xi(B_j)^{(n_j)}`, where $`n_j` is the number of
indices $`i` with $`c(i) = j`. Disjointness is needed: for $`\xi = 3\delta_a + \delta_b`,
$`\xi^{(2)}(\{a, b\} \times \{a\}) = 9` while $`\xi(\{a, b\})\,\xi(\{a\}) = 12`. -/
theorem factorialMeasure_pi_eq_factorialCountMoment [StandardBorelSpace S]
    (ξ : PointMeasure S) [SFinite (ξ : Measure S)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j)) (hfin : ∀ j, (ξ : Measure S) (B j) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint B)) {n : ℕ} (c : Fin n → κ) :
    (ξ : Measure S).factorialMeasure n (univ.pi fun i ↦ B (c i)) =
      ξ.factorialCountMoment B c := by
  have hW : MeasurableSet (⋃ j, B j) := .iUnion hB
  have : IsFiniteMeasure ((ξ : Measure S).restrict (⋃ j, B j)) :=
    isFiniteMeasure_restrict.2 ((measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun j _ ↦ (hfin j).lt_top)).ne
  obtain ⟨k, x, hx⟩ :=
    (ξ.isIntegerValued.restrict (A := ⋃ j, B j)).exists_eq_sum_fin_dirac
  -- `ξ` and the point measure of `x` agree on each window `B j ⊆ ⋃ j, B j`
  have hcount (j : κ) : ξ.count (B j) = (ofTuple x).count (B j) := by
    rw [← ENat.toENNReal_inj, coe_count, coe_count, toMeasure_ofTuple, configurationMeasure_def,
      ← hx, Measure.restrict_eq_self _ (subset_iUnion B j)]
  have hbox : (univ.pi fun i ↦ B (c i)) ⊆ univ.pi fun _ ↦ ⋃ j, B j :=
    pi_mono fun i _ ↦ subset_iUnion B (c i)
  simp only [factorialCountMoment_def, hcount]
  rw [← factorialCountMoment_def, factorialCountMoment_ofTuple hB hd c x,
    ← Measure.restrict_eq_self _ hbox, ← Measure.factorialMeasure_restrict _ hW, hx,
    Measure.factorialMeasure_sum_dirac]
  simp [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i ↦ hB (c i))]

end TauCeti.PointMeasure
