/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.HardCore.Equilibrium
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the hard-core chain on a single edge

Worked values of the hard-core heat bath {name}`TauCeti.Probability.HardCore.kernel` and of its
Gibbs law {name}`SimpleGraph.hardCorePMF` on
{forward (full := TauCeti.Examples.HardCoreEdge.edgeGraph)}`edgeGraph`, the graph on {lean}`Fin 2`
whose only edge is $`0 - 1`, with activity $`\lambda` and insertion probability
$`\lambda / (1 + \lambda)`.

* The independent sets are $`\emptyset`, $`\{0\}` and $`\{1\}`; the vertex set $`\{0, 1\}` is not
  independent. The partition function is $`1 + 2\lambda`, so the hard-core law is
  $`(1, \lambda, \lambda) / (1 + 2\lambda)`, and at $`\lambda = 1` it is uniform.
* From $`\emptyset` the chain moves to $`\{0\}` with probability $`\lambda / (2 (1 + \lambda))` and
  stays with probability $`1 / (1 + \lambda)`. From $`\{0\}` it never moves to $`\{1\}` in one step:
  inserting $`1` is blocked by the occupied neighbour $`0`, and an update that inserted it anyway
  would produce $`\{0, 1\}`, which is not an independent set.
* Detailed balance between $`\emptyset` and $`\{0\}`: both flows equal
  $`\lambda / (2 (1 + \lambda) (1 + 2\lambda))`, that is $`1/12`, $`1/15` and $`3/40` for
  $`\lambda = 1`, $`2` and $`1/3`, and the chain is reversible for the hard-core law at each of
  these activities.

## References

* Vincent Tassion, _Applied Stochastic Processes_, ETH Zürich, Spring 2025, Chapter 4
  (hard-core sampling).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability.HardCore
open scoped NNReal ENNReal

namespace TauCeti.Examples.HardCoreEdge

/-- The graph on {lean}`Fin 2` with the single edge $`0 - 1`. -/
abbrev edgeGraph : SimpleGraph (Fin 2) := ⊤

/-- The independent set $`\{0\}`. -/
def left : State edgeGraph := ⟨{0}, by simp⟩

/-- The independent set $`\{1\}`. -/
def right : State edgeGraph := ⟨{1}, by simp⟩

/-- The vertex set of {name}`left` is $`\{0\}`. -/
@[simp] theorem left_val : left.val = {0} := (rfl)

/-- The vertex set of {name}`right` is $`\{1\}`. -/
@[simp] theorem right_val : right.val = {1} := (rfl)

/-! ### The independent sets and the hard-core law -/

/-- The independent sets of the edge are $`\emptyset`, $`\{0\}` and $`\{1\}`. -/
theorem eq_empty_or_eq_left_or_eq_right (I : State edgeGraph) :
    I = empty edgeGraph ∨ I = left ∨ I = right := by
  obtain ⟨s, hs⟩ := I
  have h : ∀ s : Finset (Fin 2), edgeGraph.IsIndepSet (s : Set (Fin 2)) →
      s = ∅ ∨ s = {0} ∨ s = {1} := by decide
  simpa [Subtype.ext_iff] using h s hs

-- The vertex set `{0, 1}` is not independent, so `∅`, `{0}` and `{1}` are all the states.
example : ¬ edgeGraph.IsIndepSet (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by decide

/-- The partition function of the edge is $`1 + 2\lambda`. -/
theorem hardCorePartition_edgeGraph (a : ℝ≥0) : edgeGraph.hardCorePartition a = 1 + 2 * a := by
  have huniv : ({empty edgeGraph, left, right} : Finset (State edgeGraph)) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun I => by
      rcases eq_empty_or_eq_left_or_eq_right I with rfl | rfl | rfl <;> simp
  have h : ∑ I : State edgeGraph, a ^ I.val.card = 1 + 2 * a := by
    rw [← huniv, Finset.sum_insert (by simp [Subtype.ext_iff]),
      Finset.sum_pair (by simp [Subtype.ext_iff])]
    simp
    ring
  -- The partition function enumerates the independent sets with classical decidability.
  rw [SimpleGraph.hardCorePartition_def]
  convert h using 3

/-- *The hard-core law of the edge* is $`(1, \lambda, \lambda) / (1 + 2\lambda)`: an independent set
{lean}`I` has mass $`\lambda ^ {|I|} / (1 + 2\lambda)`. -/
theorem toReal_hardCorePMF_edgeGraph (a : ℝ≥0) (I : State edgeGraph) :
    (edgeGraph.hardCorePMF a I).toReal = a ^ I.val.card / (1 + 2 * a) := by
  rw [SimpleGraph.hardCorePMF_apply, hardCorePartition_edgeGraph, ENNReal.toReal_div,
    ENNReal.coe_toReal]
  simp

-- The hard-core law is `(1, λ, λ) / (1 + 2λ)`.
example (a : ℝ≥0) : (edgeGraph.hardCorePMF a (empty edgeGraph)).toReal = 1 / (1 + 2 * a) ∧
    (edgeGraph.hardCorePMF a left).toReal = a / (1 + 2 * a) ∧
    (edgeGraph.hardCorePMF a right).toReal = a / (1 + 2 * a) := by
  simp only [toReal_hardCorePMF_edgeGraph]
  simp

-- At `λ = 1` the hard-core law is uniform on the three independent sets.
example (I : State edgeGraph) : (edgeGraph.hardCorePMF 1 I).toReal = 1 / 3 := by
  rw [toReal_hardCorePMF_edgeGraph]
  norm_num

/-! ### One step of the heat bath -/

/-- From $`\emptyset` the chain stays put with probability $`1 / (1 + \lambda)`. -/
theorem kernel_empty_real_empty (a : ℝ≥0) :
    (kernel edgeGraph (activityProbability a) (empty edgeGraph)).real {empty edgeGraph} =
      1 / (1 + a) := by
  rw [measureReal_def, kernel_empty_self, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (unitInterval.le_one _)), coe_activityProbability]
  field_simp
  ring

/-- From $`\emptyset` the chain moves to $`\{0\}` with probability $`\lambda / (2 (1 + \lambda))`.
-/
theorem kernel_empty_real_left (a : ℝ≥0) :
    (kernel edgeGraph (activityProbability a) (empty edgeGraph)).real {left} =
      a / (2 * (1 + a)) := by
  have h : occupy edgeGraph (empty edgeGraph) 0 = left :=
    Subtype.ext (by rw [occupy_val_of_indep _ _ _ (by simp)]; simp)
  rw [measureReal_def, ← h, kernel_occupy_of_notMem _ _ _ (by simp) (by simp),
    ENNReal.toReal_div, ENNReal.toReal_ofReal (unitInterval.nonneg _)]
  simp
  field_simp

/-- From $`\{0\}` the chain moves to $`\emptyset` with probability $`1 / (2 (1 + \lambda))`. -/
theorem kernel_left_real_empty (a : ℝ≥0) :
    (kernel edgeGraph (activityProbability a) left).real {empty edgeGraph} =
      1 / (2 * (1 + a)) := by
  have h : erase edgeGraph left 0 = empty edgeGraph := Subtype.ext (by simp)
  rw [measureReal_def, ← h, kernel_erase_of_mem _ _ _ (by simp), ENNReal.toReal_div,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one _))]
  simp
  field_simp
  ring

/-- From $`\{0\}` the chain never moves to $`\{1\}` in one step, whatever the insertion probability:
the two sets differ at both vertices. -/
theorem kernel_left_singleton_right (p : unitInterval) : kernel edgeGraph p left {right} = 0 :=
  kernel_eq_zero_of_forall_erase_ne _ _ fun v => by
    fin_cases v <;> simp [Subtype.ext_iff]

-- Inserting `1` into `{0}` is blocked by the occupied neighbour `0`, so the update keeps `{0}`;
-- an update inserting `1` regardless would produce `{0, 1}`, which is not independent.
example : ¬ edgeGraph.IsIndepSet (↑(insert 1 left.val) : Set (Fin 2)) ∧
    occupy edgeGraph left 1 = left := by
  have h : ¬ edgeGraph.IsIndepSet (↑(insert 1 left.val) : Set (Fin 2)) := by
    rw [left_val]
    decide
  exact ⟨h, by rw [occupy_of_not_indep _ _ _ h, erase_of_notMem _ _ (by simp)]⟩

/-! ### Detailed balance -/

-- Detailed balance between `∅` and `{0}`: both flows are `λ / (2 (1 + λ) (1 + 2λ))`.
example (a : ℝ≥0) :
    (edgeGraph.hardCorePMF a (empty edgeGraph)).toReal *
        (kernel edgeGraph (activityProbability a) (empty edgeGraph)).real {left} =
      a / (2 * (1 + a) * (1 + 2 * a)) ∧
    (edgeGraph.hardCorePMF a left).toReal *
        (kernel edgeGraph (activityProbability a) left).real {empty edgeGraph} =
      a / (2 * (1 + a) * (1 + 2 * a)) := by
  simp only [toReal_hardCorePMF_edgeGraph, kernel_empty_real_left, kernel_left_real_empty]
  constructor <;> field_simp <;> simp

-- At `λ = 1` both flows are `1/12`, and the chain is reversible for the hard-core law.
example : (edgeGraph.hardCorePMF 1 (empty edgeGraph)).toReal *
        (kernel edgeGraph (activityProbability 1) (empty edgeGraph)).real {left} = 1 / 12 ∧
    (edgeGraph.hardCorePMF 1 left).toReal *
        (kernel edgeGraph (activityProbability 1) left).real {empty edgeGraph} = 1 / 12 ∧
    (kernel edgeGraph (activityProbability 1)).IsReversible
      (edgeGraph.hardCorePMF 1).toMeasure := by
  simp only [toReal_hardCorePMF_edgeGraph, kernel_empty_real_left, kernel_left_real_empty]
  exact ⟨by norm_num, by norm_num, isReversible _ 1⟩

-- At `λ = 2` both flows are `1/15`.
example : (edgeGraph.hardCorePMF 2 (empty edgeGraph)).toReal *
        (kernel edgeGraph (activityProbability 2) (empty edgeGraph)).real {left} = 1 / 15 ∧
    (edgeGraph.hardCorePMF 2 left).toReal *
        (kernel edgeGraph (activityProbability 2) left).real {empty edgeGraph} = 1 / 15 ∧
    (kernel edgeGraph (activityProbability 2)).IsReversible
      (edgeGraph.hardCorePMF 2).toMeasure := by
  simp only [toReal_hardCorePMF_edgeGraph, kernel_empty_real_left, kernel_left_real_empty]
  exact ⟨by norm_num, by norm_num, isReversible _ 2⟩

-- At `λ = 1/3` both flows are `3/40`.
example : (edgeGraph.hardCorePMF 3⁻¹ (empty edgeGraph)).toReal *
        (kernel edgeGraph (activityProbability 3⁻¹) (empty edgeGraph)).real {left} = 3 / 40 ∧
    (edgeGraph.hardCorePMF 3⁻¹ left).toReal *
        (kernel edgeGraph (activityProbability 3⁻¹) left).real {empty edgeGraph} = 3 / 40 ∧
    (kernel edgeGraph (activityProbability 3⁻¹)).IsReversible
      (edgeGraph.hardCorePMF 3⁻¹).toMeasure := by
  simp only [toReal_hardCorePMF_edgeGraph, kernel_empty_real_left, kernel_left_real_empty]
  exact ⟨by norm_num, by norm_num, isReversible _ 3⁻¹⟩

end TauCeti.Examples.HardCoreEdge
