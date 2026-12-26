/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Non-separability from a separated family

A pseudometric space containing an uncountable family of points that are pairwise at distance at
least $`\varepsilon > 0` is not separable: the open balls of radius $`\varepsilon / 2` around these
points are pairwise disjoint, so in a separable space they would be countably many. This is the
closing step of the usual proofs that spaces such as $`\ell^\infty` or the Besov spaces
$`B^s_{p,\infty}` are not separable. Those proofs usually index the family by the subsets
$`A \subseteq \mathbb{N}` and only check $`\varepsilon \le \operatorname{dist}(V(A), V(B))` when
some $`m` lies in $`A` but not in $`B`; the second statement below covers that form.

## Main statements

* {forward}`TauCeti.not_separableSpace_of_pairwise_le_dist`: an uncountable family that is pairwise
  separated by $`\varepsilon > 0` rules out separability.
* {forward}`TauCeti.not_separableSpace_of_le_dist`: the same for a family indexed by the subsets of
  $`\mathbb{N}`, separated whenever some $`m` lies in one set but not in the other.
-/

public section

open Metric TopologicalSpace

namespace TauCeti

/-- *An uncountable family separated by $`\varepsilon > 0` rules out separability.* If
$`V : \iota \to X` is an uncountable family with $`\varepsilon \le \operatorname{dist}(V(i), V(j))`
for all $`i \ne j`, then {lean}`X` is not separable. -/
theorem not_separableSpace_of_pairwise_le_dist {ι X : Type*} [Uncountable ι] [PseudoMetricSpace X]
    {ε : ℝ} (hε : 0 < ε) (V : ι → X) (hV : Pairwise fun i j ↦ ε ≤ dist (V i) (V j)) :
    ¬ SeparableSpace X := by
  intro _
  -- The balls of radius `ε / 2` around the `V i` are pairwise disjoint.
  have hdisj : Pairwise fun i j ↦ Disjoint (ball (V i) (ε / 2)) (ball (V j) (ε / 2)) :=
    fun i j hij ↦ ball_disjoint_ball (by linarith [hV hij])
  exact not_countable <| hdisj.countable_of_isOpen_disjoint (fun _ ↦ isOpen_ball)
    fun i ↦ ⟨V i, mem_ball_self (half_pos hε)⟩

/-- *A family indexed by the subsets of $`\mathbb{N}` and separated by $`\varepsilon > 0` rules out
separability.* If $`\varepsilon \le \operatorname{dist}(V(A), V(B))` whenever some $`m` lies in $`A`
but not in $`B`, then {lean}`X` is not separable. -/
theorem not_separableSpace_of_le_dist {X : Type*} [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε)
    (V : Set ℕ → X) (hV : ∀ {A B : Set ℕ} {m : ℕ}, m ∈ A → m ∉ B → ε ≤ dist (V A) (V B)) :
    ¬ SeparableSpace X := by
  -- The subsets of `ℕ` are uncountable, by Cantor's theorem.
  have : Uncountable (Set ℕ) := ⟨fun _ ↦
    let ⟨f, hf⟩ := exists_surjective_nat (Set ℕ); Function.cantor_surjective f hf⟩
  -- Two different sets differ at some `m`.
  refine not_separableSpace_of_pairwise_le_dist hε V fun A B hAB ↦ ?_
  obtain ⟨m, hm⟩ := not_forall.1 (Set.ext_iff.not.1 hAB)
  by_cases hA : m ∈ A
  · exact hV hA fun hB ↦ hm (iff_of_true hA hB)
  · rw [dist_comm]
    exact hV (by tauto) hA

end TauCeti
