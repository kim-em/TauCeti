/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.InterfaceOperator
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option doc.verso true

/-!
# Checks: the interface operator

* *Three intervals.* For the cluster of three intervals of the line, $`A_{12} = \varphi(a)`,
  $`A_{23} = \varphi(b)` and $`A_{13} = 0`; with any $`p, r > 0` in place of $`\varphi(a)`,
  $`\varphi(b)`, the edges $`\{1, 2\}` and $`\{2, 3\}` connect the graph,
  $`\langle a, L_A a\rangle = p (a_1 - a_2)^2 + r (a_2 - a_3)^2`, and it vanishes on $`E^{(2)}` only
  at $`a = 0`. (Indices are $`0, 1, 2` in Lean.)
* *A boundary point of the simplex.* At a vertex of the simplex, such as the cluster
  $`(E, \emptyset, \emptyset)`, all interface areas vanish; that cluster fact is not formalized
  here. The Check only verifies that $`L_0` kills $`(1, -1, 0) \in E^{(2)}`, so it is not positive
  definite there.
* *$`q = 2`.* $`L_A (e_1 - e_2) = 2 A_{12} (e_1 - e_2)`, and $`L_A` reads only the entries with
  $`i < j`: changing $`A_{21}` changes nothing.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.Examples.InterfaceOperator

open TauCeti

/-- The interface areas $`A_{12} = p`, $`A_{23} = r`, $`A_{13} = 0` of three cells in a row. -/
def threeIntervals (p r : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, p, 0], ![p, 0, r], ![0, r, 0]]

/-- For three cells in a row, $`\langle a, L_A a\rangle = p (a_1 - a_2)^2 + r (a_2 - a_3)^2`. -/
theorem inner_interfaceOperator_threeIntervals (p r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, interfaceOperator 3 (threeIntervals p r) a⟫_ℝ =
      p * (a 0 - a 1) ^ 2 + r * (a 1 - a 2) ^ 2 := by
  rw [inner_interfaceOperator_self]
  simp [Fin.sum_univ_three, threeIntervals]

/-- For $`p, r > 0`, the interface operator of three cells in a row is positive definite on
$`E^{(2)}`: the edges $`\{1, 2\}` and $`\{2, 3\}` form the connected path graph. -/
theorem inner_interfaceOperator_threeIntervals_pos {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ simplexTangent (Fin 3)) (ha0 : a ≠ 0) :
    0 < ⟪a, interfaceOperator 3 (threeIntervals p r) a⟫_ℝ := by
  refine inner_interfaceOperator_self_pos (fun i j _ => ?_)
    (SimpleGraph.connected_pathGraph_add_one 2) (fun i j hij hadj => ?_) ha ha0
  · fin_cases i <;> fin_cases j <;> simp [threeIntervals, hp.le, hr.le]
  · rw [SimpleGraph.pathGraph_adj] at hadj
    fin_cases i <;> fin_cases j <;> simp_all [threeIntervals]

/-- The interface operator of the zero matrix kills `(1, −1, 0) ∈ E^{(2)}`
(`interfaceOperator_zero`), so `L_0` is not positive definite on `E^{(2)}`. This is the operator
at a vertex of the simplex, such as the cluster `(E, ∅, ∅)`, whose interface areas vanish; that
cluster fact is not formalized here. -/
example : ⟪(EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)),
    interfaceOperator 3 0
      (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)⟫_ℝ = 0 := by
  simp [interfaceOperator_zero]

/-- For $`q = 2`, $`L_A (e_1 - e_2) = 2 A_{12} (e_1 - e_2)`. -/
theorem interfaceOperator_two (A : Fin 2 → Fin 2 → ℝ) :
    interfaceOperator 2 A (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1) =
      (2 * A 0 1) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2)) := by
  rw [interfaceOperator_apply]
  simp [Fin.sum_univ_two]
  module

/-- `L_A` reads only the entries with `i < j`: changing `A_21` changes nothing. -/
example (A : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
    interfaceOperator 2 (Function.update A 1 (Function.update (A 1) 0 c)) =
      interfaceOperator 2 A := by
  ext a : 1
  simp [interfaceOperator_apply, Fin.sum_univ_two]

end TauCeti.Examples.InterfaceOperator
