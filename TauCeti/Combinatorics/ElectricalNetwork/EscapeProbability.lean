/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.HitBefore
public import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Escape probabilities

For sets $`A` and $`B` of vertices of a finite electrical network and a vertex $`x`,
$`\operatorname{escapeProb}_N(A, B, x)` is the probability $`P_x(\tau_B < \tau_A^+)` that the random
walk started at $`x` enters $`B` strictly before it returns to $`A`. Here $`\tau_B` is the first
entrance time of $`B`, counting time zero, and $`\tau_A^+` is the first time at least $`1` at which
the walk is in $`A`; the event fails when the walk never enters $`B`. For $`x \in A` outside $`B`
this is the probability that the walk reaches $`B` before it comes back to $`A`, and at a vertex of
$`B` it is $`1`. The escape probabilities from the vertices of $`A` weighted by the weights $`c(x)`
add up to the capacity
{name (scope := "TauCeti.Combinatorics.ElectricalNetwork.Capacity")}`TauCeti.ElectricalNetwork.capacity`
between $`A` and $`B`.

The escape probability is the probabilistic face of effective resistance: on a preconnected network
with $`a \ne z` the escape probability $`P_a(\tau_z < \tau_a^+)` from $`a` to $`z` equals
$`1 / (c(a) \cdot R(a \leftrightarrow z))`, where $`c(a)` is the weight of $`a`. Hence the effective
conductance $`1 / R(a \leftrightarrow z)` is $`c(a)` times the probability of escaping from $`a` to
$`z`, and Rayleigh's monotonicity law becomes a statement about the walk: raising conductances
without changing $`c(a)` does not decrease the escape probability from $`a`.

Behind this lies first-step analysis. Off $`B`, the walk first takes a step and then has to enter
$`B` before $`A`, so $`P_x(\tau_B < \tau_A^+)` is the average over one step of the hitting
probability $`P_y(\tau_B < \tau_A)`. For $`A` and $`B` disjoint, the walk from a neighbour $`y` of a
vertex of $`A` enters $`A \cup B` almost surely, so
$`P_y(\tau_B < \tau_A) = 1 - P_y(\tau_A < \tau_B)`, and at a vertex $`x` of $`A` the escape
probability times $`c(x)` is the current $`\sum_y c(x, y) \cdot (h(x) - h(y))` that the equilibrium
potential $`h = P_\cdot(\tau_A < \tau_B)` sends out of $`x`. For two vertices the equilibrium
potential is a normalized voltage
({name}`TauCeti.ElectricalNetwork.hitBefore_singleton_eq_one_sub_voltage_div`), which gives the
escape probability formula.

## Main definitions

* {forward}`TauCeti.ElectricalNetwork.escapeProb`: the escape probability $`P_x(\tau_B < \tau_A^+)`.

## Main results

* {forward}`TauCeti.ElectricalNetwork.escapeProb_eq_sum`: first-step analysis of the escape
  probability, and {forward}`TauCeti.ElectricalNetwork.weight_mul_escapeProb`, its form with
  conductances.
* {forward}`TauCeti.ElectricalNetwork.sum_cond_mul_sub_hitBefore`: the escape probability from a
  vertex of $`A` is the current leaving it under the equilibrium potential.
* {forward}`TauCeti.ElectricalNetwork.escapeProb_eq`: on a preconnected network with $`a \ne z`,
  $`P_a(\tau_z < \tau_a^+) = (c(a) \cdot R(a \leftrightarrow z))^{-1}`.
* {forward}`TauCeti.ElectricalNetwork.escapeProb_le_of_cond_le`: raising conductances without
  changing the weight of $`a` does not decrease the escape probability from $`a`.

## References

* D. A. Levin and Y. Peres, _Markov chains and mixing times_, second edition, American
  Mathematical Society, 2017, §9.4, Proposition 9.5, (9.12), and Corollary 9.13.
* R. Lyons and Y. Peres, _Probability on trees and networks_, Cambridge University Press, 2016,
  §2.2, (2.4).
* P. G. Doyle and J. L. Snell, _Random walks and electric networks_, Carus Mathematical
  Monographs 22, Mathematical Association of America, 1984, §1.3.4.
* C. Landim, _Metastable Markov chains_, Probab. Surveys 16 (2019), 143–227, §14, (14.1) and the
  identity before (14.7).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (N : ElectricalNetwork V)

/-- The escape probability $`P_x(\tau_B < \tau_A^+)` that the random walk of the network started at
{lean}`x` enters {lean}`B` strictly before it returns to {lean}`A`. The entrance time of {lean}`B`
counts time zero, the return time to {lean}`A` is the first time at least $`1` in {lean}`A`, and the
event fails when the walk never enters {lean}`B`. -/
noncomputable def escapeProb (A B : Set V) (x : V) : ℝ :=
  (markovChainLaw (Measure.dirac x) N.walk).real
    {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω A 1}

/-- {name}`TauCeti.ElectricalNetwork.escapeProb` of $`A`, $`B` and $`x` is the real probability,
under the walk started at {lean}`x`, of entering {lean}`B` strictly before returning to {lean}`A`.
-/
theorem escapeProb_def (A B : Set V) (x : V) :
    N.escapeProb A B x = (markovChainLaw (Measure.dirac x) N.walk).real
      {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω A 1} :=
  (rfl)

variable {N} {A B : Set V} {x a z : V}

/-- Escape probabilities are nonnegative. -/
theorem escapeProb_nonneg (A B : Set V) (x : V) : 0 ≤ N.escapeProb A B x :=
  measureReal_nonneg

/-- Escape probabilities are at most one. -/
theorem escapeProb_le_one (A B : Set V) (x : V) : N.escapeProb A B x ≤ 1 :=
  measureReal_le_one

/-- The walk started in {lean}`B` enters {lean}`B` at time zero, strictly before it can return to
{lean}`A`, so its escape probability is $`1`. -/
@[simp]
theorem escapeProb_eq_one_of_mem (hx : x ∈ B) : N.escapeProb A B x = 1 := by
  rw [escapeProb_def, measureReal_def, ENNReal.toReal_eq_one_iff,
    ← measure_univ (μ := markovChainLaw (Measure.dirac x) N.walk)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [markovChainLaw_dirac_ae_apply_zero N.walk x] with ω hω
  refine iff_of_true ((Function.hittingAfter_le_of_mem le_rfl (show ω 0 ∈ B by rwa [hω])).trans_lt
    (lt_of_lt_of_le ?_ (Function.start_le_hittingAfter ω A 1))) (Set.mem_univ ω)
  exact_mod_cast zero_lt_one

/-- The walk never enters the empty set, so it never escapes to it. -/
@[simp]
theorem escapeProb_empty_right (A : Set V) (x : V) : N.escapeProb A ∅ x = 0 := by
  simp [escapeProb_def, Function.hittingAfter_empty]

/-- *First-step analysis of the escape probability.* For $`x \notin B`, the escape probability
$`P_x(\tau_B < \tau_A^+)` is the probability $`P_y(\tau_B < \tau_A)` of entering {lean}`B` before
{lean}`A`, averaged over one step of the walk from {lean}`x`. -/
theorem escapeProb_eq_sum (hx : x ∉ B) :
    N.escapeProb A B x = ∑ y, (N.walk x).real {y} * N.hitBefore B A y := by
  simp_rw [escapeProb_def, hitBefore_def, measureReal_def]
  rw [markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one B.toFinite.measurableSet
    A.toFinite.measurableSet hx, lintegral_fintype,
    ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.toReal_mul, mul_comm]

/-- *First-step analysis of the escape probability*, with conductances. For $`x \notin B`,
$`c(x) \cdot P_x(\tau_B < \tau_A^+) = \sum_y c(x, y) \cdot P_y(\tau_B < \tau_A)`. At a vertex of
weight zero both sides vanish. -/
theorem weight_mul_escapeProb (hx : x ∉ B) :
    N.weight x * N.escapeProb A B x = ∑ y, N.cond x y * N.hitBefore B A y := by
  rcases (N.weight_nonneg x).lt_or_eq with hw | hw
  · rw [escapeProb_eq_sum hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [measureReal_def, N.toReal_walk_apply_singleton hw]
    field_simp
  · simp [← hw, N.weight_eq_zero_iff.1 hw.symm]

/-- *The current of the equilibrium potential.* For disjoint {lean}`A` and {lean}`B`, the current
$`\sum_y c(x, y) \cdot (h(x) - h(y))` leaving a vertex $`x \in A` under the equilibrium potential
$`h = P_\cdot(\tau_A < \tau_B)` is $`c(x) \cdot P_x(\tau_B < \tau_A^+)`. No connectivity is assumed.
-/
theorem sum_cond_mul_sub_hitBefore (hAB : Disjoint A B) (hx : x ∈ A) :
    ∑ y, N.cond x y * (N.hitBefore A B x - N.hitBefore A B y) =
      N.weight x * N.escapeProb A B x := by
  rw [weight_mul_escapeProb (Set.disjoint_left.1 hAB hx),
    hitBefore_eq_one_of_mem_of_disjoint hAB hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (N.nonneg x y).eq_or_lt with hc | hc
  · simp [← hc]
  -- A vertex `y` with `c x y > 0` is `x` or a neighbour of `x ∈ A`, so it reaches `A ∪ B`.
  rw [← hitBefore_add_hitBefore hAB ⟨x, Or.inl hx, (N.reachable_of_cond_pos hc).symm⟩,
    add_sub_cancel_left]

section Voltage

variable [DecidableEq V]

/-- *The escape probability formula.* On a preconnected network with $`a \ne z`, the walk started at
{lean}`a` reaches {lean}`z` before it returns to {lean}`a` with probability
$`1 / (c(a) \cdot R(a \leftrightarrow z))`. -/
theorem escapeProb_eq (hN : N.graph.Preconnected) (ha : a ≠ z) :
    N.escapeProb {a} {z} a = (N.weight a * N.effResistance a z)⁻¹ := by
  have : Nontrivial V := ⟨a, z, ha⟩
  have hw := N.weight_pos_of_preconnected hN a
  have hR := N.effResistance_pos hN ha
  -- The unit current leaving `a`, with `v a = R(a ↔ z)`.
  have hcur := N.sum_cond_mul_voltage_sub_eq_one hN ha
  rw [← effResistance_def] at hcur
  have h : N.weight a * N.escapeProb {a} {z} a = (N.effResistance a z)⁻¹ :=
    calc N.weight a * N.escapeProb {a} {z} a
        = ∑ y, N.cond a y * (1 - N.voltage a z y / N.effResistance a z) := by
          simp_rw [weight_mul_escapeProb (Set.mem_singleton_iff.not.2 ha),
            hitBefore_singleton_eq_one_sub_voltage_div hN ha]
      _ = (N.effResistance a z)⁻¹ * ∑ y, N.cond a y * (N.effResistance a z - N.voltage a z y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          field_simp
      _ = (N.effResistance a z)⁻¹ := by rw [hcur, mul_one]
  rw [mul_inv, ← h]
  field_simp

end Voltage

/-- *Escape probabilities and Rayleigh's monotonicity law.* If {lean}`N` is preconnected, every
conductance of {lean}`N'` is at least that of {lean}`N`, and {lean}`a` has the same weight in both
networks, then the escape probability $`P_a(\tau_z < \tau_a^+)` from {lean}`a` to any {lean}`z` is
at least as large in {lean}`N'` as in {lean}`N`. In particular, adding an edge that is not at
{lean}`a` does not decrease the escape probability from {lean}`a`. -/
theorem escapeProb_le_of_cond_le {N N' : ElectricalNetwork V} (hN : N.graph.Preconnected)
    (h : ∀ x y, N.cond x y ≤ N'.cond x y) (hw : N.weight a = N'.weight a) (z : V) :
    N.escapeProb {a} {z} a ≤ N'.escapeProb {a} {z} a := by
  classical
  rcases eq_or_ne a z with rfl | ha
  · simp
  have : Nontrivial V := ⟨a, z, ha⟩
  have hN' := hN.mono (graph_le_of_cond_le h)
  rw [N.escapeProb_eq hN ha, N'.escapeProb_eq hN' ha, ← hw]
  exact inv_anti₀ (mul_pos (N.weight_pos_of_preconnected hN a) (N'.effResistance_pos hN' ha))
    (mul_le_mul_of_nonneg_left (effResistance_le_of_cond_le hN h a z) (N.weight_nonneg a))

end TauCeti.ElectricalNetwork
