/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.SimpleGraph.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-avoiding walks and the lower bound on the critical probability

A self-avoiding walk is a walk that visits no vertex twice, Mathlib's
{name}`SimpleGraph.Walk.IsPath`. Every point of $`\mathbb{Z}^d` has $`2d` neighbours, so at most
$`2d (2d - 1)^{n - 1}` self-avoiding walks of length $`n \ge 1` start at a point $`x` of
$`\mathbb{Z}^d`. This count is {name}`TauCeti.latticeGraph_encard_setOfPred_isPath_length_le`. The
subtraction $`2d - 1` in it is the truncated subtraction of $`\mathbb{N}`, which matters only for
$`d = 0`.

If the open cluster of the origin is infinite, then some self-avoiding walk of length $`n + 1` from
the origin has all its $`n + 1` distinct edges open. These edges are all open with probability
$`p^{n + 1}`, so $`\theta(p) \le 2d (2d - 1)^n p^{n + 1}` for every $`n`. When $`(2d - 1) p < 1` the
bound tends to $`0`, so $`\theta(p) = 0`, and therefore $`1 / (2d - 1) \le p_c(d)`, the difference
$`2d - 1` being taken in $`\mathbb{R}`. For $`d = 0` the left side is $`-1`.

## Main results

* {forward}`TauCeti.percolationProb_le_mul_pow`: $`\theta(p) \le 2d (2d - 1)^n p^{n + 1}` for every
  $`n`;
* {forward}`TauCeti.percolationProb_eq_zero_of_mul_lt_one`: $`\theta(p) = 0` when $`(2d - 1) p < 1`;
* {forward}`TauCeti.one_div_le_criticalProb`: $`1 / (2d - 1) \le p_c(d)`;
* {forward}`TauCeti.criticalProb_one`: $`p_c(1) = 1`.

## References

* G. Grimmett, _Probability on Graphs_, 2nd ed., Cambridge University Press, 2018, inequality
  (3.5), p. 41, the proof of Theorem 3.2, p. 41, and Theorem 3.12, p. 44.
* H. Duminil-Copin, _Introduction to Bernoulli percolation_, lecture notes, IHÉS, 2018,
  Theorem 1.1, p. 2.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval SimpleGraph Filter Topology
open scoped Finset

namespace TauCeti

variable {d : ℕ}

/-- If the open cluster of the origin is infinite, then some self-avoiding walk of length {lean}`n`
from the origin in $`\mathbb{Z}^d` has all its edges open. -/
private theorem setOfPred_infinite_inter_subset (n : ℕ) :
    {G : SimpleGraph (Fin d → ℤ) | (G.connectedComponentMk 0).supp.Infinite} ∩
        {G | G ≤ latticeGraph d} ⊆
      ⋃ q ∈ {q : Σ y, (latticeGraph d).Walk 0 y | q.2.IsPath ∧ q.2.length = n},
        {G : SimpleGraph (Fin d → ℤ) | {e | e ∈ q.2.edges} ⊆ G.edgeSet} := by
  rintro G ⟨hG, hle⟩
  obtain ⟨⟨y, q⟩, hq, hlen⟩ :=
    exists_isPath_length_eq_of_infinite_supp (finite_ball_of_le_latticeGraph hle 0 n) hG
  refine Set.mem_biUnion (x := ⟨y, q.mapLe hle⟩) ⟨hq.mapLe hle, by simpa using hlen⟩ ?_
  intro e he
  rw [Set.mem_ofPred_eq, Walk.edges_mapLe_eq_edges] at he
  exact q.edges_subset_edgeSet he

/-- The percolation probability is at most $`2d (2d - 1)^n p^{n + 1}` for every {lean}`n`, with the
truncated subtraction of $`\mathbb{N}` in $`2d - 1`. -/
theorem percolationProb_le_mul_pow (d n : ℕ) (p : I) :
    percolationProb d p ≤ (2 * d * (2 * d - 1) ^ n : ℕ) * (p : ℝ) ^ (n + 1) := by
  have hA : _ ≤ ((2 * d * (2 * d - 1) ^ n : ℕ) : ℕ∞) :=
    latticeGraph_encard_setOfPred_isPath_length_le (d := d) (n := n + 1) 0 n.succ_ne_zero
  have hfin := Set.finite_of_encard_le_coe hA
  have hnull : bondPercolation d p {G | G ≤ latticeGraph d}ᶜ = 0 := by
    simpa [Set.compl_ofPred] using ae_iff.1 (bondPercolation_ae_le (d := d) p)
  calc percolationProb d p
      = (bondPercolation d p).real ({G | (G.connectedComponentMk 0).supp.Infinite} ∩
          {G | G ≤ latticeGraph d}) := by
        rw [percolationProb_def, measureReal_def, measureReal_def, measure_inter_conull hnull]
    _ ≤ (bondPercolation d p).real (⋃ q ∈ hfin.toFinset,
          {G : SimpleGraph (Fin d → ℤ) | (q.2.edges.toFinset : Set _) ⊆ G.edgeSet}) :=
        measureReal_mono ((setOfPred_infinite_inter_subset (n + 1)).trans <| by simp)
          (measure_ne_top _ _)
    _ ≤ ∑ q ∈ hfin.toFinset, (bondPercolation d p).real
          {G : SimpleGraph (Fin d → ℤ) | (q.2.edges.toFinset : Set _) ⊆ G.edgeSet} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _q ∈ hfin.toFinset, (p : ℝ) ^ (n + 1) := Finset.sum_congr rfl fun q hq => by
        obtain ⟨hq, hlen⟩ := hfin.mem_toFinset.1 hq
        rw [bondPercolation_real_setOf_subset_edgeSet p fun e he =>
            q.2.edges_subset_edgeSet (by simpa using he),
          List.card_toFinset, hq.edges_nodup.dedup, Walk.length_edges, hlen]
    _ ≤ (2 * d * (2 * d - 1) ^ n : ℕ) * (p : ℝ) ^ (n + 1) := by
        rw [hfin.encard_eq_coe_toFinset_card] at hA
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (pow_nonneg p.property.1 _)

/-- For $`d \ge 1`, the real number $`2d - 1` is at least $`1`. -/
private theorem one_le_two_mul_sub_one (hd : 0 < d) : (1 : ℝ) ≤ 2 * d - 1 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- *No percolation for small {lean}`p`.* If $`(2d - 1) p < 1`, then $`\theta(p) = 0`. -/
theorem percolationProb_eq_zero_of_mul_lt_one {p : I} (h : (2 * (d : ℝ) - 1) * p < 1) :
    percolationProb d p = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact percolationProb_zero_left p
  have hd' := one_le_two_mul_sub_one hd
  have hlim : Tendsto (fun n : ℕ => (2 * d * p : ℝ) * ((2 * d - 1 : ℝ) * p) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (by linarith) p.property.1) h).const_mul (2 * d * p : ℝ)
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) (percolationProb_nonneg d p)
  refine (percolationProb_le_mul_pow d n p).trans_eq ?_
  push_cast [Nat.cast_sub (show 1 ≤ 2 * d by omega)]
  rw [mul_pow]
  ring

/-- *The lower bound on the critical probability.* $`1 / (2d - 1) \le p_c(d)`, the difference
being taken in $`\mathbb{R}`; for $`d = 0` the left side is $`-1`. -/
theorem one_div_le_criticalProb (d : ℕ) : 1 / (2 * (d : ℝ) - 1) ≤ criticalProb d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  have hd' := one_le_two_mul_sub_one hd
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact hc0.le.trans (criticalProb_nonneg d)
  have hc1 : c ≤ 1 := hc.le.trans (div_le_one_of_le₀ hd' (by linarith))
  refine le_criticalProb (p := ⟨c, hc0, hc1⟩) (percolationProb_eq_zero_of_mul_lt_one ?_)
  rw [mul_comm]
  exact (lt_div_iff₀ (by linarith)).1 hc

/-- On $`\mathbb{Z}`, the critical probability is $`1`. -/
@[simp]
theorem criticalProb_one : criticalProb 1 = 1 := by
  have h := one_div_le_criticalProb 1
  norm_num at h
  exact (criticalProb_le_one 1).antisymm h

end TauCeti
