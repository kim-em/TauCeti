/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Polyad.TopRegular
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option doc.verso true

/-!
# Stability of top regularity under recoloring

If at most an $`\eta`-fraction of a polyad's supported triples are recolored, the density on a test
carrying an $`\varepsilon`-fraction of its support changes by at most $`\eta / \varepsilon`; the
density on the whole polyad changes by at most $`\eta`. Consequently $`(\delta, r)`-top regularity
survives with positive parameter $`\varepsilon` whenever
$`\delta + \eta + \eta / \varepsilon \le \varepsilon`. For positive $`\delta` and $`0 \le \eta`, the
parameter $`\delta + 2 \cdot \sqrt{\eta}` suffices, independently of the rank and the number of top
colors. More sharply, editing at most a $`\delta^2`-fraction preserves top regularity with tolerance
$`2\delta`.

These estimates control the regularity error incurred by editing a coloring, including the
cleanup and rebalancing steps in regular approximation arguments. All edit counts here count
role-ordered injective triples, just as the relative densities do; no factor of six is lost.

## References

* V. Rödl and M. Schacht, _Regular partitions of hypergraphs: regularity lemmas_,
  Combin. Probab. Comput. 16 (2007).
-/

public section

open Finset

namespace TauCeti.Colored3Graph

variable {κ κ₂ V : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
  {S : PairSkeleton3 κ₂ V} {P : Polyad3 S} {H H' : Colored3Graph κ V}
  {δ ε η : ℝ} {r : ℕ}

/-- Top regularity survives recoloring at most an {lean}`η`-fraction of the polyad's support.
The new threshold {lean}`ε` must absorb the old error, the change on the whole support, and the
change on a test of relative size at least {lean}`ε`. The rank is unchanged. -/
theorem IsTopRegularOverPolyad.of_card_editedOn_le
    (h : H.IsTopRegularOverPolyad P δ r) (hε : 0 < ε) (hbudget : δ + η + η / ε ≤ ε)
    (hedit : (#(H.editedOn H' P.support) : ℝ) ≤ η * #P.support) :
    H'.IsTopRegularOverPolyad P ε r := by
  rw [isTopRegularOverPolyad_iff]
  intro c Q hQ
  obtain hP | hP := P.support.eq_empty_or_nonempty
  · have hU : Subpolyad3.unionSupport Q = ∅ :=
      subset_empty.1 (hP ▸ Subpolyad3.unionSupport_subset Q)
    simp [hU, H'.relativeDensity_of_support_eq_empty c hP, hε.le]
  have hη : 0 ≤ η :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hedit)
      (by exact_mod_cast hP.card_pos)
  have hwhole : |(H.relativeDensity c P : ℝ) - H'.relativeDensity c P| ≤ η := by
    simpa [relativeDensity_def] using H.abs_relDensityOn_sub_le_div_of_card_editedOn_le H' c
      (Subset.rfl (s := P.support)) zero_lt_one hη (by simp) hedit
  have htest : |(H.relDensityOn c (Subpolyad3.unionSupport Q) : ℝ) -
      H'.relDensityOn c (Subpolyad3.unionSupport Q)| ≤ η / ε :=
    H.abs_relDensityOn_sub_le_div_of_card_editedOn_le H' c
      (Subpolyad3.unionSupport_subset Q) hε hη hQ hedit
  -- Compare the old and new densities on the test and on the parent support.
  have hδε : δ ≤ ε := by
    have := div_nonneg hη hε.le
    linarith
  have hreg := isTopRegularOverPolyad_iff.1 h c Q
    ((mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg _)).trans hQ)
  calc
    _ ≤ |(H'.relDensityOn c (Subpolyad3.unionSupport Q) : ℝ) -
          H.relDensityOn c (Subpolyad3.unionSupport Q)| +
        |(H.relDensityOn c (Subpolyad3.unionSupport Q) : ℝ) - H.relativeDensity c P| +
        |(H.relativeDensity c P : ℝ) - H'.relativeDensity c P| := by
      have h₁ := abs_sub_le (H'.relDensityOn c (Subpolyad3.unionSupport Q) : ℝ)
        (H.relativeDensity c P) (H'.relativeDensity c P)
      have h₂ := abs_sub_le (H'.relDensityOn c (Subpolyad3.unionSupport Q) : ℝ)
        (H.relDensityOn c (Subpolyad3.unionSupport Q)) (H.relativeDensity c P)
      linarith
    _ ≤ ε := by rw [abs_sub_comm] at htest; linarith

/-- A nonnegative edit fraction {lean}`η` worsens the regularity parameter by at most
$`2 \cdot \sqrt{\eta}`, at any rank. The old parameter is positive; empty polyad supports are
allowed. -/
theorem IsTopRegularOverPolyad.of_card_editedOn_le_sqrt (h : H.IsTopRegularOverPolyad P δ r)
    (hδ : 0 < δ) (hη : 0 ≤ η)
    (hedit : (#(H.editedOn H' P.support) : ℝ) ≤ η * #P.support) :
    H'.IsTopRegularOverPolyad P (δ + 2 * Real.sqrt η) r := by
  by_cases hη₁ : η ≤ 1
  · have hs := Real.sqrt_nonneg η
    have hs₂ := Real.sq_sqrt hη
    have hs₁ : Real.sqrt η ≤ 1 := (Real.sqrt_le_one).2 hη₁
    have hε : 0 < δ + 2 * Real.sqrt η := by positivity
    apply h.of_card_editedOn_le hε ?_ hedit
    have hdiv : η / (δ + 2 * Real.sqrt η) ≤ Real.sqrt η := by
      apply (div_le_iff₀ hε).2
      nlinarith
    nlinarith
  · have hs₁ : 1 ≤ Real.sqrt η := by
      simpa using Real.sqrt_le_sqrt (le_of_not_ge hη₁)
    exact isTopRegularOverPolyad_of_one_le (H := H') (P := P) (r := r) (by linarith)

/-- Editing at most a $`\delta^2`-fraction of a polyad's supported ordered triples preserves its top
regularity at every rank, with the tolerance doubled. No upper bound on {lean}`δ` is needed. -/
theorem IsTopRegularOverPolyad.of_card_editedOn_le_sq (h : H.IsTopRegularOverPolyad P δ r)
    (hδ : 0 < δ)
    (hedit : (#(H.editedOn H' P.support) : ℝ) ≤ δ ^ 2 * #P.support) :
    H'.IsTopRegularOverPolyad P (2 * δ) r := by
  by_cases hlarge : 1 ≤ 2 * δ
  · exact isTopRegularOverPolyad_of_one_le (H := H') (P := P) (r := r) hlarge
  refine h.of_card_editedOn_le (by positivity) ?_ hedit
  have hdiv : δ ^ 2 / (2 * δ) = δ / 2 := by field_simp
  rw [hdiv]
  nlinarith

end TauCeti.Colored3Graph
