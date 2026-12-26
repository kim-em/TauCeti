/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds above a level through closed superlevel sets

A bound $`f \le m` on a closed set $`K`, known on $`\operatorname{frontier}(K)`, is often proved
through the closed superlevel sets $`K \cap \{f \ge c\}` with $`c > m`: their interior points are
interior points of $`K` at which $`f > m`, so hypotheses needed only where $`f` exceeds $`m` hold
there, and $`f \le c` on their frontier. This is the reduction behind the weak maximum principles
above a level. It complements the open-set lemma
{name (scope := "TauCeti.Topology.Frontier")}`TauCeti.le_of_mem_frontier_inter_preimage_Ioi` of
{module -checked}`TauCeti.Topology.Frontier`.

## Main results

* {forward}`TauCeti.le_of_mem_frontier_inter_preimage_Ici`: a function continuous on a closed set
  $`K` and bounded by $`m` on $`\operatorname{frontier}(K)` is bounded by every $`c > m` on the
  frontier of its superlevel set $`K \cap \{f \ge c\}`.
* {forward}`TauCeti.le_of_le_frontier_of_forall_inter_preimage_Ici`: a bound $`f \le m` on
  $`\operatorname{frontier}(K)` extends to $`K` as soon as, for every $`c > m`, the bound $`f \le c`
  on the frontier of each closed superlevel set $`K \cap \{f \ge c\}` extends to that superlevel
  set.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℝ} {m : ℝ}

/-- Let {lean}`K` be closed and {lean}`f` continuous on {lean}`K` and bounded by {lean}`m` on
{lean}`frontier K`. For $`c > m`, {lean}`f` is at most {lean}`c` on the frontier of the superlevel
set $`K \cap \{f \ge c\}`. -/
theorem le_of_mem_frontier_inter_preimage_Ici (hK : IsClosed K) (hcont : ContinuousOn f K)
    {c : ℝ} (hmc : m < c) (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) {y : X}
    (hy : y ∈ frontier (K ∩ f ⁻¹' Ici c)) : f y ≤ c := by
  have hK'c : IsClosed (K ∩ f ⁻¹' Ici c) :=
    hcont.preimage_isClosed_of_isClosed hK isClosed_Ici
  have hyK' : y ∈ K ∩ f ⁻¹' Ici c := hK'c.frontier_subset hy
  by_contra hlt
  rw [not_le] at hlt
  by_cases hyK : y ∈ frontier K
  · linarith [hbdry hyK]
  -- Otherwise `y` is an interior point of `K` with `f y > c`, hence interior to the superlevel set.
  have hyint : y ∈ interior K := by
    by_contra hy'
    exact hyK (hK.frontier_eq ▸ ⟨hyK'.1, hy'⟩)
  have hKy : K ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hyint
  exact hy.2 (mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hKy
    ((hcont.continuousAt hKy).preimage_mem_nhds (Ici_mem_nhds hlt))))

/-- *Reduction of a bound above a level to the superlevel sets.* Let {lean}`K` be closed and
{lean}`f` continuous on {lean}`K` with $`f \le m` on {lean}`frontier K`. Suppose that for every
$`c > m` the bound $`f \le c` on the frontier of the closed superlevel set
$`K' = K \cap \{f \ge c\}` extends to all of $`K'`, knowing that the interior points of $`K'` are
interior points of {lean}`K` at which $`f > m`. Then $`f \le m` on {lean}`K`.

A maximum principle whose hypotheses are needed only at the interior points where $`f > m`
supplies the extension on each $`K'`. -/
theorem le_of_le_frontier_of_forall_inter_preimage_Ici (hK : IsClosed K)
    (hcont : ContinuousOn f K) (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m)
    (H : ∀ c, m < c → IsClosed (K ∩ f ⁻¹' Ici c) →
      (∀ ⦃y⦄, y ∈ interior (K ∩ f ⁻¹' Ici c) → y ∈ interior K ∧ m < f y) →
      (∀ ⦃y⦄, y ∈ frontier (K ∩ f ⁻¹' Ici c) → f y ≤ c) →
      ∀ ⦃x⦄, x ∈ K ∩ f ⁻¹' Ici c → f x ≤ c) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m := by
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hxK' : m + ε ≤ f x
  swap
  · exact (not_le.1 hxK').le
  refine H (m + ε) (by linarith) (hcont.preimage_isClosed_of_isClosed hK isClosed_Ici)
    (fun y hy => ⟨interior_mono inter_subset_left hy, ?_⟩)
    (fun y hy => le_of_mem_frontier_inter_preimage_Ici hK hcont (by linarith) hbdry hy) ⟨hx, hxK'⟩
  have h : m + ε ≤ f y := (interior_subset hy).2
  linarith

end TauCeti
