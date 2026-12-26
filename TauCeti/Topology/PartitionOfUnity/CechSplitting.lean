/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting Čech cocycles with a partition of unity

Let $`\rho` be a partition of unity of $`s` subordinate to $`U`, and let $`\xi i j` satisfy the
twisted cocycle relation $`\xi i j + \psi i j \cdot \xi j k = \xi i k` on $`U i \cap U j \cap U k`,
for arbitrary overlap scalars $`\psi i j` (the untwisted case is $`\psi = 1`). Then
$`g i = -\sum_k \rho k \cdot \xi i k` splits it: $`\xi i j = \psi i j \cdot g j - g i` on
$`s \cap U i \cap U j`
({forward}`PartitionOfUnity.IsSubordinate.eq_finsum_smul_sub_smul_finsum_smul`). Being a convex
combination, $`\sum_k \rho k \cdot \xi i k` is bounded by any common bound of the $`\xi i k`
({forward}`PartitionOfUnity.IsSubordinate.norm_finsum_smul_le`), whatever the size of $`\psi`.

This is the pointwise algebra behind the vanishing of degree one Čech cohomology of fine
sheaves, used for sheaves of smooth sections of line bundles on a Riemann surface in Forster,
_Lectures on Riemann Surfaces_, §14.7.

## References

* O. Forster, _Lectures on Riemann Surfaces_, §14.
-/

public section

open Function

namespace PartitionOfUnity.IsSubordinate

variable {ι X : Type*} [TopologicalSpace X] {s : Set X} {ρ : PartitionOfUnity ι X s}
  {U : ι → Set X}

/-- For a partition of unity {lean}`ρ` of {lean}`s` subordinate to {lean}`U` and a point $`x \in s`,
if $`\|g i x\| \le C` whenever $`x \in U i`, then {lean}`‖∑ᶠ i, ρ i x • g i x‖ ≤ C`. -/
theorem norm_finsum_smul_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (hρ : ρ.IsSubordinate U) {g : ι → X → F} {C : ℝ} {x : X}
    (hxs : x ∈ s) (hC : ∀ i, x ∈ U i → ‖g i x‖ ≤ C) : ‖∑ᶠ i, ρ i x • g i x‖ ≤ C :=
  mem_closedBall_zero_iff.1 <| ρ.finsum_smul_mem_convex hxs
    (fun i hi ↦ mem_closedBall_zero_iff.2 (hC i (hρ i (subset_tsupport _ hi))))
    (convex_closedBall 0 C)

/-- For a partition of unity {lean}`ρ` of {lean}`s` subordinate to {lean}`U` and a family
{lean}`ξ i j` satisfying the twisted cocycle relation $`\xi i j + \psi i j \cdot \xi j k = \xi i k`
on triple intersections, the functions $`g i = -\sum_k \rho k \cdot \xi i k` satisfy
$`\xi i j = \psi i j \cdot g j - g i` on {lean}`s ∩ U i ∩ U j`. No condition on the overlap scalars
{lean}`ψ` is needed. -/
theorem eq_finsum_smul_sub_smul_finsum_smul {R F : Type*} [AddCommGroup F] [Module ℝ F]
    [DistribSMul R F] [SMulCommClass ℝ R F] (hρ : ρ.IsSubordinate U) {ψ : ι → ι → X → R}
    {ξ : ι → ι → X → F}
    (hcocycle : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ξ i j x + ψ i j x • ξ j k x = ξ i k x)
    {i j : ι} {x : X} (hxs : x ∈ s) (hx : x ∈ U i ∩ U j) :
    ξ i j x = (∑ᶠ k, ρ k x • ξ i k x) - ψ i j x • ∑ᶠ k, ρ k x • ξ j k x := by
  have hfin : (support fun k ↦ ρ k x).Finite := ρ.locallyFinite.point_finite x
  have hfin' (l : ι) : (support fun k ↦ ρ k x • ξ l k x).Finite :=
    hfin.subset fun k hk ↦ left_ne_zero_of_smul hk
  have hfin'' : (support fun k ↦ ψ i j x • ρ k x • ξ j k x).Finite :=
    (hfin' j).subset fun k hk h ↦ hk (by simp only [h, smul_zero])
  rw [smul_finsum' _ (hfin' j), ← finsum_sub_distrib (hfin' i) hfin'']
  have hterm : ∀ k, ρ k x • ξ i k x - ψ i j x • ρ k x • ξ j k x = ρ k x • ξ i j x := fun k ↦ by
    by_cases hk : ρ k x = 0
    · simp [hk]
    · have hxk : x ∈ U k := hρ k (subset_tsupport _ hk)
      rw [← smul_comm (ρ k x), ← smul_sub, ← hcocycle i j k x ⟨hx, hxk⟩, add_sub_cancel_right]
  simp_rw [hterm, ← finsum_smul, ρ.sum_eq_one hxs, one_smul]

end PartitionOfUnity.IsSubordinate
