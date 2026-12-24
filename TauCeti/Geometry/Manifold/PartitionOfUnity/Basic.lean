/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Topology.PartitionOfUnity.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise sums over the finite support of a smooth partition of unity

Two facts about the finite set $`\operatorname{finsupport}(\rho, x)` of indices whose bump does not
vanish at $`x`, for a smooth partition of unity $`\rho`: every such index $`i` has $`x \in U i` for
any cover $`U` to which $`\rho` is subordinate
({forward}`SmoothPartitionOfUnity.IsSubordinate.mem_of_mem_finsupport`), and a weighted sum
$`\sum_{i \in \operatorname{finsupport}(\rho, x)} \rho(i, x) \cdot w(i)` whose summands $`w(i)` all
equal $`v` is $`v` ({forward}`SmoothPartitionOfUnity.sum_finsupport_smul_eq_of_forall_eq`). Together
they collapse the partition-of-unity sums that glue local constructions over the members of a cover.
Both are derived from their counterparts for the underlying {name}`PartitionOfUnity` in
{module}`TauCeti.Topology.PartitionOfUnity.Basic`.
-/

public section

open Set
open scoped ContDiff Manifold

namespace SmoothPartitionOfUnity

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {s : Set M}
  {ρ : SmoothPartitionOfUnity ι I M s} {x : M}

/-- If {lean}`ρ` is subordinate to {lean}`U` and the bump {lean}`ρ i` does not vanish at {lean}`x`,
then {lean}`x ∈ U i`. -/
theorem IsSubordinate.mem_of_mem_finsupport {U : ι → Set M} (hρ : ρ.IsSubordinate U) {i : ι}
    (hi : i ∈ ρ.finsupport x) : x ∈ U i :=
  hρ.toPartitionOfUnity.mem_of_mem_finsupport hi

/-- At a point $`x \in s`, a weighted sum {lean}`∑ i ∈ ρ.finsupport x, ρ i x • w i` whose summands
with $`\rho i x \ne 0` all equal {lean}`v` is {lean}`v`. -/
theorem sum_finsupport_smul_eq_of_forall_eq {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (hx : x ∈ s) {w : ι → A} {v : A} (hw : ∀ i ∈ ρ.finsupport x, w i = v) :
    ∑ i ∈ ρ.finsupport x, ρ i x • w i = v :=
  ρ.toPartitionOfUnity.sum_finsupport_smul_eq_of_forall_eq hx hw

end SmoothPartitionOfUnity

namespace BumpCovering

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {s : Set M}

/-- A {name}`BumpCovering` whose functions are $`C^k` generates a $`C^k` partition of unity. -/
theorem contMDiff_toPartitionOfUnity_of_contMDiff {k : ℕ∞ω} (f : BumpCovering ι M s)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ) k (f i)) (i : ι) :
    ContMDiff I 𝓘(ℝ) k (f.toPartitionOfUnity i) :=
  (hf i).mul <| (contMDiff_finprod_cond fun j _ ↦ contMDiff_const.sub (hf j)) <| by
    simp only [Function.mulSupport_one_sub]
    exact f.locallyFinite

end BumpCovering
