/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizers of finite-dimensional subspaces

Let a group $`\alpha` act on a vector space $`V` over a division ring $`K` by $`K`-linear maps.
Under Mathlib's pointwise action of $`\alpha` on the {name}`Submodule`s of $`V`, the stabilizer
of a subspace $`S` consists of the $`g` with $`g \cdot S = S`. When $`S` is finite-dimensional,
the inclusion
$`g \cdot S \le S` already forces equality, since $`g` acts by a linear automorphism and so
$`g \cdot S` has the same dimension as $`S`. Thus $`g` stabilizes $`S` exactly when it maps every
vector of $`S` into $`S`.

This is the criterion that makes the normalizer $`\{g \mid g S g^{-1} \subseteq S\}` of a
finite-dimensional subspace $`S` of an algebra a subgroup of its units, through the conjugation
action $`\operatorname{ConjAct}(A^\times)`; an infinite-dimensional subspace can be mapped strictly
into itself, as the shift $`e_i \mapsto e_{i+1}` maps the span of $`\{e_i : i \ge 0\}` in a space
with basis $`(e_i)_{i \in \mathbb{Z}}`.

## Main results

* {forward}`Submodule.pointwise_smul_eq_of_le`: if $`g \cdot S \le S` for finite-dimensional $`S`,
  then $`g \cdot S = S`.
* {forward}`Submodule.mem_stabilizer_iff_pointwise_smul_le`,
  {forward}`Submodule.mem_stabilizer_iff_forall_smul_mem`: $`g` stabilizes a finite-dimensional $`S`
  exactly when $`g \cdot S \le S`, that is, when $`g \cdot x \in S` for every $`x \in S`.
-/

public section

open Pointwise

namespace Submodule

variable {α K V : Type*} [Group α] [DivisionRing K] [AddCommGroup V] [Module K V]
  [DistribMulAction α V] [SMulCommClass α K V] {S : Submodule K V} {g : α}

/-- A group element mapping a finite-dimensional subspace into itself maps it onto itself: the
image has the same dimension. -/
theorem pointwise_smul_eq_of_le [FiniteDimensional K S] (h : g • S ≤ S) : g • S = S := by
  have he : (DistribMulAction.toLinearEquiv K V g : V →ₗ[K] V) = DistribSMul.toLinearMap K V g :=
    LinearMap.ext fun x ↦ by
      rw [LinearEquiv.coe_toLinearMap, DistribMulAction.toLinearEquiv_apply,
        DistribSMul.toLinearMap_apply]
  refine eq_of_le_of_finrank_eq h ?_
  rw [pointwise_smul_def, ← he]
  exact (DistribMulAction.toLinearEquiv K V g).finrank_map_eq S

/-- A group element stabilizes a finite-dimensional subspace exactly when it maps the subspace
into itself. -/
theorem mem_stabilizer_iff_pointwise_smul_le [FiniteDimensional K S] :
    g ∈ MulAction.stabilizer α S ↔ g • S ≤ S := by
  rw [MulAction.mem_stabilizer_iff]
  exact ⟨le_of_eq, pointwise_smul_eq_of_le⟩

/-- A group element stabilizes a finite-dimensional subspace exactly when it maps every vector of
the subspace into the subspace. -/
theorem mem_stabilizer_iff_forall_smul_mem [FiniteDimensional K S] :
    g ∈ MulAction.stabilizer α S ↔ ∀ x ∈ S, g • x ∈ S := by
  rw [mem_stabilizer_iff_pointwise_smul_le, ← SetLike.coe_subset_coe, coe_pointwise_smul,
    Set.smul_set_subset_iff]
  simp only [SetLike.mem_coe]

end Submodule
