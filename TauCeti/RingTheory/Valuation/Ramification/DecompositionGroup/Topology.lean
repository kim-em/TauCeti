/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import TauCeti.Topology.Algebra.MulAction.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Closedness of decomposition and inertia groups at a place of a fixed closure

Let a topological group $`\Gamma` act continuously on a field $`\Omega` with the discrete topology,
and let $`A` be a valuation subring of $`\Omega`. For a topological group, continuity of the action
is equivalent to every point stabiliser being open ({name}`continuousSMul_iff_stabilizer_isOpen`);
this does not make the decomposition group open. The decomposition group of $`A`, the set of
Frobenius elements for any $`q` at $`A`, and the inertia group of $`A` are closed in $`\Gamma`.
Closedness of these subgroups is what makes the corresponding quotients of $`\Gamma` Hausdorff.

## Main results

* {forward}`ValuationSubring.isClosed_decompositionGroup`: the decomposition group is closed; it is
  the stabiliser of the set $`A` ({name}`MulAction.isClosed_stabilizer_set`).
* {forward}`ValuationSubring.isClosed_setOfPred_isFrob`: the Frobenius elements for $`q` form a
  closed set.
* {forward}`ValuationSubring.isClosed_inertiaGroup`: the inertia group is closed.

## Provenance

the source's lemma that the decomposition group is closed and the source's lemma that the inertia
group is closed in
[grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean][DecompositionCyclotomic] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[DecompositionCyclotomic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω) [TopologicalSpace Γ] [TopologicalSpace Ω] [DiscreteTopology Ω]
  [ContinuousSMul Γ Ω]

/-- *The decomposition group is closed* when {lean}`Γ` acts continuously on the discrete {lean}`Ω`.
-/
instance isClosed_decompositionGroup : IsClosed (A.decompositionGroup Γ : Set Γ) := by
  rw [decompositionGroup_eq_stabilizer_coe]
  exact MulAction.isClosed_stabilizer_set (isClopen_discrete _)

/-- *The Frobenius elements for {lean}`q` form a closed set* when {lean}`Γ` acts continuously on the
discrete {lean}`Ω`. -/
theorem isClosed_setOfPred_isFrob (q : ℕ) : IsClosed {σ : Γ | A.IsFrob Γ q σ} := by
  have : {σ : Γ | A.IsFrob Γ q σ} = (A.decompositionGroup Γ : Set Γ) ∩
      ⋂ x ∈ A, (fun σ : Γ ↦ σ • x) ⁻¹' {y | y - x ^ q ∈ A.nonunits} := by
    ext σ
    simp [isFrob_iff]
  rw [this]
  exact (isClosed_decompositionGroup Γ A).inter (isClosed_biInter fun x _ ↦
    (isClosed_discrete _).preimage (by fun_prop))

/-- *The inertia group is closed* when {lean}`Γ` acts continuously on the discrete {lean}`Ω`. -/
instance isClosed_inertiaGroup : IsClosed (A.inertiaGroup Γ : Set Γ) := by
  have h : (A.inertiaGroup Γ : Set Γ) = {σ : Γ | A.IsFrob Γ 1 σ} :=
    Set.ext fun _ ↦ mem_inertiaGroup_iff Γ A
  rw [h]
  exact isClosed_setOfPred_isFrob Γ A 1

end ValuationSubring
