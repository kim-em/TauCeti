/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
import scripts.DocRoles

set_option doc.verso true

/-!
# The neighbourhood basis of a submodules basis, and when two of them agree

Mathlib's {name}`SubmodulesBasis` $`B` turns a family
$`B : \iota \to \operatorname{Submodule}(R, M)` into a topology on $`M`,
{name}`SubmodulesBasis.topology`, by routing the family through
{name}`SubmodulesBasis.toModuleFilterBasis`. That route leaves the neighbourhoods of $`0` indexed by
_sets_ $`U` carrying a proof $`\exists i,\ U = B(i)` rather than by $`\iota`. This file adds the
$`\iota`-indexed form, which Mathlib already has one level down for subgroups as
{name}`RingSubgroupsBasis.hasBasis_nhds_zero`, and the comparison it makes routine: two submodule
bases on the same module induce the same topology exactly when they are mutually cofinal.

Neither statement mentions anything beyond {name}`SubmodulesBasis`, so both live in that namespace
rather than in a TauCeti one.

## Main results

* {forward}`SubmodulesBasis.hasBasis_nhds_zero`: the family is itself a neighbourhood basis at $`0`
  for the topology it induces — a set is a neighbourhood of $`0` exactly when it contains some
  $`B(i)`.
* {forward}`SubmodulesBasis.topology_eq_iff`: two submodule bases, possibly over different scalar
  rings, induce the same topology if and only if they are mutually cofinal.

## References

* Mathlib's {module}`Mathlib.Topology.Algebra.Nonarchimedean.Bases`, whose
  {name}`RingSubgroupsBasis.hasBasis_nhds_zero` the first result mirrors.
-/

public section

namespace SubmodulesBasis

variable {ι ι' R R' M : Type*} [CommRing R] [TopologicalSpace R] [CommRing R']
  [TopologicalSpace R'] [AddCommGroup M] [Module R M] [Module R' M]
  {B : ι → Submodule R M} {B' : ι' → Submodule R' M}

/-- *The family is a neighbourhood basis at $`0`*, indexed by {lean}`ι`: a set is a neighbourhood of
$`0` for the induced topology exactly when it contains some $`B(i)`.

Mathlib reaches the same filter only through {name}`SubmodulesBasis.toModuleFilterBasis`, whose
basis is indexed by the sets $`U` with $`\exists i,\ U = B(i)`; this is the {lean}`ι`-indexed form,
mirroring {name}`RingSubgroupsBasis.hasBasis_nhds_zero`. -/
theorem hasBasis_nhds_zero [Nonempty ι] (hB : SubmodulesBasis B) :
    (@nhds M hB.topology 0).HasBasis (fun _ : ι ↦ True) fun i ↦ (B i : Set M) :=
  hB.toModuleFilterBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.to_hasBasis
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, trivial, subset_rfl⟩)
    (fun i _ ↦ ⟨B i, ⟨i, rfl⟩, subset_rfl⟩)

/-- *Submodule bases induce the same topology exactly when they are mutually cofinal*: every $`B(i)`
contains some $`B'(j)` and every $`B'(j)` contains some $`B(i)`. Both families are neighbourhood
bases at $`0` of additive group topologies, so equal topologies amount to equal neighbourhood
filters at $`0`, which is mutual cofinality.

The two families may be submodules over different scalar rings {lean}`R` and {lean}`R'`: only their
underlying sets in {lean}`M` are compared. No relation between the index types is needed, and
neither family need be antitone. -/
theorem topology_eq_iff [Nonempty ι] [Nonempty ι'] (hB : SubmodulesBasis B)
    (hB' : SubmodulesBasis B') : hB.topology = hB'.topology ↔
      (∀ j, ∃ i, (B i : Set M) ⊆ B' j) ∧ ∀ i, ∃ j, (B' j : Set M) ⊆ B i := by
  rw [IsTopologicalAddGroup.ext_iff inferInstance inferInstance, le_antisymm_iff,
    hB.hasBasis_nhds_zero.le_basis_iff hB'.hasBasis_nhds_zero,
    hB'.hasBasis_nhds_zero.le_basis_iff hB.hasBasis_nhds_zero]
  simp only [forall_const, true_and]

end SubmodulesBasis
