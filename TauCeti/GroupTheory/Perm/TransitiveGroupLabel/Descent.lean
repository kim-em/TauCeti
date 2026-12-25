/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Perm.Basic
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Perm.PermCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# Completeness of a list of transitive groups by descent

To show that a list $`\mathcal{R}` of transitive subgroups of {forward_lean}`Equiv.Perm α`
represents every transitive subgroup up to conjugacy, it suffices to look at maximal subgroups. If
$`\top \in \mathcal{R}` and, for every member $`R` of $`\mathcal{R}`, every maximal subgroup of $`R`
acting transitively on $`\alpha` is conjugate to a member of $`\mathcal{R}`, then every transitive
subgroup is conjugate to a member of $`\mathcal{R}`
({forward}`TauCeti.exists_map_conj_mem_of_isPretransitive`). Indeed a transitive subgroup lies in a
conjugate of {forward_lean}`(⊤ : Subgroup (Equiv.Perm α))`; if it is properly contained in a
conjugate of a member $`R`, it lies in a maximal subgroup of that conjugate, which is still
transitive and is conjugate to a member of smaller order. This is
{name}`Subgroup.exists_map_conj_mem_of_forall_covBy` for the property of being transitive.

For instance, in degree three $`\mathcal{R} = \{S_3, A_3\}` satisfies the hypothesis, since the
maximal subgroups of order two of $`S_3` fix a point and the trivial maximal subgroup of $`A_3` is
not transitive. In degree four $`\{S_4, A_4, D_4, C_4\}` does not: the normal Klein four-group is a
transitive maximal subgroup of $`A_4` and of $`D_4` conjugate to no member.

The other half of a classification, that distinct members of $`\mathcal{R}` are not conjugate, is
checked on invariants of conjugacy classes of subgroups of {forward_lean}`Equiv.Perm α`. Since
conjugation by $`\tau` is {forward_lean}`(τ : Equiv.Perm α).permCongrHom`
({name}`Equiv.conj_eq_permCongrHom`), the order
({name}`Subgroup.card_map_of_injective`), parity
({name}`Equiv.map_permCongrHom_le_alternatingGroup_iff`) and primitivity
({name}`Equiv.isPreprimitive_map_permCongrHom_iff`) are invariants. So is the number of elements of
each cycle type, since conjugate subgroups are almost conjugate
({name (scope := "TauCeti.GroupTheory.AlmostConjugate")}`Subgroup.almostConjugate_conj_smul`) and
almost-conjugacy in {forward_lean}`Equiv.Perm α` is equality of these numbers
({name (scope := "TauCeti.GroupTheory.AlmostConjugate")}`Subgroup.almostConjugate_iff_forall_natCard_cycleType_eq`).

## Main results

* {forward}`TauCeti.exists_map_conj_mem_of_isPretransitive`: completeness by descent through
  transitive maximal subgroups.

## References

* J. H. Conway, A. Hulpke and J. McKay, _On transitive permutation groups_, LMS J. Comput. Math.
  1 (1998), 1–8.
-/

public section

open Equiv MulAction

namespace TauCeti

variable {α : Type*} [Finite α]

/-- *Completeness by descent through transitive maximal subgroups.* Let {lean}`𝓡` be a family of
subgroups of {lean}`Equiv.Perm α` containing {forward_lean}`(⊤ : Subgroup (Equiv.Perm α))`, such
that for every member $`R` of {lean}`𝓡`, every maximal subgroup of $`R` acting transitively on
{lean}`α` is conjugate to a member of {lean}`𝓡`. Then every transitive subgroup of
{lean}`Equiv.Perm α` is conjugate to a member of {lean}`𝓡`. -/
theorem exists_map_conj_mem_of_isPretransitive {𝓡 : Set (Subgroup (Perm α))} (htop : ⊤ ∈ 𝓡)
    (h𝓡 : ∀ R ∈ 𝓡, ∀ M : Subgroup (Perm α), M ⋖ R → IsPretransitive M α →
      ∃ τ : Perm α, M.map (MulAut.conj τ).toMonoidHom ∈ 𝓡)
    {G : Subgroup (Perm α)} (hG : IsPretransitive G α) :
    ∃ τ : Perm α, G.map (MulAut.conj τ).toMonoidHom ∈ 𝓡 := by
  refine Subgroup.exists_map_conj_mem_of_forall_covBy (P := fun H ↦ IsPretransitive H α)
    (fun H K hHK hH ↦ ⟨fun x y ↦ ?_⟩) (fun τ H hH ↦ ?_) htop h𝓡 hG
  · obtain ⟨g, hg⟩ := hH.exists_smul_eq x y
    exact ⟨Subgroup.inclusion hHK g, hg⟩
  · rwa [conj_eq_permCongrHom, isPretransitive_map_permCongrHom_iff]

end TauCeti
