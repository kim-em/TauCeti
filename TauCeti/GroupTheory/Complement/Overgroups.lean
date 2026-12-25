/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.Algebra.Group.Subgroup.ModularLaw
public import TauCeti.Algebra.Group.Subgroup.Normalizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Subgroups containing a complement of a normal subgroup

Let $`N` be a normal subgroup of a group $`G` and $`D` a complement of $`N`, so that every element
of $`G` is a unique product $`n \cdot d` with $`n \in N` and $`d \in D`. A subgroup $`L` of $`G`
containing $`D` is determined by its intersection with $`N`: by Dedekind's modular law
$`L = (L \sqcap N) \sqcup D`. The intersection is a subgroup of $`N` normalized by $`D`, and every
subgroup $`M` of $`N` normalized by $`D` arises, from $`L = M \sqcup D`. The subgroups of $`G`
containing $`D` therefore correspond to the subgroups of $`N` that are invariant under conjugation
by $`D`, and the correspondence preserves inclusion.

For a group acting on a set with a regular normal subgroup $`N`, the stabilizer of a point is a
complement of $`N`, and the subgroups containing a point stabilizer are the stabilizers of the
blocks through that point; this is how the correspondence is applied.

## Main definitions

* {forward}`Subgroup.IsComplement'.invariantSubgroupOrderIsoIci`: the order isomorphism from the
  subgroups of $`N` closed under conjugation by the elements of $`D` to the subgroups of $`G`
  containing $`D`.

## Main results

* {forward}`Subgroup.IsComplement'.coe_invariantSubgroupOrderIsoIci_apply`,
  {forward}`Subgroup.IsComplement'.coe_invariantSubgroupOrderIsoIci_symm_apply`: the correspondence
  sends $`M` to $`M \sqcup D`, and its inverse sends $`L` to $`L \sqcap N`, as a subgroup of $`N`.

The two halves of the bijection are {name}`Subgroup.map_subtype_sup_subgroupOf_of_disjoint` and
{name}`Subgroup.subgroupOf_map_subtype_sup_of_mul_eq_univ`, and the condition on $`M` is the
pointwise form of $`D \le \operatorname{normalizer}(M)` given by
{name}`Subgroup.le_normalizer_map_subtype_iff`.

The two halves have additive versions. The correspondence itself is stated with
{name}`MulAut.conjNormal`, which has no additive counterpart in Mathlib, and has none.

## References

* P. J. Cameron, _Permutation Groups_, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7, for the subgroups of a regular normal subgroup invariant under a
  point stabilizer.
* J. D. Dixon and B. Mortimer, _Permutation Groups_, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

namespace Subgroup

namespace IsComplement'

variable {G : Type*} [Group G] {N D : Subgroup G} [N.Normal]

/-- For a normal subgroup {lean}`N` of {lean}`G` with a complement {lean}`D`, the subgroups of
{lean}`N` closed under conjugation by the elements of {lean}`D` correspond to the subgroups of
{lean}`G` containing {lean}`D`: a subgroup $`M` of {lean}`N` goes to $`M \sqcup D`, and a subgroup
$`L` containing {lean}`D` goes back to $`L \sqcap N`. -/
def invariantSubgroupOrderIsoIci (h : N.IsComplement' D) :
    {M : Subgroup N // ∀ g ∈ D, ∀ m ∈ M, MulAut.conjNormal g m ∈ M} ≃o Set.Ici D :=
  Equiv.toOrderIso
    { toFun M := ⟨M.val.map N.subtype ⊔ D, Set.mem_Ici.mpr le_sup_right⟩
      invFun L := ⟨L.val.subgroupOf N, fun g hg m hm ↦ mem_subgroupOf.mpr <| by
        rw [MulAut.conjNormal_apply]
        exact mul_mem (mul_mem (L.property hg) (mem_subgroupOf.mp hm)) (inv_mem (L.property hg))⟩
      left_inv M := Subtype.ext <| map_subtype_sup_subgroupOf_of_disjoint h.disjoint
        (le_normalizer_map_subtype_iff.mpr M.property)
      right_inv L := Subtype.ext (subgroupOf_map_subtype_sup_of_mul_eq_univ h.mul_eq L.property) }
    (fun _ _ hM ↦ Subtype.mk_le_mk.mpr (sup_le_sup_right (map_mono (Subtype.coe_le_coe.mpr hM)) D))
    (fun _ _ hL ↦ Subtype.mk_le_mk.mpr (subgroupOf_mono N (Subtype.coe_le_coe.mpr hL)))

/-- The correspondence sends a subgroup {lean}`M` of {lean}`N` closed under conjugation by the
elements of the complement {lean}`D` to $`M \sqcup D`. -/
@[simp]
theorem coe_invariantSubgroupOrderIsoIci_apply (h : N.IsComplement' D)
    (M : {M : Subgroup N // ∀ g ∈ D, ∀ m ∈ M, MulAut.conjNormal g m ∈ M}) :
    (h.invariantSubgroupOrderIsoIci M : Subgroup G) = M.val.map N.subtype ⊔ D :=
  (rfl)

/-- The inverse correspondence sends a subgroup {lean}`L` containing the complement {lean}`D` to
$`L \sqcap N`, as a subgroup of {lean}`N`. -/
@[simp]
theorem coe_invariantSubgroupOrderIsoIci_symm_apply (h : N.IsComplement' D) (L : Set.Ici D) :
    (h.invariantSubgroupOrderIsoIci.symm L : Subgroup N) = L.val.subgroupOf N :=
  (rfl)

end IsComplement'

end Subgroup
