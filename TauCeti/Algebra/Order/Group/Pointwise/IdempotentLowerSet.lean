/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Group.ConvexSubgroup.Basic
public import TauCeti.Algebra.Order.Group.Pointwise.LowerSet

import TauCeti.Order.UpperLower
import scripts.DocRoles

set_option doc.verso true

/-!
# Idempotent lower sets of a linearly ordered group and convex subgroups

Let $`G` be a linearly ordered commutative group. A lower set $`\Lambda` of $`G` is the initial
segment of a cut of $`G`, and the pointwise product of lower sets is the left sum of cuts. For a
convex subgroup $`H` of $`G`, the cut $`H^+` has the initial segment
$`\operatorname{lowerClosure}(H)` and the cut $`H^-` has the initial segment
$`\operatorname{upperClosure}(H)^{\mathsf{c}}`, the elements below every element of $`H`.

Each idempotent lower set $`\Lambda` is one of these two: if $`1 \in \Lambda`, then $`\Lambda = H^+`
for $`H = \{g \mid g \in \Lambda \land g^{-1} \in \Lambda\}`; if $`1 \notin \Lambda`, then
$`\Lambda = H^-` for $`H = \{g \mid g \notin \Lambda \land g^{-1} \notin \Lambda\}`. The converse
needs square roots: $`H^+` is always idempotent, and $`H^-` is idempotent when each element of $`G`
is a square. Without square roots the converse fails: in {lean}`ℤ ×ₗ ℚ` (written additively) the cut
$`H^-` of $`H = \{0\} \times \mathbb{Q}` has the initial segment {forward_lean}`{(m, q) | m ≤ -1}`,
and the sum of this cut with itself has the initial segment {forward_lean}`{(m, q) | m ≤ -2}`.

The edge cases are included: the empty lower set is $`H^-` and the full lower set is $`H^+` for
$`H = \top`.

## Main statements

* {forward}`LowerSet.exists_convexSubgroup_of_isIdempotentElem`: an idempotent lower set is $`H^+`
  or $`H^-` for a convex subgroup $`H`.
* {forward}`LowerSet.isIdempotentElem_iff_exists_convexSubgroup`: if each element of $`G` is a
  square, a lower set is idempotent if and only if it is $`H^+` or $`H^-` for a convex subgroup
  $`H`.

## References

* F.-V. Kuhlmann, *A classification of Artin-Schreier defect extensions and a characterization
  of defectless fields*, Illinois J. Math. 54 (2010), 397-448; arXiv:1003.5639v1, Lemma 2.14 and
  Example 2.15.
-/

public section

open TauCeti

namespace LowerSet

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] {Λ : LowerSet G}

/-- An idempotent lower set of a linearly ordered commutative group that contains $`1` is the
lower closure of a convex subgroup, namely of {lean}`{g | g ∈ Λ ∧ g⁻¹ ∈ Λ}`. -/
theorem exists_convexSubgroup_eq_lowerClosure_of_isIdempotentElem (hΛ : IsIdempotentElem Λ)
    (h1 : (1 : G) ∈ Λ) : ∃ H : ConvexSubgroup G, Λ = lowerClosure (H : Set G) := by
  let S : Submonoid G :=
    { carrier := Λ
      mul_mem' := fun ha hb ↦ by
        rw [← hΛ.eq]
        exact mul_mem_mul ha hb
      one_mem' := h1 }
  let H := ConvexSubgroup.ofSubmonoid S Λ.lower.ordConnected
  -- Membership in `S` is membership in its carrier, by the definition of `S`.
  have hH (x : G) : x ∈ H ↔ x ∈ Λ ∧ x⁻¹ ∈ Λ := ConvexSubgroup.mem_ofSubmonoid
  refine ⟨H, le_antisymm (coe_subset_coe.1 fun x hx ↦ ?_) (lowerClosure_le.2 fun x hx ↦
    ((hH x).1 hx).1)⟩
  rcases le_total x 1 with h | h
  · exact mem_lowerClosure.2 ⟨1, one_mem H, h⟩
  · exact mem_lowerClosure.2 ⟨x, (hH x).2 ⟨hx, Λ.lower (inv_le_one.2 h) h1⟩, le_rfl⟩

/-- An idempotent lower set of a linearly ordered commutative group that does not contain $`1` is
the largest lower set disjoint from a convex subgroup, namely from {lean}`{g | g ∉ Λ ∧ g⁻¹ ∉ Λ}`. -/
theorem exists_convexSubgroup_eq_compl_upperClosure_of_isIdempotentElem
    (hΛ : IsIdempotentElem Λ) (h1 : (1 : G) ∉ Λ) :
    ∃ H : ConvexSubgroup G, Λ = (upperClosure (H : Set G)).compl := by
  let S : Submonoid G :=
    { carrier := (Λ : Set G)ᶜ
      mul_mem' := mul_notMem_of_isIdempotentElem hΛ
      one_mem' := h1 }
  let H := ConvexSubgroup.ofSubmonoid S Λ.lower.compl.ordConnected
  -- Membership in `S` is membership in its carrier, by the definition of `S`.
  have hH (x : G) : x ∈ H ↔ x ∉ Λ ∧ x⁻¹ ∉ Λ := ConvexSubgroup.mem_ofSubmonoid
  refine ⟨H, LowerSet.ext (Set.ext fun x ↦ ?_)⟩
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_compl_upperClosure_iff_forall_lt]
  refine ⟨fun hx h hh ↦ lt_of_not_ge fun hhx ↦ ((hH h).1 hh).1 (Λ.lower hhx hx), fun hx ↦ ?_⟩
  by_contra hxΛ
  have hx1 : x < 1 := hx 1 (one_mem H)
  have hxinv : x⁻¹ ∉ Λ := fun h ↦ h1 (Λ.lower (one_lt_inv.2 hx1).le h)
  exact (hx x ((hH x).2 ⟨hxΛ, hxinv⟩)).false

/-- *Kuhlmann, Lemma 2.14, one direction.* Every idempotent lower set of a linearly ordered
commutative group is $`H^+ = \operatorname{lowerClosure}(H)` or
$`H^- = \operatorname{upperClosure}(H)^{\mathsf{c}}` for a convex subgroup $`H`. -/
theorem exists_convexSubgroup_of_isIdempotentElem (hΛ : IsIdempotentElem Λ) :
    ∃ H : ConvexSubgroup G, Λ = lowerClosure (H : Set G) ∨
      Λ = (upperClosure (H : Set G)).compl := by
  by_cases h1 : (1 : G) ∈ Λ
  · obtain ⟨H, hH⟩ := exists_convexSubgroup_eq_lowerClosure_of_isIdempotentElem hΛ h1
    exact ⟨H, Or.inl hH⟩
  · obtain ⟨H, hH⟩ := exists_convexSubgroup_eq_compl_upperClosure_of_isIdempotentElem hΛ h1
    exact ⟨H, Or.inr hH⟩

/-- *Kuhlmann, Lemma 2.14.* If each element of a linearly ordered commutative group {lean}`G` is a
square, for instance if {lean}`G` is divisible, then a lower set of {lean}`G` is idempotent if and
only if it is $`H^+ = \operatorname{lowerClosure}(H)` or
$`H^- = \operatorname{upperClosure}(H)^{\mathsf{c}}` for a convex subgroup $`H`. -/
theorem isIdempotentElem_iff_exists_convexSubgroup (hG : ∀ x : G, IsSquare x) :
    IsIdempotentElem Λ ↔
      ∃ H : ConvexSubgroup G, Λ = lowerClosure (H : Set G) ∨
        Λ = (upperClosure (H : Set G)).compl := by
  refine ⟨exists_convexSubgroup_of_isIdempotentElem, ?_⟩
  rintro ⟨H, rfl | rfl⟩
  · exact isIdempotentElem_lowerClosure H
  · exact isIdempotentElem_compl_upperClosure hG H

end LowerSet
