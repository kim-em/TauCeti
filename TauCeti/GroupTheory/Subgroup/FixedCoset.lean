/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
import scripts.DocRoles

set_option doc.verso true

/-!
# Cosets fixed by a subgroup

Let $`P \le H` be subgroups of a group $`G` with $`P` finite. The subgroup $`P` acts on the cosets
$`H/P` by left multiplication, and a coset $`hP` is fixed exactly when $`h` normalizes $`P`
({forward}`Subgroup.mem_fixedPoints_quotient_subgroupOf_iff_mem_normalizer`). This is the relative
form of Mathlib's {name}`Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer`, the case
$`H = G`. So the fixed cosets are exactly the image of the cosets of $`P` in
$`N_H(P) = H \cap N_G(P)`
({forward}`Subgroup.range_quotientSubgroupOfEmbeddingOfLE_inf_normalizer`).
-/

public section

open MulAction

namespace Subgroup

variable {G : Type*} [Group G] {P H : Subgroup G} [Finite P]

/-- *The cosets fixed by {lean}`P`.* For $`P \le H` with {lean}`P` finite, the coset $`hP \in H/P`
is fixed by left multiplication by {lean}`P` exactly when {lean}`h` normalizes {lean}`P`. -/
theorem mem_fixedPoints_quotient_subgroupOf_iff_mem_normalizer (hPH : P ≤ H) (h : H) :
    (h : H ⧸ P.subgroupOf H) ∈ fixedPoints (P.subgroupOf H) (H ⧸ P.subgroupOf H) ↔
      (h : G) ∈ normalizer (P : Set G) := by
  have : Finite (P.subgroupOf H : Set H) := Finite.of_equiv _ (subgroupOfEquivOfLe hPH).symm.toEquiv
  rw [Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer, ← subgroupOf_normalizer_eq hPH,
    mem_subgroupOf]

/-- *The fixed cosets come from the normalizer.* For $`P \le H` with {lean}`P` finite, the cosets in
$`H/P` fixed by {lean}`P` are the images of the cosets in $`N_H(P)/P`, where
$`N_H(P) = H \cap N_G(P)`. -/
theorem range_quotientSubgroupOfEmbeddingOfLE_inf_normalizer (hPH : P ≤ H) :
    Set.range (quotientSubgroupOfEmbeddingOfLE P (inf_le_left : H ⊓ normalizer (P : Set G) ≤ H)) =
      fixedPoints (P.subgroupOf H) (H ⧸ P.subgroupOf H) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [mem_fixedPoints_quotient_subgroupOf_iff_mem_normalizer hPH]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun hh => ⟨(⟨h, h.property, hh⟩ : ↥(H ⊓ normalizer (P : Set G))),
      quotientSubgroupOfEmbeddingOfLE_apply_mk _ _ _⟩⟩
    induction n using QuotientGroup.induction_on with
    | H n =>
      rw [quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq, mem_subgroupOf,
        coe_mul, coe_inv, coe_inclusion] at hn
      simpa using mul_mem n.property.2 (le_normalizer hn)

end Subgroup
