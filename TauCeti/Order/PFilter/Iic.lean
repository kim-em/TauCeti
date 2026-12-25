/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Defs
public import TauCeti.Order.PFilter
public import TauCeti.Order.PFilter.Generic
public import TauCeti.Order.PFilter.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Filters and genericity below a condition

Let $`P` be a preorder, thought of as a preorder of forcing conditions in which smaller conditions
are stronger, and let $`p : P`. The _restriction of $`P` below $`p`_ is the subtype {name}`Set.Iic`
$`p` of conditions $`q \le p`, with the inherited order; it has $`p` as a weakest condition. This
file shows that forcing with {name}`Set.Iic` $`p` is forcing with $`P` below $`p`:

* two conditions below $`p` are compatible in {name}`Set.Iic` $`p` exactly when they are compatible
  in $`P`;
* a set of conditions is dense below $`p` exactly when its members below $`p` form a dense subset
  of {name}`Set.Iic` $`p`;
* the filters of {name}`Set.Iic` $`p` correspond to the filters of $`P` containing $`p`, a filter
  $`F` going to its members below $`p` and a filter $`G` of {name}`Set.Iic` $`p` going to its upward
  closure in $`P` ({forward}`Order.PFilter.orderIsoIic`);
* under this correspondence, a filter containing $`p` is generic for the dense sets of $`P` exactly
  when its restriction is generic for the dense sets of {name}`Set.Iic` $`p`.

The last point rests on the locality of genericity: a filter containing $`p` meets every dense set
exactly when it meets every set dense below $`p`
({forward}`Order.PFilter.isGeneric_setOf_isCoinitialFor_Iic_iff`). A set $`D` dense below $`p` is
not dense in general, but adding to it the conditions incompatible with $`p` makes it dense, and a
filter containing $`p` can only meet the enlarged set inside $`D`.

## Main declarations

* {forward}`Set.Iic.exists_le_le_iff`: compatibility below $`p` is compatibility in $`P`.
* {forward}`Set.Iic.isCoinitial_preimage_val_iff`, {forward}`Set.Iic.isCoinitial_iff`: density in
  {name}`Set.Iic` $`p` is density below $`p`.
* {forward}`Order.PFilter.orderIsoIic`: the order isomorphism between the filters of $`P` containing
  $`p` and the filters of {name}`Set.Iic` $`p`.
* {forward}`Order.PFilter.isGeneric_orderIsoIic_iff`,
  {forward}`Order.PFilter.isGeneric_orderIsoIic_preimage_iff`: genericity of the restriction of a
  filter, for tests below $`p` and for lower sets of $`P`.
* {forward}`Order.PFilter.isGeneric_setOf_isCoinitialFor_Iic_iff`: a filter containing $`p` is
  generic for the dense sets exactly when it is generic for the sets dense below $`p`.
* {forward}`Order.PFilter.isGeneric_orderIsoIic_setOf_isCoinitial_iff`: a filter containing $`p` is
  generic for the dense sets of $`P` exactly when its restriction is generic for the dense sets of
  {name}`Set.Iic` $`p`.

## References

* Kenneth Kunen, _Set Theory: An Introduction to Independence Proofs_, North-Holland (1980),
  Chapter VII, §2 (dense sets below a condition and generic filters through it).
* Thomas Jech, _Set Theory_, third millennium edition, Springer (2003), Chapter 14.
-/

public section

open Set

variable {P : Type*} [Preorder P] {p : P}

namespace Set.Iic

/-- Two conditions below {lean}`p` have a common strengthening below {lean}`p` exactly when they
have one in {lean}`P`. -/
theorem exists_le_le_iff {a b : Iic p} :
    (∃ r : Iic p, r ≤ a ∧ r ≤ b) ↔ ∃ r : P, r ≤ a ∧ r ≤ b :=
  ⟨fun ⟨r, hra, hrb⟩ ↦ ⟨r, Subtype.coe_le_coe.2 hra, Subtype.coe_le_coe.2 hrb⟩,
    fun ⟨r, hra, hrb⟩ ↦ ⟨⟨r, hra.trans a.property⟩, Subtype.coe_le_coe.1 hra,
      Subtype.coe_le_coe.1 hrb⟩⟩

/-- A set {lean}`D` of conditions is dense below {lean}`p` exactly when its members below {lean}`p`
form a dense subset of {lean}`Set.Iic p`. -/
theorem isCoinitial_preimage_val_iff {D : Set P} :
    IsCoinitial (Subtype.val ⁻¹' D : Set (Iic p)) ↔ IsCoinitialFor (Iic p) D := by
  refine ⟨fun h q hq ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨r, hr, hrq⟩ := h ⟨q, hq⟩
    exact ⟨r, hr, Subtype.coe_le_coe.2 hrq⟩
  · obtain ⟨d, hd, hdq⟩ := h q.property
    exact ⟨⟨d, hdq.trans q.property⟩, hd, Subtype.coe_le_coe.1 hdq⟩

/-- A set of conditions below {lean}`p` is dense in {lean}`Set.Iic p` exactly when it is dense below
{lean}`p` as a set of conditions of {lean}`P`. -/
theorem isCoinitial_iff {D : Set (Iic p)} :
    IsCoinitial D ↔ IsCoinitialFor (Iic p) (Subtype.val '' D) := by
  rw [← isCoinitial_preimage_val_iff, Subtype.val_injective.preimage_image]

end Set.Iic

namespace Order.PFilter

/-- Each member of a filter containing {lean}`p` lies above a member of the filter below {lean}`p`:
the local range condition for the inclusion of {lean}`Set.Iic p` into {lean}`P`. -/
private theorem exists_val_mem_and_le {F : PFilter P} (hp : p ∈ F) (q : P) (hq : q ∈ F) :
    ∃ r : Iic p, (r : P) ∈ F ∧ (r : P) ≤ q :=
  let ⟨c, hc, hcq, hcp⟩ := F.directed q hq p hp
  ⟨⟨c, hcp⟩, hc, hcq⟩

/-- *Restriction below a condition.* The filters of {lean}`P` containing {lean}`p` correspond to the
filters of {lean}`Set.Iic p`: a filter $`F` containing {lean}`p` goes to its members below {lean}`p`
(its pullback {name}`Order.PFilter.comap` along the inclusion), and a filter $`G` of
{lean}`Set.Iic p` goes to its upward closure in {lean}`P` (its transport {name}`Order.PFilter.map`
along the inclusion). -/
def orderIsoIic (p : P) : {F : PFilter P // p ∈ F} ≃o PFilter (Iic p) where
  toFun F := F.val.comap (OrderHom.Subtype.val _) (fun _ _ ↦ Subtype.coe_le_coe.1)
    (exists_val_mem_and_le F.property)
  invFun G := ⟨G.map (OrderHom.Subtype.val _),
    (mem_map _).2 ⟨⊤, G.top_mem, (Set.Iic.coe_top p).le⟩⟩
  left_inv _ := Subtype.ext map_comap
  right_inv _ := comap_map
  map_rel_iff' := comap_le_comap_iff.trans Subtype.coe_le_coe

variable {F : {F : PFilter P // p ∈ F}} {G : PFilter (Iic p)}

/-- The restriction of a filter containing {lean}`p` consists of its members below {lean}`p`. -/
@[simp]
theorem mem_orderIsoIic {q : Iic p} : q ∈ orderIsoIic p F ↔ (q : P) ∈ F.val :=
  mem_comap

/-- The filter of {lean}`P` corresponding to a filter of {lean}`Set.Iic p` is its upward closure. -/
@[simp]
theorem mem_orderIsoIic_symm {q : P} : q ∈ ((orderIsoIic p).symm G).val ↔ ∃ r ∈ G, (r : P) ≤ q :=
  mem_map _

/-- The restriction below {lean}`p` of a filter containing {lean}`p` is generic for a family of
tests below {lean}`p` exactly when the filter is generic for the same tests, viewed as sets of
conditions of {lean}`P`. -/
theorem isGeneric_orderIsoIic_iff {𝒟 : Set (Set (Iic p))} :
    (orderIsoIic p F).IsGeneric 𝒟 ↔ F.val.IsGeneric ((Subtype.val '' ·) '' 𝒟) := by
  simp only [isGeneric_iff, forall_mem_image, mem_orderIsoIic]
  exact forall₂_congr fun _ _ ↦ ⟨fun ⟨q, hq, hqD⟩ ↦ ⟨q, hq, q, hqD, rfl⟩,
    fun ⟨_, hq, r, hrD, hr⟩ ↦ ⟨r, hr ▸ hq, hrD⟩⟩

/-- A filter containing {lean}`p` meets each of a family of lower sets of {lean}`P` exactly when its
restriction below {lean}`p` meets the parts of these sets below {lean}`p`. Lower sets suffice in
forcing: a filter meets any set exactly when it meets its downward closure
({name}`Order.PFilter.exists_mem_lowerClosure_iff`). -/
theorem isGeneric_orderIsoIic_preimage_iff {𝒟 : Set (Set P)} (h𝒟 : ∀ D ∈ 𝒟, IsLowerSet D) :
    (orderIsoIic p F).IsGeneric ((Subtype.val ⁻¹' ·) '' 𝒟) ↔ F.val.IsGeneric 𝒟 := by
  simp only [isGeneric_iff, forall_mem_image]
  refine forall₂_congr fun D hD ↦ ⟨fun ⟨q, hq, hqD⟩ ↦ ⟨q, mem_orderIsoIic.1 hq, hqD⟩, fun h ↦ ?_⟩
  obtain ⟨q, hq, hqp, hqD⟩ := exists_mem_le_of_isLowerSet (h𝒟 D hD) h F.property
  exact ⟨⟨q, hqp⟩, mem_orderIsoIic.2 hq, hqD⟩

/-- *Genericity is local.* A filter containing {lean}`p` meets every dense set exactly when it meets
every set dense below {lean}`p`. -/
theorem isGeneric_setOf_isCoinitialFor_Iic_iff {G : PFilter P} (hp : p ∈ G) :
    G.IsGeneric {D | IsCoinitialFor (Iic p) D} ↔ G.IsGeneric {D | IsCoinitial D} := by
  refine ⟨fun h ↦ h.subset fun D hD q _ ↦ hD q, fun h ↦ isGeneric_iff.2 fun D hD ↦ ?_⟩
  -- The conditions of `D` together with those incompatible with `p` form a dense set. The filter
  -- meets it, and a member of the filter is compatible with `p`, so it lies in `D`.
  obtain ⟨q, hq, hqD | hqp⟩ := h.exists_mem (D := D ∪ {q | ¬∃ s, s ≤ q ∧ s ≤ p}) fun q ↦ by
    by_cases hc : ∃ s, s ≤ q ∧ s ≤ p
    · obtain ⟨s, hsq, hsp⟩ := hc
      obtain ⟨d, hd, hds⟩ := hD hsp
      exact ⟨d, .inl hd, hds.trans hsq⟩
    · exact ⟨q, .inr hc, le_rfl⟩
  · exact ⟨q, hq, hqD⟩
  · obtain ⟨s, -, hsq, hsp⟩ := G.directed q hq p hp
    exact (hqp ⟨s, hsq, hsp⟩).elim

/-- *Forcing below a condition.* A filter containing {lean}`p` meets every dense set of {lean}`P`
exactly when its restriction below {lean}`p` meets every dense set of {lean}`Set.Iic p`. -/
theorem isGeneric_orderIsoIic_setOf_isCoinitial_iff :
    (orderIsoIic p F).IsGeneric {D | IsCoinitial D} ↔ F.val.IsGeneric {D | IsCoinitial D} := by
  rw [← isGeneric_setOf_isCoinitialFor_Iic_iff F.property]
  refine ⟨fun h ↦ isGeneric_iff.2 fun D hD ↦ ?_, fun h ↦ isGeneric_orderIsoIic_iff.2 (h.subset ?_)⟩
  · obtain ⟨q, hq, hqD⟩ := h.exists_mem (Set.Iic.isCoinitial_preimage_val_iff.2 hD)
    exact ⟨q, mem_orderIsoIic.1 hq, hqD⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact Set.Iic.isCoinitial_iff.1 hD

end Order.PFilter
