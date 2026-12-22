/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.TitsSystem.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.Multiplication
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import scripts.DocRoles

set_option doc.verso true

/-!
# Bruhat cells and the Bruhat decomposition of a Chevalley datum

Over any field $`K`, transporting the Bruhat cells of
{name (full := TauCeti.DynkinType.ChevalleyDatum.titsSystem)}`ChevalleyDatum.titsSystem` along
{name (full := TauCeti.DynkinType.ChevalleyDatum.titsWeylGroupMulEquiv)}`ChevalleyDatum.titsWeylGroupMulEquiv`
defines the $`W`-indexed Bruhat cells {forward}`TauCeti.DynkinType.ChevalleyDatum.bruhatCell` of
$`D` at $`K` and $`w` inside {name}`TauCeti.DynkinType.ChevalleyDatum.points` of $`D` over $`K`. For
any lift $`n` in {name}`TauCeti.DynkinType.ChevalleyDatum.weylSubgroup` of $`D` over $`K` projecting
to $`w \in W`, the cell {forward}`TauCeti.DynkinType.ChevalleyDatum.bruhatCell` of $`D` at $`K` and
$`w` is the double coset $`B(K)\, n\, B(K)` (and equally $`U(K)\, n\, B(K)` or $`B(K)\, n\, U(K)`,
since $`N(K)` normalizes $`T_D(K)` and $`T_D(K)` normalizes $`U(K)`).

Distinct elements of $`W` index pairwise disjoint Bruhat cells whose union is the extended
elementary subgroup {name}`TauCeti.DynkinType.ChevalleyDatum.extendedElementarySubgroup` of $`D`
over $`K`. Left multiplication by a simple cell $`B(K) s_i B(K)` either collapses to
$`B(K) (s_i w) B(K)` when $`w^{-1}(\alpha_i)` is positive or splits as
$`B(K) (s_i w) B(K) \cup B(K) w B(K)` when $`w^{-1}(\alpha_i)` is negative.

## Main definitions and results

* {forward (full := TauCeti.DynkinType.ChevalleyDatum.bruhatCell)}`ChevalleyDatum.bruhatCell`: the
  Bruhat cell in {name}`TauCeti.DynkinType.ChevalleyDatum.points` of $`D` over $`K` indexed by an
  element of the root datum's Weyl group.
* {forward (full := TauCeti.DynkinType.ChevalleyDatum.bruhatCell_weylProjection)}`ChevalleyDatum.bruhatCell_weylProjection`,
  {forward (full := TauCeti.DynkinType.ChevalleyDatum.bruhatCell_weylProjection_eq_doubleCoset_positivePoints_left)}`ChevalleyDatum.bruhatCell_weylProjection_eq_doubleCoset_positivePoints_left`,
  and
  {forward (full := TauCeti.DynkinType.ChevalleyDatum.bruhatCell_weylProjection_eq_doubleCoset_positivePoints_right)}`ChevalleyDatum.bruhatCell_weylProjection_eq_doubleCoset_positivePoints_right`:
  realization of $`\operatorname{bruhatCell}_D(K, \operatorname{weylProjection}_D(K, n))` as
  $`B\, n\, B`, $`U\, n\, B`, and $`B\, n\, U`.
* {forward (full := TauCeti.DynkinType.ChevalleyDatum.bruhatCell_injective)}`ChevalleyDatum.bruhatCell_injective`,
  {forward (full := TauCeti.DynkinType.ChevalleyDatum.disjoint_bruhatCell_iff)}`ChevalleyDatum.disjoint_bruhatCell_iff`,
  {forward (full := TauCeti.DynkinType.ChevalleyDatum.iUnion_bruhatCell_eq_extendedElementarySubgroup)}`ChevalleyDatum.iUnion_bruhatCell_eq_extendedElementarySubgroup`,
  and
  {forward (full := TauCeti.DynkinType.ChevalleyDatum.existsUnique_mem_bruhatCell_of_mem_extendedElementarySubgroup)}`ChevalleyDatum.existsUnique_mem_bruhatCell_of_mem_extendedElementarySubgroup`:
  the disjoint $`W`-indexed Bruhat decomposition of
  $`\operatorname{extendedElementarySubgroup}_D(K)`.
* {forward (full := TauCeti.DynkinType.ChevalleyDatum.bruhatCell_ofIdx_mul_eq_of_mem_posRoots)}`ChevalleyDatum.bruhatCell_ofIdx_mul_eq_of_mem_posRoots`
  and
  {forward (full := TauCeti.DynkinType.ChevalleyDatum.bruhatCell_ofIdx_mul_eq_union_of_mem_negRoots)}`ChevalleyDatum.bruhatCell_ofIdx_mul_eq_union_of_mem_negRoots`:
  root-positivity rules for simple Bruhat-cell multiplication.
* {forward (full := TauCeti.DynkinType.ChevalleyDatum.extendedElementarySubgroup_inf_normalizer_positivePoints)}`ChevalleyDatum.extendedElementarySubgroup_inf_normalizer_positivePoints`:
  over every field, the normalizer of $`U(K)` in
  {name}`TauCeti.DynkinType.ChevalleyDatum.extendedElementarySubgroup` of $`D` over $`K` is $`B(K)`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Theorem 4 and Corollary 1.
* R. W. Carter, _Simple Groups of Lie Type_, §§8.3–8.4.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Chapter IV, §2.
-/

public section

open scoped Pointwise

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type v) [Field K]

/-- The Bruhat cell in {lean}`D.points K` indexed by an element {lean}`w` of the root datum's Weyl
group. -/
noncomputable def bruhatCell (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    Set (D.points K) :=
  (D.extendedElementarySubgroup K).subtype ''
    (D.titsSystem K).bruhatCell ((D.titsWeylGroupMulEquiv K).symm w)

/-- For any lift {lean}`n : D.weylSubgroup K` with {lean}`D.weylProjection K n = w`, the Bruhat cell
{lean}`D.bruhatCell K w` is the double coset $`B\, n\, B` in {lean}`D.points K`. -/
theorem bruhatCell_eq_doubleCoset_of_weylProjection_eq
    {n : D.weylSubgroup K} {w : (t.simplyConnectedRootDatum ht).weylGroup}
    (hn : D.weylProjection K n = w) :
    D.bruhatCell K w =
      DoubleCoset.doubleCoset (n : D.points K) (D.borelSubgroup K) (D.borelSubgroup K) := by
  subst hn
  rw [bruhatCell, D.titsWeylGroupMulEquiv_symm_weylProjection K n,
    (D.titsSystem K).bruhatCell_mk, titsSystem_subgroupB, Subgroup.coe_subtype,
    DoubleCoset.image_doubleCoset_subgroupOf,
    inf_of_le_left (D.borelSubgroup_le_extendedElementarySubgroup K),
    coe_titsSubgroupNMulEquiv_symm]

/-- The Bruhat cell of {lean}`D.weylProjection K n` is the double coset $`B\, n\, B` in
{lean}`D.points K`. -/
@[simp]
theorem bruhatCell_weylProjection (n : D.weylSubgroup K) :
    D.bruhatCell K (D.weylProjection K n) =
      DoubleCoset.doubleCoset (n : D.points K) (D.borelSubgroup K) (D.borelSubgroup K) :=
  D.bruhatCell_eq_doubleCoset_of_weylProjection_eq K rfl

variable {K} in
/-- Extension of scalars sends each Bruhat cell into the cell with the same Weyl index. -/
theorem map_mem_bruhatCell {L : Type*} [Field L] (f : K →+* L) {g : D.points K}
    {w : (t.simplyConnectedRootDatum ht).weylGroup} (hg : g ∈ D.bruhatCell K w) :
    (D.pointsPresentation K).map (D.pointsPresentation L) f g ∈ D.bruhatCell L w := by
  obtain ⟨n, rfl⟩ := D.weylProjection_surjective K w
  rw [bruhatCell_weylProjection] at hg
  rw [← D.weylProjection_weylSubgroupMap K f n, bruhatCell_weylProjection, coe_weylSubgroupMap]
  have hB := Subgroup.map_le_iff_le_comap.mp (D.map_borelSubgroup_le K f)
  exact DoubleCoset.map_mem_doubleCoset _ (fun _ hx => hB hx) (fun _ hx => hB hx) hg

/-- Every Weyl lift {lean}`n : D.weylSubgroup K` belongs to the Bruhat cell of
{lean}`D.weylProjection K n`.
-/
theorem mem_bruhatCell_weylProjection (n : D.weylSubgroup K) :
    (n : D.points K) ∈ D.bruhatCell K (D.weylProjection K n) := by
  rw [D.bruhatCell_weylProjection]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

/-- The identity Bruhat cell is the Borel subgroup {lean}`D.borelSubgroup K`. -/
@[simp]
theorem bruhatCell_one :
    D.bruhatCell K 1 = (D.borelSubgroup K : Set (D.points K)) := by
  rw [bruhatCell, map_one, (D.titsSystem K).bruhatCell_one, titsSystem_subgroupB,
    ← Subgroup.coe_map,
    Subgroup.map_subgroupOf_eq_of_le (D.borelSubgroup_le_extendedElementarySubgroup K)]

/-- The Bruhat cell of the {lean}`i`-th simple reflection is the double coset $`B n_i(1) B`. -/
@[simp]
theorem bruhatCell_ofIdx_simpleIndex (i : Fin t.rank) :
    D.bruhatCell K
        (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) (t.simpleIndex ht i)) =
      DoubleCoset.doubleCoset (D.weylElement (t.simpleIndex ht i) K 1)
        (D.borelSubgroup K) (D.borelSubgroup K) := by
  simpa only [D.coe_simpleWeylLift] using
    D.bruhatCell_eq_doubleCoset_of_weylProjection_eq K (D.weylProjection_simpleWeylLift K i)

/-- Every element of the Bruhat cell $`B\, n\, B` factors as $`u \cdot n \cdot b` with
$`u` in {lean}`D.positivePoints K` and $`b` in {lean}`D.borelSubgroup K`. -/
theorem bruhatCell_weylProjection_eq_doubleCoset_positivePoints_left
    (n : D.weylSubgroup K) :
    D.bruhatCell K (D.weylProjection K n) =
      DoubleCoset.doubleCoset (n : D.points K) (D.positivePoints K) (D.borelSubgroup K) := by
  rw [D.bruhatCell_weylProjection K n]
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    obtain ⟨u, hu, s, rfl⟩ := (D.mem_borelSubgroup_iff K).mp hb₁
    have hb' :
        (n : D.points K)⁻¹ * D.torusPoints K s * (n : D.points K) * b₂ ∈ D.borelSubgroup K :=
      mul_mem (D.weylSubgroup_inv_conj_torusPoints_mem_borelSubgroup K n s) hb₂
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨u, hu, (n : D.points K)⁻¹ * D.torusPoints K s * (n : D.points K) * b₂, hb', ?_⟩
    group
  · intro g hg
    obtain ⟨u, hu, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨u, D.positivePoints_le_borelSubgroup K hu, b, hb, rfl⟩

/-- Every element of the Bruhat cell $`B\, n\, B` factors as $`b \cdot n \cdot u` with
$`b` in {lean}`D.borelSubgroup K` and $`u` in {lean}`D.positivePoints K`. -/
theorem bruhatCell_weylProjection_eq_doubleCoset_positivePoints_right
    (n : D.weylSubgroup K) :
    D.bruhatCell K (D.weylProjection K n) =
      DoubleCoset.doubleCoset (n : D.points K) (D.borelSubgroup K) (D.positivePoints K) := by
  rw [D.bruhatCell_weylProjection K n]
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    obtain ⟨u, hu, s, rfl⟩ := (D.mem_borelSubgroup_iff K).mp hb₂
    have hu' : D.torusPoints K s⁻¹ * u * (D.torusPoints K s⁻¹)⁻¹ ∈ D.positivePoints K :=
      (Subgroup.mem_normalizer_iff.mp
        (D.range_torusPoints_le_normalizer_positivePoints K ⟨s⁻¹, rfl⟩) u).mp hu
    have hb' :
        b₁ * ((n : D.points K) * D.torusPoints K s * (n : D.points K)⁻¹) ∈ D.borelSubgroup K :=
      mul_mem hb₁ (D.weylSubgroup_conj_torusPoints_mem_borelSubgroup K n s)
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨b₁ * ((n : D.points K) * D.torusPoints K s * (n : D.points K)⁻¹), hb',
        D.torusPoints K s⁻¹ * u * (D.torusPoints K s⁻¹)⁻¹, hu', ?_⟩
    rw [(D.torusPoints K).map_inv]
    group
  · intro g hg
    obtain ⟨b, hb, u, hu, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨b, hb, u, D.positivePoints_le_borelSubgroup K hu, rfl⟩

/-- Every Bruhat cell lies inside {lean}`D.extendedElementarySubgroup K`. -/
theorem bruhatCell_subset_extendedElementarySubgroup
    (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    D.bruhatCell K w ⊆ (D.extendedElementarySubgroup K : Set (D.points K)) := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- Distinct elements of the root datum's Weyl group index distinct Bruhat cells in
{lean}`D.points K`. -/
theorem bruhatCell_injective : Function.Injective (D.bruhatCell K) := by
  intro w v h
  have hcell :
      (D.titsSystem K).bruhatCell ((D.titsWeylGroupMulEquiv K).symm w) =
        (D.titsSystem K).bruhatCell ((D.titsWeylGroupMulEquiv K).symm v) :=
    Set.image_injective.mpr (D.extendedElementarySubgroup K).subtype_injective h
  exact (D.titsWeylGroupMulEquiv K).symm.injective ((D.titsSystem K).bruhatCell_injective hcell)

/-- Two Bruhat cells in {lean}`D.points K` are equal if and only if their Weyl-group indices are
equal. -/
@[simp]
theorem bruhatCell_inj {w v : (t.simplyConnectedRootDatum ht).weylGroup} :
    D.bruhatCell K w = D.bruhatCell K v ↔ w = v :=
  (D.bruhatCell_injective K).eq_iff

/-- Two Bruhat cells in {lean}`D.points K` are disjoint if and only if their Weyl-group indices
differ. -/
@[simp]
theorem disjoint_bruhatCell_iff {w v : (t.simplyConnectedRootDatum ht).weylGroup} :
    Disjoint (D.bruhatCell K w) (D.bruhatCell K v) ↔ w ≠ v := by
  rw [bruhatCell, bruhatCell,
    Set.disjoint_image_iff (D.extendedElementarySubgroup K).subtype_injective,
    (D.titsSystem K).disjoint_bruhatCell_iff, ne_eq,
    (D.titsWeylGroupMulEquiv K).symm.injective.eq_iff]

/-- The Bruhat cells indexed by the root datum's Weyl group cover
{lean}`D.extendedElementarySubgroup K`.
-/
@[simp]
theorem iUnion_bruhatCell_eq_extendedElementarySubgroup :
    (⋃ w : (t.simplyConnectedRootDatum ht).weylGroup, D.bruhatCell K w) =
      (D.extendedElementarySubgroup K : Set (D.points K)) := by
  have huniv : (⋃ q : (D.titsSystem K).WeylGroup, (D.titsSystem K).bruhatCell q) = Set.univ := by
    rw [← (D.titsSystem K).bruhatCells_eq_iUnion_bruhatCell, (D.titsSystem K).bruhatCells_eq_univ]
  calc
    (⋃ w, D.bruhatCell K w) =
        (D.extendedElementarySubgroup K).subtype ''
          ⋃ w, (D.titsSystem K).bruhatCell ((D.titsWeylGroupMulEquiv K).symm w) := by
      rw [Set.image_iUnion]
      rfl
    _ = (D.extendedElementarySubgroup K).subtype ''
          ⋃ q, (D.titsSystem K).bruhatCell q := by
      rw [(D.titsWeylGroupMulEquiv K).symm.surjective.iUnion_comp]
    _ = (D.extendedElementarySubgroup K : Set (D.points K)) := by
      rw [huniv, Set.image_univ]
      ext x
      simp only [Set.mem_range, Subgroup.coe_subtype, SetLike.mem_coe]
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- *Bruhat decomposition of a Chevalley datum:* every point of
{lean}`D.extendedElementarySubgroup K` belongs to a unique Bruhat cell indexed by the root datum's
Weyl group. -/
theorem existsUnique_mem_bruhatCell_of_mem_extendedElementarySubgroup
    {g : D.points K} (hg : g ∈ D.extendedElementarySubgroup K) :
    ∃! w : (t.simplyConnectedRootDatum ht).weylGroup, g ∈ D.bruhatCell K w := by
  obtain ⟨q, hq, huniq⟩ := (D.titsSystem K).existsUnique_mem_bruhatCell ⟨g, hg⟩
  refine ⟨D.titsWeylGroupMulEquiv K q, ?_, ?_⟩
  · refine ⟨⟨g, hg⟩, ?_, rfl⟩
    simpa only [MulEquiv.symm_apply_apply] using hq
  · intro w ⟨x, hx, hxg⟩
    have hx_eq : x = ⟨g, hg⟩ := Subtype.ext hxg
    subst hx_eq
    have hq_eq := huniq ((D.titsWeylGroupMulEquiv K).symm w) hx
    simpa only [MulEquiv.apply_symm_apply] using congrArg (D.titsWeylGroupMulEquiv K) hq_eq

/-- A point of {lean}`D.points K` lies in {lean}`D.extendedElementarySubgroup K` if and only if it
belongs to a unique Bruhat cell. -/
theorem mem_extendedElementarySubgroup_iff_existsUnique_mem_bruhatCell {g : D.points K} :
    g ∈ D.extendedElementarySubgroup K ↔
      ∃! w : (t.simplyConnectedRootDatum ht).weylGroup, g ∈ D.bruhatCell K w := by
  refine ⟨D.existsUnique_mem_bruhatCell_of_mem_extendedElementarySubgroup K, ?_⟩
  rintro ⟨w, hw, _⟩
  exact D.bruhatCell_subset_extendedElementarySubgroup K w hw

/-- Positive root criterion for Bruhat-cell multiplication: if $`w^{-1}(\alpha_i)` is positive, left
multiplication by the simple cell $`B s_i B` gives the single cell $`B\, (s_i w)\, B`. -/
theorem bruhatCell_ofIdx_mul_eq_of_mem_posRoots
    (i : Fin t.rank) {w : (t.simplyConnectedRootDatum ht).weylGroup}
    (hw : (t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ (t.simpleIndex ht i) ∈
      posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    D.bruhatCell K (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht)
        (t.simpleIndex ht i)) * D.bruhatCell K w =
      D.bruhatCell K (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht)
        (t.simpleIndex ht i) * w) := by
  obtain ⟨n, rfl⟩ := D.weylProjection_surjective K w
  have hr : D.weylProjection K (D.simpleWeylLift K i * n) =
      RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) (t.simpleIndex ht i) *
        D.weylProjection K n := by
    rw [map_mul, D.weylProjection_simpleWeylLift K i]
  rw [D.bruhatCell_ofIdx_simpleIndex K i, D.bruhatCell_weylProjection K n, ← hr,
    D.bruhatCell_weylProjection K, Subgroup.coe_mul, D.coe_simpleWeylLift]
  exact D.doubleCoset_weylElement_mul_eq_of_mem_posRoots K i n hw

/-- Negative root criterion for Bruhat-cell multiplication: if $`w^{-1}(\alpha_i)` is negative, left
multiplication by the simple cell $`B s_i B` gives the union $`B\, (s_i w)\, B \cup B\, w\, B`. -/
theorem bruhatCell_ofIdx_mul_eq_union_of_mem_negRoots
    (i : Fin t.rank) {w : (t.simplyConnectedRootDatum ht).weylGroup}
    (hw : (t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ (t.simpleIndex ht i) ∈
      negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    D.bruhatCell K (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht)
        (t.simpleIndex ht i)) * D.bruhatCell K w =
      D.bruhatCell K (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht)
        (t.simpleIndex ht i) * w) ∪ D.bruhatCell K w := by
  let α := t.simpleIndex ht i
  let s := RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) α
  have hpos : (t.simplyConnectedRootDatum ht).weylGroupToPerm (s * w)⁻¹ α ∈
      posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    dsimp only [s]
    rw [mul_inv_rev, RootPairing.weylGroup.ofIdx_inv_eq,
      RootPairing.weylGroupToPerm_mul_ofIdx_apply,
      RootPairing.weylGroupToPerm_reflectionPerm_self, ← t.reflectionPerm_rationalRootSystem ht]
    exact (reflectionPerm_self_mem_posRoots_iff_mem_negRoots _ _ _).mpr hw
  have hstep : D.bruhatCell K s * D.bruhatCell K (s * w) = D.bruhatCell K w := by
    have h := D.bruhatCell_ofIdx_mul_eq_of_mem_posRoots K i hpos
    dsimp only [s, α] at h ⊢
    rwa [← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul] at h
  have hself : D.bruhatCell K s * D.bruhatCell K s = D.bruhatCell K 1 ∪ D.bruhatCell K s := by
    calc
      D.bruhatCell K s * D.bruhatCell K s =
          (D.extendedElementarySubgroup K).subtype ''
            ((D.titsSystem K).bruhatCell (D.titsSimpleReflection K i) *
              (D.titsSystem K).bruhatCell (D.titsSimpleReflection K i)) := by
        dsimp only [s, α]
        rw [bruhatCell, D.titsWeylGroupMulEquiv_symm_ofIdx_simpleIndex K i, Set.image_mul]
      _ = D.bruhatCell K 1 ∪ D.bruhatCell K s := by
        dsimp only [s, α]
        rw [(D.titsSystem K).bruhatCell_mul_self_eq_union_of_mem_simple
          (D.titsSimpleReflection_mem_simple K i), Set.image_union, bruhatCell, map_one,
          bruhatCell, D.titsWeylGroupMulEquiv_symm_ofIdx_simpleIndex K i]
  have habsorb : D.bruhatCell K 1 * D.bruhatCell K (s * w) = D.bruhatCell K (s * w) := by
    rw [bruhatCell, map_one, bruhatCell, ← Set.image_mul, (D.titsSystem K).bruhatCell_one,
      (D.titsSystem K).subgroupB_mul_bruhatCell]
  calc
    D.bruhatCell K s * D.bruhatCell K w =
        D.bruhatCell K s * (D.bruhatCell K s * D.bruhatCell K (s * w)) := by rw [hstep]
    _ = (D.bruhatCell K 1 ∪ D.bruhatCell K s) * D.bruhatCell K (s * w) := by
        rw [← mul_assoc, hself]
    _ = D.bruhatCell K (s * w) ∪ D.bruhatCell K w := by
        rw [Set.union_mul, habsorb, hstep]

/-- Any point in a Bruhat cell $`B\, n\, B` whose conjugation preserves {lean}`D.positivePoints K`
forces the Weyl projection {lean}`D.weylProjection K n` to be $`1` (so the point lies in
{lean}`D.borelSubgroup K`).
-/
private theorem weylProjection_eq_one_of_mem_bruhatCell_of_conj_positivePoints
    {g : D.points K} {n : D.weylSubgroup K}
    (hg : g ∈ D.bruhatCell K (D.weylProjection K n))
    (hconj : ∀ y ∈ D.positivePoints K, g * y * g⁻¹ ∈ D.positivePoints K) :
    D.weylProjection K n = 1 := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  rw [D.bruhatCell_weylProjection K n] at hg
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  have hnU : ∀ x ∈ D.positivePoints K,
      (n : D.points K) * x * (n : D.points K)⁻¹ ∈ D.positivePoints K := by
    intro x hx
    have hb₂x : b₂⁻¹ * x * b₂ ∈ D.positivePoints K :=
      (Subgroup.mem_normalizer_iff''.mp
        (D.borelSubgroup_le_normalizer_positivePoints K hb₂) x).mp hx
    have hnx_eq : (n : D.points K) * x * (n : D.points K)⁻¹ =
        b₁⁻¹ * ((b₁ * (n : D.points K) * b₂) * (b₂⁻¹ * x * b₂) *
          (b₁ * (n : D.points K) * b₂)⁻¹) * b₁ := by
      group
    rw [hnx_eq]
    exact (Subgroup.mem_normalizer_iff''.mp
      (D.borelSubgroup_le_normalizer_positivePoints K hb₁) _).mp (hconj _ hb₂x)
  by_contra hw
  obtain ⟨γ, hγ⟩ := inversions_nonempty_of_ne_one
    (P := t.simplyConnectedRootDatum ht) (b := t.simplyConnectedBase ht) hw
  have hγpos : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    rw [t.posRoots_rationalRootSystem ht]
    exact inversions_subset_posRoots _ _ _ hγ
  set δ := (t.simplyConnectedRootDatum ht).weylGroupToPerm (D.weylProjection K n) γ
  have hδneg : δ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
    rw [t.negRoots_rationalRootSystem ht]
    exact mapsTo_inversions_negRoots _ _ _ hγ
  have hδmem : D.rootSubgroupPoints δ K (Multiplicative.ofAdd 1) ∈
      (D.rootSubgroupPoints γ K).range.map (MulAut.conj (n : D.points K)).toMonoidHom := by
    rw [D.map_range_rootSubgroupPoints_conj K n γ]
    exact ⟨Multiplicative.ofAdd 1, rfl⟩
  obtain ⟨_, ⟨u, rfl⟩, hconj_u⟩ := Subgroup.mem_map.mp hδmem
  have hδU : D.rootSubgroupPoints δ K (Multiplicative.ofAdd 1) ∈ D.positivePoints K := by
    rw [← hconj_u]
    exact hnU _ (D.rootSubgroupPoints_mem_positivePoints K hγpos u)
  exact D.rootSubgroupPoints_ofAdd_one_ne_one K δ
    ((D.rootSubgroupPoints_mem_borelSubgroup_iff_of_mem_negRoots K hδneg _).mp
      (D.positivePoints_le_borelSubgroup K hδU))

/-- Over any field, the elements of {lean}`D.extendedElementarySubgroup K` normalizing the positive
unipotent subgroup {lean}`D.positivePoints K` form {lean}`D.borelSubgroup K`. -/
@[simp]
theorem extendedElementarySubgroup_inf_normalizer_positivePoints :
    D.extendedElementarySubgroup K ⊓
        Subgroup.normalizer (D.positivePoints K : Set (D.points K)) =
      D.borelSubgroup K := by
  apply le_antisymm
  · rintro g ⟨hgE, hgN⟩
    obtain ⟨w, hwcell, _⟩ := D.existsUnique_mem_bruhatCell_of_mem_extendedElementarySubgroup K hgE
    obtain ⟨n, rfl⟩ := D.weylProjection_surjective K w
    have hconj : ∀ y ∈ D.positivePoints K, g * y * g⁻¹ ∈ D.positivePoints K := fun y hy =>
      (Subgroup.mem_normalizer_iff.mp hgN y).mp hy
    have hproj1 :=
      D.weylProjection_eq_one_of_mem_bruhatCell_of_conj_positivePoints K hwcell hconj
    rw [hproj1, D.bruhatCell_one] at hwcell
    exact hwcell
  · exact le_inf (D.borelSubgroup_le_extendedElementarySubgroup K)
      (D.borelSubgroup_le_normalizer_positivePoints K)

end TauCeti.DynkinType.ChevalleyDatum
