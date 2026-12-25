/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.GroupTheory.Index.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Index of the image of a subgroup

Under a surjective homomorphism, the index of a subgroup factors into the index of its
image and its relative index in the kernel. This counts the contribution lost on passing to a
quotient, for instance the contribution of principal ideles to an idele-class index.

For an arbitrary homomorphism $`f : G \to G'` and a subgroup $`H \le G`, the index of $`f(H)` is
related to the index of $`H`, the index of the image of $`f` and the two kernels:

$`[G' : f(G)] \cdot [G : H] \cdot \#(H \sqcap \ker f) = [G' : f(H)] \cdot \#\ker f`.

When all these numbers are finite, this says that the cokernel/kernel ratio
$`[G' : f(G)] / \#\ker f` of $`f` is the ratio $`[G' : f(H)] / \#(H \sqcap \ker f)` of its
restriction to $`H`, divided by $`[G : H]`. This is how such a ratio is computed on subgroups of
finite index, for instance the local factor $`[E_2(K) : \varphi(E_1(K))] / \#E_1(K)[\varphi]` of an
isogeny $`\varphi` over a local field $`K`, which is computed on deep levels of the formal groups.

## Main results

* {forward}`Subgroup.index_map_mul_relIndex_ker`: the image-index factorization for groups.
* {forward}`AddSubgroup.index_map_mul_relIndex_ker`: the same factorization for additive groups.
* {forward}`Subgroup.index_eq_index_comap_inl_mul_index_map_snd` and
  {forward}`Subgroup.index_eq_index_map_fst_mul_index_comap_inr`, with their additive forms: the
  index of a subgroup of a product $`G \times G'` is the index of its intersection with one factor
  times the index of its projection to the other.
* {forward}`Subgroup.index_smul`: pointwise action by a group preserves subgroup index, and
  {forward}`Subgroup.finiteIndex_smul` the corresponding instance.
* {forward}`Subgroup.relIndex_map_map_dvd` and its additive form
  {forward}`AddSubgroup.relIndex_map_map_dvd`: passing to images can only lower relative indices,
  $`[f(K) : f(H)]` divides $`[K : H]`.
* {forward}`Subgroup.finiteIndex_normalizer_map_subtype`: the image of a normal subgroup of a
  finite-index subgroup has a finite-index normalizer in the ambient group.
* {forward}`MonoidHom.index_range_mul_index_mul_card_inf_ker` and its additive form
  {forward}`AddMonoidHom.index_range_mul_index_mul_card_inf_ker`: the identity displayed above.
* {forward}`MonoidHom.index_range_eq_and_natCard_ker_eq_of_comp_mulEquiv` and its additive form
  {forward}`AddMonoidHom.index_range_eq_and_natCard_ker_eq_of_comp_addEquiv`: invariance of range
  index and kernel cardinality along a commutative square with group isomorphisms.
* {forward}`MonoidHom.finite_range_of_le_ker` and its additive form
  {forward}`AddMonoidHom.finite_range_of_le_ker`: a homomorphism whose kernel contains a subgroup of
  finite index has finite range.

For a subgroup $`H` and a surjective homomorphism $`f` with proof hf, use
{forward}`Subgroup.index_map_mul_relIndex_ker` applied to $`H`, $`f` and hf. The same dot notation
works for additive subgroups.
-/

open scoped Pointwise

public section

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G']

/-- The image in {lean}`G` of a normal subgroup of a finite-index subgroup {lean}`H` has a
finite-index normalizer: it is normalized by {lean}`H`. The normal subgroup need not have finite
index in {lean}`H`. -/
@[to_additive /-- The image in {lean}`G` of a normal additive subgroup of a finite-index additive
subgroup {lean}`H` has a finite-index normalizer: it is normalized by {lean}`H`. The normal additive
subgroup need not have finite index in {lean}`H`. -/]
theorem finiteIndex_normalizer_map_subtype (H : Subgroup G) [H.FiniteIndex]
    (V : Subgroup H) [V.Normal] :
    (normalizer (V.map H.subtype : Set G)).FiniteIndex := by
  have : ((V.map H.subtype).subgroupOf H).Normal := by
    rw [← comap_subtype, comap_map_eq_self_of_injective H.subtype_injective]
    infer_instance
  exact finiteIndex_of_le (le_normalizer_of_normal_subgroupOf (map_subtype_le _))

/-- The index of a subgroup under a surjection factors into the image index and the
relative index in the kernel. Infinite indices have the usual value zero. -/
@[to_additive index_map_mul_relIndex_ker
  /-- The index of an additive subgroup under a surjection factors into the image index and the
  relative index in the kernel. Infinite indices have the usual value zero. -/]
theorem index_map_mul_relIndex_ker (H : Subgroup G) (f : G →* G')
    (hf : Function.Surjective f) :
    (H.map f).index * H.relIndex f.ker = H.index := by
  rw [_root_.Subgroup.index_map, f.range_eq_top_of_surjective hf,
    _root_.Subgroup.index_top, mul_one,
    ← _root_.Subgroup.relIndex_sup_of_le_normalizer
      (H := H) (N := f.ker) _root_.Subgroup.le_normalizer_of_normal, mul_comm]
  exact _root_.Subgroup.relIndex_mul_index (H := H) (K := H ⊔ f.ker) le_sup_left

/-- *The index of a subgroup of a product* is the index of its intersection with the first
factor times the index of its projection to the second factor. Both sides are $`0` when the index
is infinite. -/
@[to_additive index_eq_index_comap_inl_mul_index_map_snd
  /-- *The index of an additive subgroup of a product* is the index of its intersection with the
  first factor times the index of its projection to the second factor. Both sides are `0` when the
  index is infinite. -/]
theorem index_eq_index_comap_inl_mul_index_map_snd (H : Subgroup (G × G')) :
    H.index = (H.comap (MonoidHom.inl G G')).index * (H.map (MonoidHom.snd G G')).index := by
  -- The first factor is the kernel of the second projection.
  have h : (H.comap (MonoidHom.inl G G')).index = H.relIndex (MonoidHom.snd G G').ker := by
    rw [index_comap, MonoidHom.range_inl, MonoidHom.ker_snd]
  rw [h, mul_comm, H.index_map_mul_relIndex_ker _ Prod.snd_surjective]

/-- *The index of a subgroup of a product* is the index of its projection to the first factor
times the index of its intersection with the second factor. Both sides are $`0` when the index is
infinite. -/
@[to_additive index_eq_index_map_fst_mul_index_comap_inr
  /-- *The index of an additive subgroup of a product* is the index of its projection to the
  first factor times the index of its intersection with the second factor. Both sides are `0` when
  the index is infinite. -/]
theorem index_eq_index_map_fst_mul_index_comap_inr (H : Subgroup (G × G')) :
    H.index = (H.map (MonoidHom.fst G G')).index * (H.comap (MonoidHom.inr G G')).index := by
  -- The second factor is the kernel of the first projection.
  have h : (H.comap (MonoidHom.inr G G')).index = H.relIndex (MonoidHom.fst G G').ker := by
    rw [index_comap, MonoidHom.range_inr, MonoidHom.ker_fst]
  rw [h, H.index_map_mul_relIndex_ker _ Prod.fst_surjective]

/-- Pointwise action by a {name}`MulDistribMulAction` preserves subgroup index (the multiplicative
counterpart of {name}`AddSubgroup.index_smul`). -/
@[simp]
theorem index_smul {α : Type*} [Group α] [MulDistribMulAction α G] (a : α)
    (H : Subgroup G) : (a • H).index = H.index :=
  index_map_of_bijective (MulAction.bijective a) H

/-- Pointwise action by a {name}`MulDistribMulAction` preserves finite index; for instance a
conjugate {name}`MulAut.conj` $`g` applied to {lean}`H` of a finite-index subgroup {lean}`H` has
finite index. -/
instance finiteIndex_smul {α : Type*} [Group α] [MulDistribMulAction α G] (a : α)
    (H : Subgroup G) [H.FiniteIndex] : (a • H).FiniteIndex :=
  ⟨by rw [index_smul]; exact FiniteIndex.index_ne_zero⟩

/-- *Relative indices can only drop under a homomorphism*: $`[f(K) : f(H)]` divides $`[K : H]`. -/
@[to_additive /-- *Relative indices can only drop under a homomorphism*: $`[f(K) : f(H)]`
divides $`[K : H]`. -/]
theorem relIndex_map_map_dvd (f : G →* G') (H K : Subgroup G) :
    (H.map f).relIndex (K.map f) ∣ H.relIndex K := by
  set g := f.comp K.subtype
  have hH : (H.subgroupOf K).map g ≤ H.map f := by
    rw [← map_map]
    exact map_mono (subgroupOf_map_subtype H K ▸ inf_le_left)
  have hK : (⊤ : Subgroup K).map g = K.map f := by
    rw [← map_map, ← MonoidHom.range_eq_map, range_subtype]
  have h := relIndex_map_map g (H.subgroupOf K) ⊤
  rw [hK, top_sup_eq, relIndex_top_right] at h
  calc (H.map f).relIndex (K.map f) ∣ ((H.subgroupOf K).map g).relIndex (K.map f) :=
        relIndex_dvd_of_le_left _ hH
    _ = (H.subgroupOf K ⊔ g.ker).index := h
    _ ∣ (H.subgroupOf K).index := index_dvd_of_le le_sup_left
    _ = H.relIndex K := rfl

end Subgroup

namespace MonoidHom

variable {G G' : Type*} [Group G] [Group G']

/-- *The index of the image of a subgroup*: for a homomorphism {lean}`f : G →* G'` and a subgroup
{lean}`H` of {lean}`G`,

$`[G' : f(G)] \cdot [G : H] \cdot \#(H \sqcap \ker f) = [G' : f(H)] \cdot \#\ker f`.

No finiteness is required: infinite orders and indices are read as $`0`. When all of them are
finite, this says that the cokernel/kernel ratio of {lean}`f` is that of its restriction to
{lean}`H`, divided by $`[G : H]`. -/
@[to_additive AddMonoidHom.index_range_mul_index_mul_card_inf_ker
  /-- *The index of the image of a subgroup*: for a homomorphism `f : G →+ G'` and a subgroup
  `H` of `G`,

  `[G' : f(G)] · [G : H] · #(H ⊓ ker f) = [G' : f(H)] · #ker f`.

  No finiteness is required: infinite orders and indices are read as `0`. When all of them are
  finite, this says that the cokernel/kernel ratio of `f` is that of its restriction to `H`, divided
  by `[G : H]`. -/]
theorem index_range_mul_index_mul_card_inf_ker (f : G →* G') (H : Subgroup G) :
    f.range.index * H.index * Nat.card ↥(H ⊓ f.ker) = (H.map f).index * Nat.card f.ker := by
  -- `[G : H] = [H ⊔ ker f : H] · [G : H ⊔ ker f]` and `[H ⊔ ker f : H] = [ker f : H ⊓ ker f]`
  rw [H.index_map f, ← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ f.ker),
    Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal,
    ← Subgroup.relIndex_mul_card (H := H) (K := f.ker)]
  ac_rfl

/-- In a commutative square $`e_2 \circ f = f' \circ e_1` where {lean}`e₁` and {lean}`e₂` are group
isomorphisms, the range index and kernel cardinality of {lean}`f` equal those of {lean}`f'`. -/
@[to_additive
  /-- In a commutative square `e₂ ∘ f = f' ∘ e₁` where `e₁` and `e₂` are additive group
  isomorphisms, the range index and kernel cardinality of `f` equal those of `f'`. -/]
theorem index_range_eq_and_natCard_ker_eq_of_comp_mulEquiv
    {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂] [Group G₁'] [Group G₂']
    {f : G₁ →* G₂} {f' : G₁' →* G₂'} (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂')
    (h : (e₂ : G₂ →* G₂').comp f = f'.comp (e₁ : G₁ →* G₁')) :
    f.range.index = f'.range.index ∧ Nat.card f.ker = Nat.card f'.ker := by
  have hrange : f.range.map (e₂ : G₂ →* G₂') = f'.range := by
    rw [MonoidHom.map_range, h, MonoidHom.range_comp_of_surjective _ _ e₁.surjective]
  have hker : f.ker = f'.ker.map (e₁.symm : G₁' →* G₁) := by
    simpa only [MonoidHom.ker_mulEquiv_comp, MonoidHom.ker_comp_mulEquiv] using
      congrArg MonoidHom.ker h
  refine ⟨?_, ?_⟩
  · rw [← Subgroup.index_map_equiv f.range e₂, hrange]
  · rw [hker]
    exact (Nat.card_congr (e₁.symm.subgroupMap f'.ker).toEquiv).symm

/-- A homomorphism from a group whose kernel contains a subgroup of finite index has finite
range. -/
@[to_additive /-- A homomorphism from an additive group whose kernel contains an additive subgroup
of finite index has finite range. -/]
theorem finite_range_of_le_ker {M : Type*} [MulOneClass M] {H : Subgroup G} [H.FiniteIndex]
    (f : G →* M) (h : H ≤ f.ker) : (Set.range f).Finite := by
  -- `f` takes its values at the representatives of the finitely many cosets of `H`.
  refine (Set.finite_range fun q : G ⧸ H ↦ f q.out).subset (Set.range_subset_iff.2 fun g ↦ ⟨g, ?_⟩)
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g
  simp only [hk, map_mul, f.mem_ker.1 (h k.property), mul_one]

end MonoidHom
