/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IndexNSmul

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.Algebra.Group.Prod
import TauCeti.GroupTheory.Index.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of $`n \cdot G` in a finitely generated commutative group

Mathlib's {module}`Mathlib.GroupTheory.IndexNSmul` computes the index of the image of the
multiplication-by-$`n` map $`\operatorname{nsmulAddMonoidHom}(n)` on a group that is *free* and
finitely generated as a $`\mathbb{Z}`-module: {name}`AddSubgroup.index_range_nsmul` gives
$`n^{\operatorname{finrank}(\mathbb{Z}, M)}`. This file drops freeness.

## Main results

* {forward}`AddSubgroup.index_range_nsmul_of_fg`: *the index of $`n \cdot G` in a finitely generated
  commutative group* $`G` is $`n^{\operatorname{finrank}(\mathbb{Z}, G)} \cdot \#G[n]`, where
  $`G[n]` is the $`n`-torsion subgroup. Over a free group the torsion factor is $`1` and this is
  Mathlib's {name}`AddSubgroup.index_range_nsmul`; the extra factor is exactly what torsion
  contributes. The
  proof runs the structure theorem {name}`AddCommGroup.equiv_free_prod_directSum_zmod` and reduces
  to the free case on the free part and to a counting argument on the finite part.
* {forward}`Subgroup.index_range_powMonoidHom_of_fg`: the same count for a group written
  multiplicatively,
  $`(G : G^n) = n^{\operatorname{finrank}(\mathbb{Z}, \operatorname{Additive}(G))} \cdot \#G[n]`,
  the form that applies to unit groups such as the $`S`-units of a number field.
* {forward}`Subgroup.index_range_pow_mul_card_ker` and its additive form
  {forward}`AddSubgroup.index_range_nsmul_mul_card_ker`: for a subgroup $`U \le G` of finite index,
  $`(G : nG) \cdot \#U[n] = \#G[n] \cdot (U : nU)`. It is stated multiplicatively as well so that it
  applies to unit groups such as $`K^x`, whose $`n`-th power classes it counts. This is the
  cross-multiplied form of "$`(G : nG) / \#G[n]` is unchanged on passing to a finite-index
  subgroup", and only the cross-multiplied form is asserted: nothing here forces $`G[n]` finite or
  the indices nonzero, and {name}`Nat.card` and {name}`Subgroup.index` are both $`0` on infinite
  arguments, so neither ratio need be defined.
* {forward}`Subgroup.subgroupOf_ker_powMonoidHom` and its additive form
  {forward}`AddSubgroup.addSubgroupOf_ker_nsmulAddMonoidHom`: $`G[n] \cap U = U[n]` inside $`U`.
* {forward}`MulEquiv.map_ker_powMonoidHom`, {forward}`MulEquiv.card_ker_powMonoidHom` and
  {forward}`MulEquiv.index_range_powMonoidHom`, with their additive forms
  {forward}`AddEquiv.map_ker_nsmulAddMonoidHom`, {forward}`AddEquiv.card_ker_nsmulAddMonoidHom` and
  {forward}`AddEquiv.index_range_nsmulAddMonoidHom`: an equivalence carries $`G[n]` onto $`H[n]`, so
  preserves its cardinality, and preserves the index of $`G^n`. The first is the kernel counterpart
  of Mathlib's {name}`MulEquiv.map_range_powMonoidHom`.

The exact count, not merely finiteness of the index, is what turns an index computation into a rank
computation: solved for the rank,
$`(G : nG) = n^{\operatorname{finrank}(\mathbb{Z}, G)} \cdot \#G[n]` converts a bound on
$`(G : nG)` (for instance one coming from the cardinality of a Selmer group in an $`n`-descent) into
a bound on $`\operatorname{finrank}(\mathbb{Z}, G)`. Finiteness of the index alone, which Mathlib's
{name}`Subgroup.finiteIndex_range_powMonoidHom_of_fg` supplies, carries no rank information, and the
free case does not apply to groups with torsion such as the $`S`-units of a number field.

The declarations whose comments name a source are adapted from Michael Stoll's elliptic-curves
formalisation ([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves],
[EllipticCurves/Mathlib/SelmerGroup.lean][SelmerGroup] at commit
[66889eada51a][EllipticCurves-66889ea], Apache 2.0, by Michael Stoll). Following this repository's
convention for adapted material, the upstream authorship is credited here rather than in the
copyright header.

*Not ported from that file*, because Mathlib or this repository already has them: its lemma giving
$`\mathbb{Z}`-module finiteness of the additive group and lemma deducing finite generation from
$`\mathbb{Z}`-module finiteness (Mathlib's {name}`AddMonoid.FG.to_moduleFinite_int` and
{name}`Module.Finite.iff_addGroup_fg` composed with {name}`AddGroup.fg_iff_mul_fg`), finiteness
lemma for finitely generated groups of finite exponent
({name}`CommGroup.finite_of_fg_isMulTorsion`), finiteness lemma for the quotient by $`n`-th powers
({name}`Subgroup.finiteIndex_range_powMonoidHom_of_fg`), {name}`Subgroup.card_ker_mul_card_range`
and lemma equating the index of the range with the cardinality of the kernel
({name}`AddSubgroup.index_range`, which needs only {name}`AddSubgroup.FiniteIndex` on the kernel
rather than a finite ambient group, so the counting lemma that derived it is unnecessary), lemma
computing the kernel of multiplication by $`n`
({name}`AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree` through
{name}`AddMonoidHom.ker_eq_bot_iff`), its range lemma for products and kernel lemma for products
({name}`AddMonoidHom.range_prodMap` and {name}`AddMonoidHom.ker_prodMap`, which apply via
{name}`nsmulAddMonoidHom_prod` from {module}`TauCeti.Algebra.Group.Prod`), and its lemma that
subgroups of finitely generated commutative groups are finitely generated and
[Group.fg\_of\_fg\_ker\_of\_fg\_range][SelmerGroup-122] (Mathlib's
{name}`CommGroup.isMulFG_subgroup` and {name}`IsMulFG.of_ker_le`). Its lemma that a finite module
has rank zero is replaced by Mathlib's {name}`Module.IsTorsion.rank_eq_zero`
applied to {name}`isAddTorsion_of_finite`.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[SelmerGroup]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/SelmerGroup.lean
[SelmerGroup-122]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/SelmerGroup.lean#L122
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
-/

public section

open Module

namespace Subgroup

variable {G : Type*} [CommGroup G]

/-- The {lean}`n`-torsion of {lean}`G` met with a subgroup {lean}`U` is the {lean}`n`-torsion of
{lean}`U`: $`G[n] \cap U = U[n]` as subgroups of {lean}`U`. This is the kernel counterpart of
Mathlib's {name}`Subgroup.subgroupOf_map_powMonoidHom_eq_range`. -/
@[to_additive /-- The {lean}`n`-torsion of {lean}`G` met with a subgroup {lean}`U` is the
{lean}`n`-torsion of {lean}`U`: $`G[n] \cap U = U[n]` as subgroups of {lean}`U`. This is the kernel
counterpart of Mathlib's {name}`AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range`. -/]
theorem subgroupOf_ker_powMonoidHom (U : Subgroup G) (n : ℕ) :
    (powMonoidHom (α := G) n).ker.subgroupOf U = (powMonoidHom (α := U) n).ker := by
  ext
  simp [mem_subgroupOf, Subtype.ext_iff]

/-- *For a subgroup {lean}`U` of finite index in a commutative group {lean}`G` and any {lean}`n`,
$`(G : G^n) \cdot \#U[n] = \#G[n] \cdot (U : U^n)`,* where $`G^n` is the subgroup of {lean}`n`-th
powers and $`G[n]` the {lean}`n`-torsion subgroup. This is the cross-multiplied form of
"$`(G : G^n) / \#G[n]` is unchanged on passing to a finite-index subgroup"; it is the product, not
the quotient statement, that holds at this generality, since with $`G[n]` not assumed finite
{name}`Nat.card` and {name}`Subgroup.index` may both be $`0` and neither ratio need be defined. -/
-- Adapted from `AddSubgroup.index_range_nsmul_mul_card_ker` in Michael Stoll's `EllipticCurves`
-- (`EllipticCurves/Mathlib/SelmerGroup.lean`, pin `66889eada51a`), stated here multiplicatively.
-- The proof here instead specialises `MonoidHom.index_range_mul_index_mul_card_inf_ker`.
@[to_additive /-- *For a subgroup {lean}`U` of finite index in a commutative group {lean}`G` and any
{lean}`n`, $`(G : nG) \cdot \#U[n] = \#G[n] \cdot (U : nU)`.* This is the cross-multiplied form of
"$`(G : nG) / \#G[n]` is unchanged on passing to a finite-index subgroup"; it is the product, not
the quotient statement, that holds at this generality, since with $`G[n]` not assumed finite
{name}`Nat.card` and {name}`AddSubgroup.index` may both be $`0` and neither ratio need be defined.
-/]
theorem index_range_pow_mul_card_ker (U : Subgroup G) [U.FiniteIndex] (n : ℕ) :
    (powMonoidHom (α := G) n).range.index * Nat.card (powMonoidHom (α := U) n).ker =
      Nat.card (powMonoidHom (α := G) n).ker * (powMonoidHom (α := U) n).range.index := by
  set φG := powMonoidHom (α := G) n
  set φU := powMonoidHom (α := U) n
  -- `Uⁿ = φG(U)` sits in `U` with index `(U : Uⁿ)`
  have hBU : U.map φG ≤ U := by
    rintro _ ⟨u, hu, rfl⟩
    exact U.pow_mem hu n
  have hmap : (U.map φG).index = φU.range.index * U.index := by
    rw [← relIndex_mul_index hBU, relIndex, subgroupOf_map_powMonoidHom_eq_range]
  -- `U ⊓ G[n]` is `U[n]`
  have hker : Nat.card ↥(U ⊓ φG.ker) = Nat.card φU.ker := by
    rw [inf_comm, ← subgroupOf_map_subtype, card_map_of_injective U.subtype_injective,
      subgroupOf_ker_powMonoidHom]
  -- `(G : Gⁿ) · (G : U) · #(U ⊓ G[n]) = (G : Uⁿ) · #G[n]`; cancel `(G : U)`
  have h := φG.index_range_mul_index_mul_card_inf_ker U
  rw [hmap, hker] at h
  refine mul_right_cancel₀ (FiniteIndex.index_ne_zero (H := U)) ?_
  calc φG.range.index * Nat.card φU.ker * U.index
      = φG.range.index * U.index * Nat.card φU.ker := by ac_rfl
    _ = φU.range.index * U.index * Nat.card φG.ker := h
    _ = Nat.card φG.ker * φU.range.index * U.index := by ac_rfl

end Subgroup

namespace MulEquiv

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- A multiplicative equivalence maps $`G[n]`, the kernel of the {lean}`n`-th power map on
{lean}`G`, onto $`H[n]`. This is the kernel counterpart of Mathlib's
{name}`MulEquiv.map_range_powMonoidHom`. -/
-- The additive form is adapted from `AddEquiv.map_ker_nsmulAddMonoidHom` in Michael Stoll's
-- `EllipticCurves` (`EllipticCurves/Mathlib/SelmerGroup.lean`, pin `66889eada51a`).
@[to_additive /-- An additive equivalence maps $`G[n]`, the kernel of multiplication by {lean}`n` on
{lean}`G`, onto $`H[n]`. This is the kernel counterpart of Mathlib's
{name}`AddEquiv.map_range_nsmulAddMonoidHom`. -/]
lemma map_ker_powMonoidHom (e : G ≃* H) (n : ℕ) :
    ((powMonoidHom n : G →* G).ker).map e.toMonoidHom = (powMonoidHom n : H →* H).ker := by
  ext x
  rw [Subgroup.mem_map_equiv]
  simp only [MonoidHom.mem_ker, powMonoidHom_apply]
  rw [← map_pow, EmbeddingLike.map_eq_one_iff]

/-- The number of {lean}`n`-th roots of unity is invariant under multiplicative equivalence: the
kernels of the {lean}`n`-th power maps on {lean}`G` and {lean}`H` have the same cardinality. -/
@[to_additive /-- The size of the {lean}`n`-torsion is invariant under additive equivalence: the
kernels of multiplication by {lean}`n` on {lean}`G` and {lean}`H` have the same cardinality. -/]
theorem card_ker_powMonoidHom (e : G ≃* H) (n : ℕ) :
    Nat.card (powMonoidHom n : G →* G).ker = Nat.card (powMonoidHom n : H →* H).ker := by
  rw [← e.map_ker_powMonoidHom n]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).toEquiv

/-- The index of the {lean}`n`-th powers is invariant under multiplicative equivalence. -/
-- The additive form is adapted from `AddEquiv.index_range_nsmulAddMonoidHom` in Michael Stoll's
-- `EllipticCurves` (`EllipticCurves/Mathlib/SelmerGroup.lean`, pin `66889eada51a`).
@[to_additive /-- The index of $`n \cdot G` is invariant under additive equivalence. -/]
theorem index_range_powMonoidHom (e : G ≃* H) (n : ℕ) :
    (powMonoidHom n : G →* G).range.index = (powMonoidHom n : H →* H).range.index := by
  rw [← e.map_range_powMonoidHom n, Subgroup.index_map_equiv]

end MulEquiv

namespace AddSubgroup

open Module in
/-- The case $`n = 0` of {forward}`AddSubgroup.index_range_nsmul_of_fg`: the range is trivial and
the kernel is everything, so both sides are {lean}`Nat.card G` (for finite {lean}`G` the rank is
$`0`, and for infinite {lean}`G` both sides vanish). -/
private theorem index_range_zero_nsmul (G : Type*) [AddCommGroup G] :
    (nsmulAddMonoidHom (α := G) 0).range.index =
      0 ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) 0).ker := by
  have h0 : nsmulAddMonoidHom (α := G) 0 = 0 := by ext; simp
  rw [h0, AddMonoidHom.range_zero, AddMonoidHom.ker_zero, AddSubgroup.index_bot,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  rcases finite_or_infinite G with hG | hG
  · simp [Module.IsTorsion.finrank_eq_zero
    (isAddTorsion_iff_isTorsion_int.mp (isAddTorsion_of_finite (G := G)))]
  · simp [Nat.card_eq_zero_of_infinite]

open scoped DirectSum in
/-- *The index of $`n \cdot G` in a finitely generated commutative group* {lean}`G` is
$`n^{\operatorname{finrank}(\mathbb{Z}, G)} \cdot \#G[n]`, where $`G[n]` is the {lean}`n`-torsion
subgroup.

This extends Mathlib's {name}`AddSubgroup.index_range_nsmul`, which is the free case: there the
torsion subgroup is trivial and the second factor is $`1`. -/
-- Adapted from `AddSubgroup.index_range_nsmul_of_fg` in Michael Stoll's `EllipticCurves`
-- (`EllipticCurves/Mathlib/SelmerGroup.lean`, pin `66889eada51a`). Two steps are discharged from
-- Mathlib rather than from the source's own helpers: `AddSubgroup.index_range` replaces its
-- `AddMonoidHom.index_range_eq_card_ker`, and `Module.IsTorsion.rank_eq_zero` replaces its
-- `Module.rank_eq_zero_of_finite`.
theorem index_range_nsmul_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact index_range_zero_nsmul G
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx : (nsmulAddMonoidHom (α := G) n).range.index
      = (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).range.index :=
    AddEquiv.index_range_nsmulAddMonoidHom eqv n
  have hker : Nat.card (nsmulAddMonoidHom (α := G) n).ker
      = Nat.card (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).ker :=
    eqv.card_ker_nsmulAddMonoidHom n
  have hrk : finrank ℤ G = r := by
    have h1 : Module.rank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      set π := LinearMap.fst ℤ (Fin r →₀ ℤ) (⨁ i, ZMod (p i ^ e i))
      have h0 : Module.rank ℤ (LinearMap.ker π) = 0 := by
        rw [LinearMap.ker_fst, ← LinearMap.range_inr,
          rank_range_of_injective _ LinearMap.inr_injective]
        exact Module.IsTorsion.rank_eq_zero
          (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
      rw [← π.rank_range_add_rank_ker, LinearMap.range_eq_top.mpr Prod.fst_surjective, rank_top,
        rank_finsupp_self', Cardinal.mk_fin, h0, add_zero]
    rw [eqv.toIntLinearEquiv.finrank_eq]
    exact finrank_eq_of_rank_eq h1
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn)
  -- multiplication by `n` on a product is componentwise, so it is `AddMonoidHom.prodMap`
  rw [hidx, hker, hrk, nsmulAddMonoidHom_prod, AddMonoidHom.range_prodMap, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul, AddSubgroup.index_range,
    AddMonoidHom.ker_prodMap, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, hkerF]
  simp

end AddSubgroup

/-- The index of the {lean}`n`-th powers in {lean}`Multiplicative G` is the index of the multiples
of {lean}`n` in the additive group {lean}`G`. -/
@[simp]
theorem TauCeti.Subgroup.index_range_powMonoidHom_multiplicative
    (G : Type*) [AddCommGroup G] (n : ℕ) :
    (powMonoidHom (α := Multiplicative G) n).range.index =
      (nsmulAddMonoidHom (α := G) n).range.index := by
  have h : powMonoidHom (α := Multiplicative G) n =
      AddMonoidHom.toMultiplicative (nsmulAddMonoidHom n) := by
    ext x
    simp
  rw [h, MonoidHom.coe_toMultiplicative_range, AddSubgroup.index_toSubgroup]

namespace Subgroup

/-- *The index of the {lean}`n`-th powers in a finitely generated commutative group* {lean}`G` is
$`n^{\operatorname{finrank}(\mathbb{Z}, \operatorname{Additive}(G))} \cdot \#G[n]`, where $`G[n]` is
the {lean}`n`-torsion subgroup. This is {name}`AddSubgroup.index_range_nsmul_of_fg` read in
{lean}`Additive G`. -/
theorem index_range_powMonoidHom_of_fg (G : Type*) [CommGroup G] [Group.FG G] (n : ℕ) :
    (powMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom (α := G) n).ker := by
  have h : (powMonoidHom (α := G) n).toAdditive = nsmulAddMonoidHom n := by
    ext x
    simp
  have := AddSubgroup.index_range_nsmul_of_fg (Additive G) n
  rwa [← h, MonoidHom.coe_toAdditive_range, MonoidHom.coe_toAdditive_ker,
    index_toAddSubgroup] at this

/-- The index of the {lean}`n`-th powers in a product is the product of the indices. -/
@[simp]
theorem index_range_powMonoidHom_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    (powMonoidHom n : A × B →* A × B).range.index =
      (powMonoidHom n : A →* A).range.index * (powMonoidHom n : B →* B).range.index := by
  rw [range_powMonoidHom_prod, index_prod]

/-- The {lean}`n`-torsion of a product has cardinality the product of the cardinalities. -/
theorem card_ker_powMonoidHom_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    Nat.card (powMonoidHom n : A × B →* A × B).ker =
      Nat.card (powMonoidHom n : A →* A).ker * Nat.card (powMonoidHom n : B →* B).ker := by
  rw [powMonoidHom_prod, MonoidHom.ker_prodMap, Nat.card_congr (prodEquiv _ _).toEquiv,
    Nat.card_prod]

end Subgroup

end
