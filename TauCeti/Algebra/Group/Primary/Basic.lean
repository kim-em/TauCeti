/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Torsion

import TauCeti.Data.Nat.GCD
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic properties of primary components of commutative groups

This file records foundational properties of Mathlib's {name}`CommGroup.primaryComponent` $`G` $`n`
and {name}`AddCommGroup.primaryComponent` $`A` $`n`, the subgroup of elements annihilated by a power
of $`n`:

* Functoriality under homomorphisms and isomorphisms ({forward}`MonoidHom.map_primaryComponent_le`,
  {forward}`MulEquiv.map_primaryComponent`, {forward}`MulEquiv.primaryComponent`, and their additive
  counterparts).
* Compatibility with binary products ({forward}`CommGroup.primaryComponent_prod`,
  {forward}`CommGroup.primaryComponentProdMulEquiv`, and their additive counterparts).
* Identification of the $`n`-primary component of an $`n`-group with the whole group
  ({forward}`IsPGroup.primaryComponentEquiv` and its additive counterpart).
* Every $`n`-primary component is an $`n`-group
  ({forward}`AddCommGroup.primaryComponent.isAddPGroup`).
* Elementwise consequences of coprimality to $`p`: a $`p`-primary element killed by $`p^N \cdot m`,
  with $`m` prime to $`p`, is killed by $`p^N`
  ({forward}`TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent`); a $`p`-primary image
  of an element of finite order is the image of a $`p`-primary element
  ({forward}`TauCeti.exists_mem_primaryComponent_apply_eq`); and a $`p`-group has trivial
  $`q`-primary component for every $`q` coprime to $`p`
  ({forward}`IsAddPGroup.primaryComponent_eq_bot`).

## Main definitions and statements

* {forward}`MulEquiv.primaryComponent`, {forward}`AddEquiv.primaryComponent`
* {forward}`CommGroup.primaryComponentProdMulEquiv`,
  {forward}`AddCommGroup.primaryComponentProdAddEquiv`
* {forward}`IsPGroup.primaryComponentEquiv`, {forward}`IsAddPGroup.primaryComponentEquiv`
* {forward}`AddCommGroup.primaryComponent.isAddPGroup`
* {forward}`TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent`
* {forward}`TauCeti.exists_mem_primaryComponent_apply_eq`
* {forward}`IsAddPGroup.primaryComponent_eq_bot`
-/

public section

/-- A group homomorphism maps {lean}`CommGroup.primaryComponent G n` into
{lean}`CommGroup.primaryComponent H n`. -/
@[to_additive /-- An additive group homomorphism maps {lean}`AddCommGroup.primaryComponent G n` into
{lean}`AddCommGroup.primaryComponent H n`. -/]
theorem MonoidHom.map_primaryComponent_le {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (n : ℕ) :
    (CommGroup.primaryComponent G n).map f ≤ CommGroup.primaryComponent H n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hx
  exact CommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_pow, hk, map_one]⟩

/-- A group isomorphism maps the {lean}`n`-primary component onto the {lean}`n`-primary component.
-/
@[to_additive /-- An additive group isomorphism maps the {lean}`n`-primary component onto the
{lean}`n`-primary component. -/]
theorem MulEquiv.map_primaryComponent {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    (CommGroup.primaryComponent G n).map (e : G →* H) = CommGroup.primaryComponent H n := by
  refine le_antisymm (MonoidHom.map_primaryComponent_le (e : G →* H) n) fun y hy ↦ ?_
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  exact MonoidHom.map_primaryComponent_le (e.symm : H →* G) n ⟨y, hy, rfl⟩

/-- A group isomorphism restricts to an isomorphism between {lean}`n`-primary components. -/
@[to_additive /-- An additive group isomorphism restricts to an isomorphism between
{lean}`n`-primary components. -/]
def MulEquiv.primaryComponent {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    CommGroup.primaryComponent G n ≃* CommGroup.primaryComponent H n :=
  (e.subgroupMap (CommGroup.primaryComponent G n)).trans
    (MulEquiv.subgroupCongr (e.map_primaryComponent n))

/-- Applying {lean}`MulEquiv.primaryComponent e n` agrees with {lean}`e` on the underlying elements.
-/
@[to_additive (attr := simp)
  /-- Applying `AddEquiv.primaryComponent e n` agrees with `e` on the underlying elements. -/]
theorem MulEquiv.coe_primaryComponent_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) (x : CommGroup.primaryComponent G n) :
    (e.primaryComponent n x : H) = e x := by
  simp [MulEquiv.primaryComponent]

/-- Applying {lean}`(MulEquiv.primaryComponent e n).symm` agrees with {lean}`e.symm` on the
underlying elements. -/
@[to_additive (attr := simp)
  /-- Applying `(AddEquiv.primaryComponent e n).symm` agrees with `e.symm` on the underlying
  elements. -/]
theorem MulEquiv.coe_primaryComponent_symm_apply {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) (y : CommGroup.primaryComponent H n) :
    ((e.primaryComponent n).symm y : G) = e.symm y := by
  simp [MulEquiv.primaryComponent]

/-- The {lean}`n`-primary component of an {lean}`n`-group is isomorphic to the group itself. -/
@[to_additive /-- The {lean}`n`-primary component of an additive {lean}`n`-group is isomorphic to
the group itself. -/]
def IsPGroup.primaryComponentEquiv {G : Type*} [CommGroup G] {n : ℕ}
    (hG : IsPGroup n G) :
    CommGroup.primaryComponent G n ≃* G :=
  (MulEquiv.subgroupCongr ((Subgroup.eq_top_iff' (CommGroup.primaryComponent G n)).mpr hG)).trans
    Subgroup.topEquiv

/-- {name}`IsPGroup.primaryComponentEquiv` acts as the subtype coercion. -/
@[to_additive (attr := simp)
  /-- `IsAddPGroup.primaryComponentEquiv` acts as the subtype coercion. -/]
theorem IsPGroup.primaryComponentEquiv_apply {G : Type*} [CommGroup G] {n : ℕ}
    (hG : IsPGroup n G) (x : CommGroup.primaryComponent G n) :
    hG.primaryComponentEquiv x = x := by
  simp [IsPGroup.primaryComponentEquiv]

/-- The inverse of {name}`IsPGroup.primaryComponentEquiv` preserves the underlying element. -/
@[to_additive (attr := simp)
  /-- The inverse of `IsAddPGroup.primaryComponentEquiv` preserves the underlying element. -/]
theorem IsPGroup.coe_primaryComponentEquiv_symm_apply {G : Type*} [CommGroup G] {n : ℕ}
    (hG : IsPGroup n G) (x : G) :
    (hG.primaryComponentEquiv.symm x : G) = x := by
  simp [IsPGroup.primaryComponentEquiv]

namespace CommGroup

/-- The {lean}`n`-primary component of a binary product of commutative groups is the product of
their {lean}`n`-primary components. -/
@[to_additive primaryComponent_prod
  /-- The `n`-primary component of a binary product of additive commutative groups is the product of
  their `n`-primary components. -/]
theorem primaryComponent_prod (G H : Type*) [CommGroup G] [CommGroup H] (n : ℕ) :
    CommGroup.primaryComponent (G × H) n =
      (CommGroup.primaryComponent G n).prod (CommGroup.primaryComponent H n) := by
  ext ⟨x, y⟩
  simp only [CommGroup.mem_primaryComponent, Subgroup.mem_prod, Prod.pow_mk, Prod.mk_eq_one]
  constructor
  · rintro ⟨k, hx, hy⟩
    exact ⟨⟨k, hx⟩, ⟨k, hy⟩⟩
  · rintro ⟨⟨k₁, hx⟩, ⟨k₂, hy⟩⟩
    refine ⟨k₁ + k₂, ?_, ?_⟩
    · rw [pow_add, pow_mul, hx, one_pow]
    · rw [add_comm, pow_add, pow_mul, hy, one_pow]

/-- The {lean}`n`-primary component of a binary product of commutative groups splits as the product
of their {lean}`n`-primary components. -/
@[to_additive primaryComponentProdAddEquiv
  /-- The `n`-primary component of a binary product of additive commutative groups splits as the
  product of their `n`-primary components. -/]
def primaryComponentProdMulEquiv (G H : Type*) [CommGroup G] [CommGroup H] (n : ℕ) :
    CommGroup.primaryComponent (G × H) n ≃*
      CommGroup.primaryComponent G n × CommGroup.primaryComponent H n :=
  (MulEquiv.subgroupCongr (primaryComponent_prod G H n)).trans (Subgroup.prodEquiv _ _)

/-- The first component of {name}`CommGroup.primaryComponentProdMulEquiv` preserves the underlying
first coordinate. -/
@[to_additive (attr := simp) coe_primaryComponentProdAddEquiv_apply_fst
  /-- The first component of `AddCommGroup.primaryComponentProdAddEquiv` preserves the underlying
  first coordinate. -/]
theorem coe_primaryComponentProdMulEquiv_apply_fst (G H : Type*) [CommGroup G] [CommGroup H]
    (n : ℕ) (x : CommGroup.primaryComponent (G × H) n) :
    ((primaryComponentProdMulEquiv G H n x).1 : G) = x.val.1 := by
  rw [primaryComponentProdMulEquiv, MulEquiv.trans_apply]
  exact congrArg Prod.fst (MulEquiv.subgroupCongr_apply (primaryComponent_prod G H n) x)

/-- The second component of {name}`CommGroup.primaryComponentProdMulEquiv` preserves the underlying
second coordinate. -/
@[to_additive (attr := simp) coe_primaryComponentProdAddEquiv_apply_snd
  /-- The second component of `AddCommGroup.primaryComponentProdAddEquiv` preserves the underlying
  second coordinate. -/]
theorem coe_primaryComponentProdMulEquiv_apply_snd (G H : Type*) [CommGroup G] [CommGroup H]
    (n : ℕ) (x : CommGroup.primaryComponent (G × H) n) :
    ((primaryComponentProdMulEquiv G H n x).2 : H) = x.val.2 := by
  rw [primaryComponentProdMulEquiv, MulEquiv.trans_apply]
  exact congrArg Prod.snd (MulEquiv.subgroupCongr_apply (primaryComponent_prod G H n) x)

/-- The inverse of {name}`CommGroup.primaryComponentProdMulEquiv` preserves underlying coordinates.
-/
@[to_additive (attr := simp) coe_primaryComponentProdAddEquiv_symm_apply
  /-- The inverse of `AddCommGroup.primaryComponentProdAddEquiv` preserves underlying
  coordinates. -/]
theorem coe_primaryComponentProdMulEquiv_symm_apply (G H : Type*) [CommGroup G] [CommGroup H]
    (n : ℕ) (x : CommGroup.primaryComponent G n) (y : CommGroup.primaryComponent H n) :
    ((primaryComponentProdMulEquiv G H n).symm (x, y) : G × H) = (x.val, y.val) := by
  rw [primaryComponentProdMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply]
  rfl

end CommGroup

namespace AddCommGroup

/-- Every element of {lean}`AddCommGroup.primaryComponent A n` is annihilated by a power of
{lean}`n`. -/
theorem primaryComponent.isAddPGroup (A : Type*) [AddCommGroup A] (n : ℕ) :
    IsAddPGroup n (AddCommGroup.primaryComponent A n) := by
  intro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hx
  exact ⟨k, Subtype.ext hk⟩

end AddCommGroup

namespace TauCeti

variable {p : ℕ}

/-- A {lean}`p`-primary element killed by $`p^N \cdot m`, with {lean}`m` prime to {lean}`p`, is
killed by $`p^N`. Here {lean}`p` need not be prime, and the ambient monoid need not be a group. -/
theorem AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent {M : Type*} [AddCommMonoid M]
    {N m : ℕ} (hm : p.Coprime m) {x : M} (hA : (p ^ N * m) • x = 0)
    (hx : x ∈ AddCommMonoid.primaryComponent M p) : p ^ N • x = 0 := by
  obtain ⟨k, hk⟩ := AddCommMonoid.mem_primaryComponent.mp hx
  have hcop : (addOrderOf x).Coprime m :=
    Nat.Coprime.coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero hk) (hm.pow_left k)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (hcop.dvd_of_dvd_mul_right (addOrderOf_dvd_of_nsmul_eq_zero hA))

/-- *A {lean}`p`-primary image of an element of finite order has a {lean}`p`-primary preimage.* For
a homomorphism {lean}`f` of additive commutative monoids and an element {lean}`m` of finite order
with {lean}`f m` in the {lean}`p`-primary component, some element of the {lean}`p`-primary component
has the same image. Here {lean}`p` need not be prime: the order of {lean}`m` splits as $`a \cdot c`
with $`a \mid p^{\operatorname{addOrderOf}(m)}` and $`c` prime to {lean}`p`
({name}`Nat.exists_eq_mul_dvd_pow_coprime`), and a multiple of $`c \cdot m` is the preimage. -/
theorem exists_mem_primaryComponent_apply_eq {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) {m : M} (hm : IsOfFinAddOrder m)
    (hfm : f m ∈ AddCommMonoid.primaryComponent N p) :
    ∃ m' ∈ AddCommMonoid.primaryComponent M p, f m' = f m := by
  obtain ⟨k, hk⟩ := hfm
  obtain ⟨a, c, hac, hap, hcp⟩ := Nat.exists_eq_mul_dvd_pow_coprime hm.addOrderOf_pos.ne' p
  have hcop : c.Coprime (addOrderOf (f m)) :=
    (hcp.pow_right k).of_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hk)
  obtain ⟨b, hb⟩ := exists_nsmul_eq_self_of_coprime hcop
  refine ⟨b • c • m, ⟨addOrderOf m, ?_⟩, by simpa only [map_nsmul] using hb⟩
  rw [smul_comm _ b, smul_smul (p ^ _) c, addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((dvd_of_eq hac).trans (mul_dvd_mul_right hap c)), smul_zero]

end TauCeti

/-- *A {lean}`p`-group has no {lean}`q`-primary elements* for {lean}`q` coprime to {lean}`p`, for
instance a prime $`q \ne p` when {lean}`p` is prime: the whole group, a {lean}`p`-group, is disjoint
from the {lean}`q`-primary component, a {lean}`q`-group ({name}`IsAddPGroup.disjoint_of_coprime`).
-/
theorem IsAddPGroup.primaryComponent_eq_bot {p : ℕ} {M : Type*} [AddCommGroup M]
    (h : IsAddPGroup p M) {q : ℕ} (hpq : p.Coprime q) :
    AddCommGroup.primaryComponent M q = ⊥ :=
  top_disjoint.mp ((h.to_addSubgroup ⊤).disjoint_of_coprime
    (AddCommGroup.primaryComponent.isAddPGroup M q) hpq)
