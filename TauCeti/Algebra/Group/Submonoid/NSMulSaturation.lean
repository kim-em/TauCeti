/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Saturation
public import Mathlib.GroupTheory.Subgroup.Saturated
public import TauCeti.Algebra.Group.Submonoid.GroupCompletion
import TauCeti.Algebra.Group.Submonoid.Membership
import scripts.DocRoles

set_option doc.verso true

/-!
# Saturation of a submonoid by positive powers

Given a submonoid $`s` of a commutative monoid $`M`, its _saturation_ is the submonoid of all
elements whose positive power lies in $`s`, that is
$`\{x \in M \mid \exists n, 0 < n \land x^n \in s\}`. This is the least
{forward}`Submonoid.PowSaturated` submonoid containing $`s` (a submonoid $`t` is
{forward}`Submonoid.PowSaturated` when $`x^n \in t` forces $`n = 0` or $`x \in t`; the
{forward}`Submonoid.PowSaturated` predicate itself is preserved by {name}`Submonoid.comap` and
$`\sqcap` over any monoid). Applying saturation to an already {forward}`Submonoid.PowSaturated`
submonoid is a no-op, and saturation commutes with pullbacks along monoid homomorphisms and with
binary intersections.

For a submonoid $`s` of a commutative group $`G`, saturating $`s` inside the subgroup it generates
yields the intersection of {forward}`Submonoid.powSaturation` of $`s` with the submonoid underlying
({name}`Subgroup.toSubmonoid`) {name}`Subgroup.closure` of $`s`, viewed as a {name}`Set` of $`G`,
which generates the same subgroup as $`s`, embeds canonically into {name}`Subgroup.closure` of $`s`,
viewed as a {name}`Set` of $`G` via {forward}`Submonoid.powSaturationInfClosureToGroupClosure`
applied to $`s`, is canonically isomorphic to {forward}`Submonoid.powSaturation` of the pullback
({name}`Submonoid.comap`) of $`s` along {name}`Subgroup.subtype` of {name}`Subgroup.closure` of
$`s`, and characterizes when the pullback of $`s` to its generated subgroup is saturated.

Multiplicative declarations are translated with {attr}`@[to_additive]` to their additive
counterparts, e.g. {forward}`Submonoid.powSaturation` becomes
{forward}`AddSubmonoid.nsmulSaturation` and {forward}`Submonoid.mem_powSaturation` becomes
{forward}`AddSubmonoid.mem_nsmulSaturation` (together with additive compatibility lemmas with
{name}`AddSubmonoid.toGroupClosure`).

## Main results

* {forward}`Submonoid.powSaturated_map_prod_id`: the image under $`n \mapsto (f n, n)` is saturated
  exactly when the source submonoid is saturated, provided positive powers are injective on the
  target.
* {forward}`Submonoid.PowSaturated.comap` and {forward}`Submonoid.PowSaturated.inf`:
  {forward}`Submonoid.PowSaturated` is preserved by pullbacks and binary intersections.
* {forward}`Submonoid.MulSaturated.powSaturated`: a submonoid saturated under products, such as a
  face of an affine semigroup, is {forward}`Submonoid.PowSaturated`.
* {forward}`Submonoid.powSaturation`: the elements of $`M` having a positive power in $`s`.
* {forward}`Submonoid.mem_powSaturation`: the membership criterion.
* {forward}`Submonoid.le_powSaturation`: $`s` is contained in its saturation.
* {forward}`Submonoid.powSaturation_mono`: the saturation is monotone in $`s`.
* {forward}`Submonoid.powSaturated_powSaturation`: the saturation is
  {forward}`Submonoid.PowSaturated`.
* {forward}`Submonoid.powSaturation_le_iff_le`: the saturation is the least
  {forward}`Submonoid.PowSaturated` submonoid containing $`s`.
* {forward}`Submonoid.powSaturation_eq_self` and
  {forward}`Submonoid.powSaturated_iff_powSaturation_eq`: a submonoid is
  {forward}`Submonoid.PowSaturated` iff it equals its saturation.
* {forward}`Submonoid.powSaturation_comap` and {forward}`Submonoid.powSaturation_inf`: saturation
  commutes with {name}`Submonoid.comap` and $`\sqcap`.
* {forward}`AddMonoidHom.mem_powSaturation_mrange_toMultiplicative`: the saturation of the range of
  the multiplicative form of an additive monoid homomorphism is the saturation of its range.
* {forward}`Submonoid.subgroupClosure_powSaturation_inf_closure`,
  {forward}`Submonoid.powSaturationInfClosureToGroupClosure`,
  {forward}`Submonoid.powSaturationInfClosureEquiv`, and
  {forward}`Submonoid.powSaturated_comap_subtype_closure_iff`: saturation inside the generated
  subgroup.
-/

public section

namespace Submonoid

section Monoid

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The image of {lean}`s` under $`n \mapsto (f n, n)` is {name}`PowSaturated` exactly when
{lean}`s` is, provided nonzero powers are injective on the first coordinate {lean}`M`. -/
@[to_additive AddSubmonoid.nsmulSaturated_map_prod_id
/-- The image of `s` under `n ↦ (f n, n)` is `NSMulSaturated` exactly when `s` is,
provided nonzero natural multiples are injective on the first coordinate `M`. -/]
theorem powSaturated_map_prod_id {N M : Type*} [Monoid N] [Monoid M]
    [HasUniqueRoots M] (s : Submonoid N) (f : N →* M) :
    (s.map (f.prod (MonoidHom.id N))).PowSaturated ↔ s.PowSaturated := by
  constructor
  · intro h a n hn
    have hmem : (f n, n) ^ a ∈ s.map (f.prod (MonoidHom.id N)) :=
      ⟨n ^ a, hn, Prod.ext (map_pow f n a) rfl⟩
    exact (h hmem).imp_right fun hgraph =>
      ((s.mem_map_prod_id_iff f (f n, n)).mp hgraph).1
  · rintro h a ⟨m, n⟩ hmem
    by_cases ha : a = 0
    · exact Or.inl ha
    · have hgraph := (s.mem_map_prod_id_iff f (m ^ a, n ^ a)).mp hmem
      exact Or.inr ((s.mem_map_prod_id_iff f (m, n)).mpr
        ⟨(h hgraph.1).resolve_left ha,
          pow_left_injective ha (hgraph.2.trans (map_pow f n a))⟩)

/-- The pullback of a {name}`PowSaturated` submonoid along a monoid homomorphism is
{name}`PowSaturated`. -/
@[to_additive /-- The pullback of an {name}`AddSubmonoid.NSMulSaturated` additive submonoid along an
additive monoid homomorphism is {name}`AddSubmonoid.NSMulSaturated`. -/]
theorem PowSaturated.comap {s : Submonoid M} (hs : s.PowSaturated) (f : N →* M) :
    (s.comap f).PowSaturated :=
  fun _ _ h => hs (by simpa [map_pow] using h)

/-- The intersection of two {name}`PowSaturated` submonoids is {name}`PowSaturated`. -/
@[to_additive /-- The intersection of two {name}`AddSubmonoid.NSMulSaturated` additive submonoids is
{name}`AddSubmonoid.NSMulSaturated`. -/]
theorem PowSaturated.inf {s t : Submonoid M} (hs : s.PowSaturated) (ht : t.PowSaturated) :
    (s ⊓ t).PowSaturated := fun _ _ h => by
  rcases hs h.1 with rfl | hxs
  · exact Or.inl rfl
  · exact (ht h.2).imp_right fun hxt => ⟨hxs, hxt⟩

/-- A submonoid that contains both factors of each of its products is {name}`PowSaturated`: it
contains a positive power of an element only if it contains the element. -/
@[to_additive /-- An additive submonoid that contains both summands of each of its sums, such as a
face of an affine semigroup, is {name}`AddSubmonoid.NSMulSaturated`: it contains a positive multiple
of an element only if it contains the element. -/]
theorem MulSaturated.powSaturated {s : Submonoid M} (hs : s.MulSaturated) : s.PowSaturated := by
  rintro (_ | n) x hx
  · exact Or.inl rfl
  · exact Or.inr (hs (by rwa [pow_succ] at hx)).2

end Monoid

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

/-- The saturation of a submonoid {lean}`s` is the submonoid of elements whose positive power lies
in {lean}`s`, {lean}`{x | ∃ n, 0 < n ∧ x ^ n ∈ s}`. It is the least {name}`PowSaturated` submonoid
containing {lean}`s`. -/
@[to_additive /-- The saturation of an additive submonoid {lean}`s` is the additive submonoid of
elements whose positive multiple lies in {lean}`s`, {lean}`{x | ∃ n, 0 < n ∧ n • x ∈ s}`. It is the
least {name}`AddSubmonoid.NSMulSaturated` additive submonoid containing {lean}`s`. -/]
def powSaturation (s : Submonoid M) : Submonoid M where
  carrier := {x | ∃ n, 0 < n ∧ x ^ n ∈ s}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨n, hnpos, hnx⟩ : ∃ n, 0 < n ∧ x ^ n ∈ s := hx
    obtain ⟨m, hmpos, hmy⟩ : ∃ m, 0 < m ∧ y ^ m ∈ s := hy
    have hkx : x ^ (n * m) ∈ s := by rw [Nat.mul_comm, pow_mul' x m n]; exact pow_mem hnx m
    have hky : y ^ (n * m) ∈ s := by rw [Nat.mul_comm, pow_mul y m n]; exact pow_mem hmy n
    exact ⟨n * m, Nat.mul_pos hnpos hmpos, by simpa [mul_pow] using mul_mem hkx hky⟩

/-- An element belongs to the saturation of {lean}`s` if and only if some positive power of it lies
in {lean}`s`. -/
@[to_additive (attr := simp) /-- An element belongs to the saturation of an additive submonoid
{lean}`s` if and only if some positive multiple of it lies in {lean}`s`. -/]
theorem mem_powSaturation {s : Submonoid M} {x : M} :
    x ∈ s.powSaturation ↔ ∃ n, 0 < n ∧ x ^ n ∈ s :=
  Iff.rfl

/-- Every submonoid is contained in its saturation. -/
@[to_additive (attr := simp) /-- Every additive submonoid is contained in its saturation. -/]
theorem le_powSaturation {s : Submonoid M} : s ≤ s.powSaturation :=
  fun _ hx => mem_powSaturation.2 ⟨1, by simpa [pow_one] using hx⟩

/-- The saturation is monotone in the submonoid. -/
@[to_additive (attr := gcongr) /-- The saturation is monotone in the additive submonoid. -/]
theorem powSaturation_mono {s t : Submonoid M} (hst : s ≤ t) :
    s.powSaturation ≤ t.powSaturation := by
  rintro x hx
  obtain ⟨n, hnpos, hnx⟩ : ∃ n, 0 < n ∧ x ^ n ∈ s := mem_powSaturation.mp hx
  exact mem_powSaturation.2 ⟨n, hnpos, hst hnx⟩

/-- The saturation of a submonoid is itself {name}`PowSaturated`. -/
@[to_additive (attr := simp) /-- The saturation of an additive submonoid is itself
{name}`AddSubmonoid.NSMulSaturated`. -/]
theorem powSaturated_powSaturation {s : Submonoid M} : PowSaturated s.powSaturation := by
  intro n g hng
  obtain ⟨k, hkpos, hkg⟩ : ∃ k, 0 < k ∧ (g ^ n) ^ k ∈ s := mem_powSaturation.mp hng
  by_cases hn0 : n = 0
  · left; exact hn0
  · right
    exact mem_powSaturation.2 ⟨k * n, Nat.mul_pos hkpos (Nat.pos_of_ne_zero hn0),
      by rw [pow_mul' g k n]; exact hkg⟩

/-- The saturation of {lean}`s` is contained in the {name}`PowSaturated` submonoid {lean}`t` if and
only if {lean}`s` is: the saturation is the least {name}`PowSaturated` submonoid containing
{lean}`s`. -/
@[to_additive /-- The saturation of {lean}`s` is contained in the
{name}`AddSubmonoid.NSMulSaturated` additive submonoid {lean}`t` if and only if {lean}`s` is: the
saturation is the least {name}`AddSubmonoid.NSMulSaturated` additive submonoid containing {lean}`s`.
-/]
theorem powSaturation_le_iff_le {s t : Submonoid M} (ht : PowSaturated t) :
    s.powSaturation ≤ t ↔ s ≤ t :=
  ⟨fun h => le_trans le_powSaturation h,
   fun h => by
     rintro x hx
     obtain ⟨n, hnpos, hnx⟩ : ∃ n, 0 < n ∧ x ^ n ∈ s := mem_powSaturation.mp hx
     exact Or.resolve_left (ht (h hnx)) (Nat.pos_iff_ne_zero.mp hnpos)⟩

/-- The saturation of an already {name}`PowSaturated` submonoid {lean}`s` is {lean}`s` itself. -/
@[to_additive (attr := simp) /-- The saturation of an already {name}`AddSubmonoid.NSMulSaturated`
additive submonoid {lean}`s` is {lean}`s` itself. -/]
theorem powSaturation_eq_self {s : Submonoid M} (hs : PowSaturated s) : s.powSaturation = s := by
  apply le_antisymm
  · exact (powSaturation_le_iff_le (s := s) (t := s) hs).mpr (le_refl s)
  · exact le_powSaturation

/-- A submonoid is {name}`PowSaturated` if and only if it equals its own saturation. -/
@[to_additive /-- An additive submonoid is {name}`AddSubmonoid.NSMulSaturated` if and only if it
equals its own saturation. -/]
theorem powSaturated_iff_powSaturation_eq {s : Submonoid M} :
    PowSaturated s ↔ s.powSaturation = s :=
  ⟨powSaturation_eq_self, fun h => h ▸ powSaturated_powSaturation⟩

/-- Saturation commutes with pullback along a monoid homomorphism. -/
@[to_additive (attr := simp) /-- Saturation commutes with pullback along an additive monoid
homomorphism. -/]
theorem powSaturation_comap (s : Submonoid M) (f : N →* M) :
    (s.comap f).powSaturation = s.powSaturation.comap f := by
  ext x
  simp [map_pow]

/-- Saturation commutes with binary intersections of submonoids. -/
@[to_additive (attr := simp) /-- Saturation commutes with binary intersections of additive
submonoids. -/]
theorem powSaturation_inf (s t : Submonoid M) :
    (s ⊓ t).powSaturation = s.powSaturation ⊓ t.powSaturation := by
  refine le_antisymm (le_inf (powSaturation_mono inf_le_left) (powSaturation_mono inf_le_right)) ?_
  rintro x ⟨⟨n, hn, hns⟩, ⟨m, hm, hmt⟩⟩
  refine ⟨n * m, Nat.mul_pos hn hm, ?_, ?_⟩
  · rw [pow_mul]
    exact pow_mem hns m
  · rw [Nat.mul_comm, pow_mul]
    exact pow_mem hmt n

section Group

variable {G : Type*} [CommGroup G] (s : Submonoid G)

/-- Saturating {lean}`s` inside the subgroup it generates does not change the generated subgroup. -/
@[to_additive /-- Saturating {lean}`s` inside the additive subgroup it generates does not
change the generated additive subgroup. -/]
theorem subgroupClosure_powSaturation_inf_closure :
    Subgroup.closure
        ((s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid : Submonoid G) : Set G) =
      Subgroup.closure (s : Set G) :=
  le_antisymm
    ((Subgroup.closure_le _).mpr fun _ hx => (Submonoid.mem_inf.mp hx).2)
    (Subgroup.closure_mono <| le_inf s.le_powSaturation Subgroup.subset_closure)

/-- The pullback of {lean}`s` to the subgroup it generates is {name}`PowSaturated` if and only if
the saturation of {lean}`s` meets {lean}`Subgroup.closure (s : Set G)` in {lean}`s`. -/
@[to_additive /-- The pullback of {lean}`s` to the additive subgroup it generates is
{name}`AddSubmonoid.NSMulSaturated` if and only if the saturation of {lean}`s` meets
{name}`AddSubgroup.closure` of $`s` in {lean}`s`. -/]
theorem powSaturated_comap_subtype_closure_iff :
    PowSaturated (s.comap (Subgroup.closure (s : Set G)).subtype) ↔
      s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid = s := by
  rw [powSaturated_iff_powSaturation_eq, powSaturation_comap]
  refine ⟨fun h => le_antisymm (fun x hx => ?_) (le_inf s.le_powSaturation Subgroup.subset_closure),
    fun h => ?_⟩
  · obtain ⟨hx1, hx2⟩ := Submonoid.mem_inf.mp hx
    exact (SetLike.ext_iff.mp h ⟨x, hx2⟩).mp hx1
  · ext ⟨x, hx⟩
    exact ⟨fun hx' => (SetLike.ext_iff.mp h x).mp (Submonoid.mem_inf.mpr ⟨hx', hx⟩),
      fun hx' => s.le_powSaturation hx'⟩

/-- The canonical inclusion of the saturation of {lean}`s` inside
{lean}`Subgroup.closure (s : Set G)` into {lean}`Subgroup.closure (s : Set G)`. -/
@[to_additive AddSubmonoid.nsmulSaturationInfClosureToGroupClosure
/-- The canonical inclusion of the saturation of `s` inside `AddSubgroup.closure (s : Set G)` into
`AddSubgroup.closure (s : Set G)`. -/]
def powSaturationInfClosureToGroupClosure :
    ↥(s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid) →*
      Subgroup.closure (s : Set G) :=
  (s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid).subtype.codRestrict _
    fun x => x.property.2

/-- {name}`powSaturationInfClosureToGroupClosure` preserves the underlying element of the ambient
group. -/
@[to_additive (attr := simp) AddSubmonoid.coe_nsmulSaturationInfClosureToGroupClosure_apply
/-- `nsmulSaturationInfClosureToGroupClosure` preserves the underlying element of the ambient
additive group. -/]
theorem coe_powSaturationInfClosureToGroupClosure_apply
    (x : ↥(s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid)) :
    (s.powSaturationInfClosureToGroupClosure x : G) = x :=
  (rfl)

/-- {name}`powSaturationInfClosureToGroupClosure` is injective. -/
@[to_additive AddSubmonoid.nsmulSaturationInfClosureToGroupClosure_injective
/-- `nsmulSaturationInfClosureToGroupClosure` is injective. -/]
theorem powSaturationInfClosureToGroupClosure_injective :
    Function.Injective s.powSaturationInfClosureToGroupClosure :=
  ((s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid).subtype.injective_codRestrict
    _ _).mpr Subtype.val_injective

/-- The range of {name}`powSaturationInfClosureToGroupClosure` inside
{lean}`Subgroup.closure (s : Set G)` is the saturation of the pullback of {lean}`s` to
{lean}`Subgroup.closure (s : Set G)`. -/
@[to_additive (attr := simp) AddSubmonoid.mrange_nsmulSaturationInfClosureToGroupClosure
/-- The range of `nsmulSaturationInfClosureToGroupClosure` inside `AddSubgroup.closure (s : Set G)`
is the saturation of the pullback of `s` to `AddSubgroup.closure (s : Set G)`. -/]
theorem mrange_powSaturationInfClosureToGroupClosure :
    MonoidHom.mrange s.powSaturationInfClosureToGroupClosure =
      (s.comap (Subgroup.closure (s : Set G)).subtype).powSaturation := by
  ext ⟨x, hx⟩
  rw [powSaturation_comap, mem_comap, Subgroup.coe_subtype]
  exact ⟨fun ⟨y, hy⟩ => (congrArg Subtype.val hy) ▸ y.property.1,
    fun hx' => ⟨⟨x, mem_inf.mpr ⟨hx', hx⟩⟩, rfl⟩⟩

/-- The canonical multiplicative equivalence identifying the saturation of {lean}`s` inside
{lean}`Subgroup.closure (s : Set G)` with the saturation of the pullback of {lean}`s` to
{lean}`Subgroup.closure (s : Set G)`. -/
@[to_additive /-- The canonical additive equivalence identifying the saturation of {lean}`s` inside
{lean}`AddSubgroup.closure (s : Set G)` with the saturation of the pullback of {lean}`s` to
{lean}`AddSubgroup.closure (s : Set G)`. -/]
def powSaturationInfClosureEquiv :
    ↥(s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid) ≃*
      ↥(s.comap (Subgroup.closure (s : Set G)).subtype).powSaturation where
  toFun x := ⟨s.powSaturationInfClosureToGroupClosure x,
      by rw [powSaturation_comap]; exact x.property.1⟩
  invFun z := ⟨z.val.val, Submonoid.mem_inf.mpr
    ⟨(SetLike.ext_iff.mp (s.powSaturation_comap (Subgroup.closure (s : Set G)).subtype) z.val).mp
      z.property, z.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- {name}`powSaturationInfClosureEquiv` agrees with {name}`powSaturationInfClosureToGroupClosure`
inside {lean}`Subgroup.closure (s : Set G)`. -/
@[to_additive (attr := simp)
/-- `nsmulSaturationInfClosureEquiv` agrees with `nsmulSaturationInfClosureToGroupClosure` inside
`AddSubgroup.closure (s : Set G)`. -/]
theorem coe_powSaturationInfClosureEquiv_apply
    (x : ↥(s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid)) :
    (s.powSaturationInfClosureEquiv x : Subgroup.closure (s : Set G)) =
      s.powSaturationInfClosureToGroupClosure x :=
  (rfl)

/-- {lean}`s.powSaturationInfClosureEquiv.symm` preserves the underlying element of the ambient
group. -/
@[to_additive (attr := simp) /-- the inverse ({name}`Equiv.symm`) of
{name}`AddSubmonoid.nsmulSaturationInfClosureEquiv` preserves the underlying element of the ambient
additive group. -/]
theorem coe_powSaturationInfClosureEquiv_symm_apply
    (z : ↥(s.comap (Subgroup.closure (s : Set G)).subtype).powSaturation) :
    (s.powSaturationInfClosureEquiv.symm z : G) = z :=
  (rfl)

/-- Applying {name}`powSaturationInfClosureToGroupClosure` to
{lean}`s.powSaturationInfClosureEquiv.symm z` recovers the underlying element of
{lean}`Subgroup.closure (s : Set G)`. -/
@[to_additive (attr := simp)
  AddSubmonoid.nsmulSaturationInfClosureToGroupClosure_nsmulSaturationInfClosureEquiv_symm_apply
/-- Applying `nsmulSaturationInfClosureToGroupClosure` to `nsmulSaturationInfClosureEquiv.symm z`
recovers the underlying element of `AddSubgroup.closure (s : Set G)`. -/]
theorem powSaturationInfClosureToGroupClosure_powSaturationInfClosureEquiv_symm_apply
    (z : ↥(s.comap (Subgroup.closure (s : Set G)).subtype).powSaturation) :
    s.powSaturationInfClosureToGroupClosure (s.powSaturationInfClosureEquiv.symm z) = z :=
  (rfl)

/-- {lean}`s.powSaturationInfClosureEquiv.symm` recovers {lean}`x` from
{lean}`s.powSaturationInfClosureToGroupClosure x`. -/
@[to_additive (attr := simp)
/-- `s.nsmulSaturationInfClosureEquiv.symm` recovers `x` from
`s.nsmulSaturationInfClosureToGroupClosure x`. -/]
theorem powSaturationInfClosureEquiv_symm_apply_mk
    (x : ↥(s.powSaturation ⊓ (Subgroup.closure (s : Set G)).toSubmonoid))
    (hx : s.powSaturationInfClosureToGroupClosure x ∈
      (s.comap (Subgroup.closure (s : Set G)).subtype).powSaturation) :
    s.powSaturationInfClosureEquiv.symm ⟨s.powSaturationInfClosureToGroupClosure x, hx⟩ = x :=
  (rfl)

end Group

end Submonoid

namespace AddSubmonoid

variable {G : Type*} [AddCommGroup G] (S : AddSubmonoid G)

/-- Composing {name}`nsmulSaturationInfClosureToGroupClosure` with the canonical inclusion of
{lean}`S` into its saturation inside {lean}`AddSubgroup.closure (S : Set G)` yields
{lean}`S.toGroupClosure`. -/
@[simp]
theorem nsmulSaturationInfClosureToGroupClosure_comp_inclusion :
    S.nsmulSaturationInfClosureToGroupClosure.comp
      (inclusion (le_inf S.le_nsmulSaturation AddSubgroup.subset_closure)) =
      S.toGroupClosure := by
  ext s
  simp

/-- {name}`nsmulSaturationInfClosureToGroupClosure` maps an element coming from {lean}`S` to
{lean}`S.toGroupClosure s`. -/
@[simp]
theorem nsmulSaturationInfClosureToGroupClosure_inclusion_apply (s : S) :
    S.nsmulSaturationInfClosureToGroupClosure
      (inclusion (le_inf S.le_nsmulSaturation AddSubgroup.subset_closure) s) =
      S.toGroupClosure s := by
  ext
  simp

/-- {name}`nsmulSaturationInfClosureEquiv` maps an element coming from {lean}`S` to the inclusion of
{lean}`S.toGroupClosureEquiv s` into the saturation of the pullback of {lean}`S` to
{lean}`AddSubgroup.closure (S : Set G)`. -/
@[simp]
theorem nsmulSaturationInfClosureEquiv_inclusion_apply (s : S) :
    S.nsmulSaturationInfClosureEquiv
        (inclusion (le_inf S.le_nsmulSaturation AddSubgroup.subset_closure) s) =
      inclusion (S.comap (AddSubgroup.closure (S : Set G)).subtype).le_nsmulSaturation
        (S.toGroupClosureEquiv s) := by
  ext
  simp

end AddSubmonoid

namespace AddMonoidHom

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- An element of {lean}`Multiplicative N` lies in the saturation of the range of the multiplicative
form of {lean}`p : M →+ N` exactly when the corresponding element of {lean}`N` lies in the
saturation of the range of {lean}`p`. -/
theorem mem_powSaturation_mrange_toMultiplicative (p : M →+ N) {x : Multiplicative N} :
    x ∈ (MonoidHom.mrange (AddMonoidHom.toMultiplicative p)).powSaturation ↔
      x.toAdd ∈ (AddMonoidHom.mrange p).nsmulSaturation := by
  simp only [Submonoid.mem_powSaturation, AddSubmonoid.mem_nsmulSaturation, MonoidHom.mem_mrange,
    AddMonoidHom.mem_mrange, AddMonoidHom.coe_toMultiplicative, Function.comp_apply]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨m.toAdd, ?_⟩,
    fun ⟨m, hm⟩ ↦ ⟨Multiplicative.ofAdd m, ?_⟩⟩
  · rw [← toAdd_pow, ← hm, toAdd_ofAdd]
  · rw [toAdd_ofAdd, hm, ofAdd_nsmul, ofAdd_toAdd]

end AddMonoidHom
