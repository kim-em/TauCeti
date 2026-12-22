/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.Unitary
import TauCeti.Algebra.Ring.Idempotent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary elements

The unitary elements of a product of star monoids are the pairs of unitary elements. This file
packages that identification as a multiplicative equivalence. It also records that a unit is unitary
exactly when its adjoint is its inverse, and that in a group with an involution a normal element
times the inverse of its adjoint is unitary, which turns a homomorphism each of whose values
commutes with the adjoint of every value into a homomorphism to the unitary subgroup. A
star-preserving multiplicative map that sends $`1` to $`1`, such as a unit-preserving non-unital
$`\star`-homomorphism, maps unitaries to unitaries, the ring inverse of a unitary element is its
adjoint, and a self-adjoint unitary squares to one. For a star projection $`p` and a unitary scalar
$`c`, the element $`c \cdot p + (1 - p)`, which acts as $`c` on the range of $`p` and as the
identity on that of $`1 - p`, is unitary. Finally, the unitary elements of a subgroup of the units
are identified with the unitary elements whose unit lies in that subgroup.

For a subgroup $`H` of the units $`M^x` of a star monoid $`M`, the unitary part
{forward}`Subgroup.unitaryPart` of $`H` is the subgroup of $`\operatorname{unitary}(M)` consisting
of the unitary elements whose unit lies in $`H`. For a subgroup $`H` of
$`\operatorname{GL}(n, \mathbb{k})` this is $`K_H = H \cap U(n)` viewed inside the unitary group,
the compact factor of the Cartan decomposition of $`H`. The same elements also form the subgroup
of $`H` obtained by restricting {name}`unitarySubgroup` of $`M^x` to $`H` with
{name}`Subgroup.subgroupOf`, and both have the same image in $`M^x`; the two are isomorphic. For a
subgroup $`H` of a star group stable under {name}`star`, $`g \mapsto \operatorname{star}(g)^{-1}`
restricts to an involutive automorphism of $`H` whose fixed points are the unitary elements of
$`H`.

## Main definitions and results

* {forward}`TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply`: the inverse unitary equivalence
  agrees with {name}`Unitary.toUnits` after coercion to units.
* {forward}`TauCeti.unitaryEquivOfEq`: a subgroup $`H = \operatorname{unitarySubgroup}(M^x)` is
  equivalent to $`\operatorname{unitary}(M)`.

* {forward}`Unitary.prodEquiv`: $`\operatorname{unitary}(A \times B)` is multiplicatively equivalent
  to $`\operatorname{unitary}(A) \times \operatorname{unitary}(B)`.
* {forward}`Unitary.map_mem_of_map_one`: a star-preserving multiplicative map with $`f(1) = 1` maps
  unitaries to unitaries.
* {forward}`Unitary.ringInverse_coe`: the ring inverse of a unitary element is its adjoint.
* {forward}`Unitary.coe_mul_self_of_isSelfAdjoint`: a self-adjoint unitary squares to one.
* {forward}`Commute.star_left_of_mem_unitary`: if a unitary element commutes with $`b`, so does its
  adjoint.
* {forward}`Unitary.mul_star_inv_mem`: in a group with an involution,
  $`x \cdot \operatorname{star}(x)^{-1}` is unitary for a normal element $`x`.
* {forward}`MonoidHom.mulStarInv`: the homomorphism
  $`a \mapsto \varphi(a) \cdot \operatorname{star}(\varphi(a))^{-1}` into the unitary subgroup, for
  a homomorphism $`\varphi` each of whose values commutes with the adjoint of every value.
* {forward}`Units.mem_unitary_iff_star_eq_inv`: a unit $`u` is unitary if and only if
  $`\operatorname{star}(u) = u^{-1}` in $`R`.
* {forward}`IsStarProjection.smul_add_one_sub_mem_unitary`: $`c \cdot p + (1 - p)` is unitary for a
  star projection $`p` and a unitary scalar $`c`.
* {forward}`TauCeti.starInv`: the involutive automorphism $`g \mapsto \operatorname{star}(g)^{-1}`
  of a star group, whose fixed points are the unitary subgroup
  ({forward}`TauCeti.mem_unitarySubgroup_iff_starInv_eq`).
* {forward}`Subgroup.unitaryInfEquiv`: the unitary elements of a subgroup $`H` of $`M^x` are the
  unitary elements of $`M` whose unit lies in $`H`.
* {forward}`Subgroup.unitaryPart`: the unitary part of a subgroup of units, with
  {forward}`Subgroup.mem_unitaryPart` and {forward}`Subgroup.coe_unitaryPart`.
* {forward}`Subgroup.map_subtype_unitarySubgroup_subgroupOf`: the unitary part of $`H` and the
  unitary elements of $`H` have the same image in $`M^x`.
* {forward}`Subgroup.unitarySubgroupSubgroupOfEquiv`: the unitary elements of $`H`, a subgroup of
  $`H`, are isomorphic to the unitary part of $`H`, keeping the underlying elements.
* {forward}`Subgroup.restrictStarInv`: the involutive automorphism
  $`h \mapsto \operatorname{star}(h)^{-1}` of a subgroup $`H` stable under {name}`star`, whose fixed
  points are the unitary elements of $`H` ({forward}`Subgroup.restrictStarInv_eq_self_iff`).
-/

public section

namespace Unitary

variable (A B : Type*) [Monoid A] [Monoid B] [StarMul A] [StarMul B]

/-- Unitary elements in a product are pairs of unitary elements. -/
def prodEquiv :
    unitary (A × B) ≃* unitary A × unitary B :=
  (MulEquiv.submonoidCongr (Prod.unitary_eq A B)).trans
    (Submonoid.prodEquiv (unitary A) (unitary B))

/-- The product underlying the forward unitary-product equivalence is unchanged. -/
@[simp]
theorem coe_prodEquiv_apply (u : unitary (A × B)) :
    (((prodEquiv A B u).1 : A), ((prodEquiv A B u).2 : B)) = (u : A × B) :=
  (rfl)

/-- The product underlying the inverse unitary-product equivalence is the pair of underlying
unitary elements. -/
@[simp]
theorem coe_prodEquiv_symm_apply (u : unitary A × unitary B) :
    ((prodEquiv A B).symm u : A × B) = ((u.1 : A), (u.2 : B)) :=
  (rfl)

/-- A star-preserving multiplicative map sending $`1` to $`1` maps unitaries to unitaries. This
applies to non-unital $`\star`-homomorphisms that happen to preserve the unit; compare
{name}`Unitary.map_mem` for monoid homomorphism classes. -/
theorem map_mem_of_map_one {R S F : Type*} [Monoid R] [StarMul R] [Monoid S] [StarMul S]
    [FunLike F R S] [MulHomClass F R S] [StarHomClass F R S] (f : F) (hf : f 1 = 1) {r : R}
    (hr : r ∈ unitary R) : f r ∈ unitary S :=
  Unitary.mem_iff.mpr
    ⟨by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem hr, hf],
      by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem hr, hf]⟩

/-- The ring inverse of a unitary element is its adjoint. -/
@[simp]
theorem ringInverse_coe {R : Type*} [MonoidWithZero R] [StarMul R] (u : unitary R) :
    Ring.inverse (u : R) = star (u : R) :=
  Ring.inverse_unit (Unitary.toUnits u)

/-- A self-adjoint unitary squares to one. -/
theorem coe_mul_self_of_isSelfAdjoint {R : Type*} [Monoid R] [StarMul R] (u : unitary R)
    (hu : IsSelfAdjoint (u : R)) : (u : R) * u = 1 := by
  simpa [hu.star_eq] using Unitary.star_mul_self_of_mem u.property

/-- If a unitary element {lean}`u` commutes with {lean}`b`, then {lean}`star u` also commutes with
{lean}`b`. -/
theorem _root_.Commute.star_left_of_mem_unitary {R : Type*} [Monoid R] [StarMul R] {u b : R}
    (hu : u ∈ unitary R) (h : Commute u b) : Commute (star u) b := by
  calc star u * b = star u * (b * (u * star u)) := by rw [Unitary.mul_star_self_of_mem hu, mul_one]
    _ = star u * ((u * b) * star u) := by rw [← mul_assoc b, ← h.eq]
    _ = b * star u := by rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]

/-- In a group with an involution, a *normal element times the inverse of its adjoint is
unitary*: {lean}`x * (star x)⁻¹ ∈ unitary G` when {lean}`x` commutes with {lean}`star x`. -/
theorem mul_star_inv_mem {G : Type*} [Group G] [StarMul G] (x : G) [IsStarNormal x] :
    x * (star x)⁻¹ ∈ unitary G := by
  rw [Unitary.mul_inv_mem_iff, star_star]
  exact star_comm_self

end Unitary

namespace MonoidHom

variable {H G : Type*} [Monoid H] [Group G] [StarMul G]

/-- For a homomorphism {lean}`φ` to a group with an involution, each of whose values commutes with
the adjoint of every value, the homomorphism
$`a \mapsto \varphi(a) \cdot \operatorname{star}(\varphi(a))^{-1}` into the unitary subgroup
({name}`Unitary.mul_star_inv_mem`). For instance, an element of an adelic group supported at a place
$`w` and its adjoint, supported at the conjugate place, commute when the two places differ. -/
def mulStarInv (φ : H →* G) (hφ : ∀ a b, Commute (φ a) (star (φ b))) :
    H →* unitarySubgroup G where
  toFun a :=
    haveI : IsStarNormal (φ a) := ⟨(hφ a a).symm⟩
    ⟨φ a * (star (φ a))⁻¹, Unitary.mul_star_inv_mem (φ a)⟩
  map_one' := Subtype.ext <| by simp
  map_mul' a b := Subtype.ext <| by
    simp only [map_mul, star_mul, mul_inv_rev, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc (φ b), ((hφ b a).inv_right).eq, mul_assoc]

/-- The element underlying {lean}`φ.mulStarInv hφ a` is {lean}`φ a * (star (φ a))⁻¹`. -/
@[simp]
theorem coe_mulStarInv_apply (φ : H →* G) (hφ : ∀ a b, Commute (φ a) (star (φ b))) (a : H) :
    (φ.mulStarInv hφ a : G) = φ a * (star (φ a))⁻¹ :=
  (rfl)

end MonoidHom

namespace Units

section Monoid

variable {R : Type*} [Monoid R] [StarMul R] {u : Rˣ}

/-- A unit is unitary exactly when its adjoint is its inverse. -/
theorem mem_unitary_iff_star_eq_inv : (u : R) ∈ unitary R ↔ star (u : R) = ↑u⁻¹ :=
  ⟨fun h ↦ (u.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem h)).symm,
    fun h ↦ u.isUnit.mem_unitary_of_star_mul_self (h ▸ u.inv_mul)⟩

/-- The adjoint of the inverse of a unit whose underlying element is unitary is the unit. -/
theorem star_inv_eq_of_mem_unitary (h : (u : R) ∈ unitary R) : star (↑u⁻¹ : R) = u := by
  rw [← mem_unitary_iff_star_eq_inv.1 h, star_star]

end Monoid

/-- For a unit {lean}`u` whose underlying element is unitary, $`u - u^{-1}` is skew-adjoint. -/
theorem star_sub_inv_of_mem_unitary {R : Type*} [Ring R] [StarRing R] {u : Rˣ}
    (h : (u : R) ∈ unitary R) : star ((u : R) - ↑u⁻¹) = ↑u⁻¹ - u := by
  rw [star_sub, mem_unitary_iff_star_eq_inv.1 h, star_inv_eq_of_mem_unitary h]

end Units

/-- *The unitary $`c \cdot p + (1 - p)`.* For a star projection {lean}`p` and a unitary scalar
{lean}`c`, the element acting as {lean}`c` on the range of {lean}`p` and as the identity on the
range of $`1 - p` is unitary. -/
theorem IsStarProjection.smul_add_one_sub_mem_unitary {𝕜 R : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    [Ring R] [StarRing R] [Algebra 𝕜 R] [StarModule 𝕜 R] {p : R} (hp : IsStarProjection p)
    {c : 𝕜} (hc : c ∈ unitary 𝕜) : c • p + (1 - p) ∈ unitary R := by
  have hs : star (c • p + (1 - p)) = star c • p + (1 - p) := by
    rw [star_add, star_smul, star_sub, star_one, hp.isSelfAdjoint.star_eq]
  have hpp := IsIdempotentElem.smul_add_one_sub_mul_smul_add_one_sub hp.isIdempotentElem (S := 𝕜)
  rw [Unitary.mem_iff, hs, hpp, hpp, Unitary.star_mul_self_of_mem hc,
    Unitary.mul_star_self_of_mem hc, one_smul, add_sub_cancel]
  exact ⟨rfl, rfl⟩

namespace TauCeti

/-- The inverse unitary equivalence, viewed in the units, is the canonical unitary inclusion. -/
@[simp]
theorem coe_unitarySubgroupUnitsEquiv_symm_apply {M : Type*} [Monoid M] [StarMul M]
    (u : unitary M) : (unitarySubgroupUnitsEquiv.symm u : Mˣ) = Unitary.toUnits u := by
  apply Units.ext
  exact (val_unitarySubgroupUnitsEquiv_symm_apply_coe u).trans
    (Unitary.val_toUnits_apply u).symm

/-- A subgroup {lean}`H = unitarySubgroup Mˣ` of $`M^x` is multiplicatively equivalent to
{lean}`unitary M`. -/
def unitaryEquivOfEq {M : Type*} [Monoid M] [StarMul M] {H : Subgroup Mˣ}
    (h : H = unitarySubgroup Mˣ) : H ≃* unitary M :=
  (MulEquiv.subgroupCongr h).trans unitarySubgroupUnitsEquiv

/-- The identification {lean}`H ≃* unitary M` keeps the underlying element. -/
@[simp]
theorem coe_unitaryEquivOfEq {M : Type*} [Monoid M] [StarMul M] {H : Subgroup Mˣ}
    (h : H = unitarySubgroup Mˣ) (g : H) : (unitaryEquivOfEq h g : M) = ((g : Mˣ) : M) := (rfl)

/-- The identification {lean}`unitary M ≃* H` keeps the underlying element. -/
@[simp]
theorem coe_unitaryEquivOfEq_symm {M : Type*} [Monoid M] [StarMul M] {H : Subgroup Mˣ}
    (h : H = unitarySubgroup Mˣ) (a : unitary M) : (((unitaryEquivOfEq h).symm a : Mˣ) : M) = a :=
  (rfl)

section StarInv

variable (G : Type*) [Group G] [StarMul G]

/-- The involutive automorphism $`g \mapsto \operatorname{star}(g)^{-1}` of a star group, such as
the Cartan involution $`g \mapsto (g^H)^{-1}` of $`\operatorname{GL} n \mathbb{k}`. -/
def starInv : G ≃* G where
  toFun g := (star g)⁻¹
  invFun g := (star g)⁻¹
  left_inv g := by simp only [star_inv, star_star, inv_inv]
  right_inv g := by simp only [star_inv, star_star, inv_inv]
  map_mul' g h := by rw [star_mul, mul_inv_rev]

variable {G}

/-- {name}`TauCeti.starInv` sends {lean}`g` to {lean}`(star g)⁻¹`. -/
@[simp]
theorem starInv_apply (g : G) : starInv G g = (star g)⁻¹ :=
  (rfl)

/-- {name}`TauCeti.starInv` is its own inverse. -/
@[simp]
theorem starInv_symm : (starInv G).symm = starInv G :=
  (rfl)

/-- {name}`TauCeti.starInv` is involutive. -/
theorem starInv_starInv (g : G) : starInv G (starInv G g) = g :=
  (starInv G).symm_apply_apply g

/-- The fixed points of $`g \mapsto \operatorname{star}(g)^{-1}` are the unitary elements. -/
theorem mem_unitarySubgroup_iff_starInv_eq (g : G) :
    g ∈ unitarySubgroup G ↔ starInv G g = g := by
  rw [starInv_apply, mem_unitarySubgroup_iff, Unitary.mem_iff, inv_eq_iff_eq_inv]
  constructor
  · rintro ⟨h, -⟩
    exact eq_inv_of_mul_eq_one_left h
  · intro h
    exact ⟨by rw [h, inv_mul_cancel], by rw [h, mul_inv_cancel]⟩

end StarInv

end TauCeti

namespace Subgroup

variable {M : Type*} [Monoid M] [StarMul M] (H : Subgroup Mˣ)

/-- The unitary elements {lean}`H ⊓ unitarySubgroup Mˣ` of a subgroup {lean}`H` of the units of a
star monoid, viewed as the unitary elements of the monoid whose unit lies in {lean}`H`. -/
def unitaryInfEquiv :
    (H ⊓ unitarySubgroup Mˣ : Subgroup Mˣ) ≃ {u : unitary M // Unitary.toUnits u ∈ H} where
  toFun k := ⟨unitarySubgroupUnitsEquiv ⟨k, (mem_inf.1 k.property).2⟩, by
    rw [← TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply, MulEquiv.symm_apply_apply]
    exact (mem_inf.1 k.property).1⟩
  invFun u := ⟨Unitary.toUnits u.val, mem_inf.2 ⟨u.property, by
    rw [← TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply]
    exact (unitarySubgroupUnitsEquiv.symm u.val).property⟩⟩
  left_inv _ := Subtype.ext <| Units.ext rfl
  right_inv _ := rfl

/-- The unitary element underlying {name}`unitaryInfEquiv` is the underlying element of the unit. -/
@[simp]
theorem coe_unitaryInfEquiv_apply (k : (H ⊓ unitarySubgroup Mˣ : Subgroup Mˣ)) :
    ((H.unitaryInfEquiv k : unitary M) : M) = ((k : Mˣ) : M) :=
  (rfl)

/-- The inverse of {name}`unitaryInfEquiv` is the canonical unitary inclusion. -/
@[simp]
theorem coe_unitaryInfEquiv_symm_apply (u : {u : unitary M // Unitary.toUnits u ∈ H}) :
    (H.unitaryInfEquiv.symm u : Mˣ) = Unitary.toUnits u.val :=
  (rfl)

/-- The unitary part of a subgroup {lean}`H` of the units of a star monoid {lean}`M`: the unitary
elements of {lean}`M` whose unit lies in {lean}`H`. For a subgroup {lean}`H` of
$`\operatorname{GL} n \mathbb{k}` it is $`K_H = H \cap U(n)` as a subgroup of the unitary group. -/
def unitaryPart : Subgroup (unitary M) :=
  H.comap Unitary.toUnits

variable {H}

/-- A unitary element lies in the unitary part of {lean}`H` exactly when its unit lies in {lean}`H`.
-/
@[simp]
theorem mem_unitaryPart {k : unitary M} : k ∈ H.unitaryPart ↔ Unitary.toUnits k ∈ H :=
  mem_comap

/-- As a set, the unitary part of {lean}`H` is the preimage of {lean}`H` under
{name}`Unitary.toUnits`. -/
@[simp]
theorem coe_unitaryPart : (H.unitaryPart : Set (unitary M)) = Unitary.toUnits ⁻¹' H :=
  coe_comap _ _

variable (H) in
/-- The unitary part of {lean}`H`, a subgroup of {lean}`unitary M`, and the unitary elements of
{lean}`H`, a subgroup of {lean}`H`, have the same image in $`M^x`. -/
theorem map_subtype_unitarySubgroup_subgroupOf :
    ((unitarySubgroup Mˣ).subgroupOf H).map H.subtype = H.unitaryPart.map Unitary.toUnits := by
  rw [subgroupOf_map_subtype]
  ext g
  simp only [mem_inf, mem_map, mem_unitaryPart]
  constructor
  · rintro ⟨hg, hgH⟩
    have hk := TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply (unitarySubgroupUnitsEquiv ⟨g, hg⟩)
    rw [MulEquiv.symm_apply_apply] at hk
    exact ⟨_, hk ▸ hgH, hk.symm⟩
  · rintro ⟨k, hk, rfl⟩
    rw [← TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply]
    exact ⟨SetLike.coe_mem _, (TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply k).symm ▸ hk⟩

variable (H) in
/-- The unitary elements of {lean}`H`, a subgroup {lean}`(unitarySubgroup Mˣ).subgroupOf H` of
{lean}`H`, are isomorphic to the unitary part of {lean}`H`, a subgroup of {lean}`unitary M`, keeping
the underlying elements of {lean}`M`. -/
def unitarySubgroupSubgroupOfEquiv : (unitarySubgroup Mˣ).subgroupOf H ≃* H.unitaryPart where
  toFun k := ⟨unitarySubgroupUnitsEquiv ⟨k, mem_subgroupOf.1 k.property⟩, by
    rw [mem_unitaryPart, ← TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply,
      MulEquiv.symm_apply_apply]
    exact (k : H).property⟩
  invFun u := ⟨⟨Unitary.toUnits u, mem_unitaryPart.1 u.property⟩, mem_subgroupOf.2 <| by
    rw [Subgroup.coe_mk, ← TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply]
    exact (unitarySubgroupUnitsEquiv.symm (u : unitary M)).property⟩
  left_inv k := by
    ext
    simp
  right_inv u := by
    ext
    simp
  map_mul' k l := by
    ext
    simp

/-- {name}`unitarySubgroupSubgroupOfEquiv` keeps the underlying element of {lean}`M`. -/
@[simp]
theorem coe_unitarySubgroupSubgroupOfEquiv_apply (k : (unitarySubgroup Mˣ).subgroupOf H) :
    ((H.unitarySubgroupSubgroupOfEquiv k : unitary M) : M) = (((k : H) : Mˣ) : M) :=
  (rfl)

/-- The inverse of {name}`unitarySubgroupSubgroupOfEquiv` is the canonical unitary inclusion. -/
@[simp]
theorem coe_unitarySubgroupSubgroupOfEquiv_symm_apply (u : H.unitaryPart) :
    ((H.unitarySubgroupSubgroupOfEquiv.symm u : H) : Mˣ) = Unitary.toUnits (u : unitary M) :=
  (rfl)

section StarInv

variable {G : Type*} [Group G] [StarMul G] (H : Subgroup G) (hstar : ∀ g ∈ H, star g ∈ H)

/-- The involutive automorphism $`h \mapsto \operatorname{star}(h)^{-1}` of a subgroup {lean}`H` of
a star group stable under {name}`star`, the restriction of {name}`TauCeti.starInv` to {lean}`H`. For
a subgroup of $`\operatorname{GL} n \mathbb{k}` stable under the conjugate transpose it is the
Cartan involution $`h \mapsto (h^H)^{-1}` of {lean}`H`. -/
def restrictStarInv : H ≃* H where
  toFun h := ⟨(star (h : G))⁻¹, H.inv_mem (hstar h h.property)⟩
  invFun h := ⟨(star (h : G))⁻¹, H.inv_mem (hstar h h.property)⟩
  left_inv h := Subtype.ext (TauCeti.starInv_starInv (h : G))
  right_inv h := Subtype.ext (TauCeti.starInv_starInv (h : G))
  map_mul' g h := Subtype.ext (map_mul (TauCeti.starInv G) (g : G) h)

variable {H}

/-- {name}`Subgroup.restrictStarInv` sends {lean}`h` to {lean}`(star (h : G))⁻¹`. -/
@[simp]
theorem coe_restrictStarInv_apply (h : H) : (H.restrictStarInv hstar h : G) = (star (h : G))⁻¹ :=
  (rfl)

/-- {name}`Subgroup.restrictStarInv` is its own inverse. -/
@[simp]
theorem restrictStarInv_symm : (H.restrictStarInv hstar).symm = H.restrictStarInv hstar :=
  (rfl)

/-- {name}`Subgroup.restrictStarInv` is involutive. -/
theorem restrictStarInv_restrictStarInv (h : H) :
    H.restrictStarInv hstar (H.restrictStarInv hstar h) = h :=
  (H.restrictStarInv hstar).symm_apply_apply h

/-- The fixed points of $`h \mapsto \operatorname{star}(h)^{-1}` on {lean}`H` are the unitary
elements of {lean}`H`. -/
theorem restrictStarInv_eq_self_iff (h : H) :
    H.restrictStarInv hstar h = h ↔ h ∈ (unitarySubgroup G).subgroupOf H := by
  rw [mem_subgroupOf, TauCeti.mem_unitarySubgroup_iff_starInv_eq, Subtype.ext_iff,
    coe_restrictStarInv_apply, TauCeti.starInv_apply]

end StarInv

end Subgroup

end
