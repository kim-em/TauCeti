/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.AlgebraicTopology.SerreClass.PowerTorsion
public import TauCeti.AlgebraicTopology.SerreClass.SubmonoidTorsion
import Mathlib.Algebra.Category.ModuleCat.Kernels
import TauCeti.Algebra.Module.Torsion.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre class of torsion abelian groups

The torsion abelian groups, those in which every element has finite order, form a Serre class
({lean}`AddCommGrpCat.isTorsion = AddCommGrpCat.isSubmonoidTorsion (nonZeroDivisors ℤ)`): the class
contains the zero group and is closed under subgroups, quotients and extensions. Equivalently, by
{name}`TauCeti.isAddTorsion_iff_subsingleton_rat_tensorProduct`, it is the class of abelian groups
$`G` with $`\mathbb{Q} \otimes G = 0`. It is the class of the rational form of Serre's Hurewicz
theorem modulo a class of abelian groups.

For every nonzero natural number $`d`, the class
{forward_lean (ns := AddCommGrpCat)}`isKilledBySomePower d` of groups annihilated by some power of
$`d` is contained in the torsion class
({forward (full := AddCommGrpCat.isKilledBySomePower_le_isTorsion)}`isKilledBySomePower_le_isTorsion`).

Unlike the groups annihilated by some power of $`d`, torsion groups are closed under arbitrary
direct sums. Read in {name}`ModuleCat` over $`R` through the forgetful functor, they are closed
under coproducts
({forward}`AddCommGrpCat.isClosedUnderColimitsOfShape_discrete_inverseImage_isTorsion`), which is
the hypothesis on the fibres in the comparison theorem for Serre fibrations modulo a class.

A morphism of $`\mathbb{Z}`-modules is an isomorphism modulo torsion, its kernel and cokernel being
torsion groups, exactly when it becomes bijective after tensoring with $`\mathbb{Q}`
({forward}`AddCommGrpCat.isoModSerre_inverseImage_isTorsion_iff`): base change to $`\mathbb{Q}` is
exact and kills exactly the torsion groups. This turns statements modulo torsion into rational
isomorphisms.

## Main definitions

* {forward}`AddCommGrpCat.isTorsion`: the torsion abelian groups, as an object property of
  {name}`AddCommGrpCat`, with its
  {name (full := CategoryTheory.ObjectProperty.IsSerreClass)}`IsSerreClass` instance.
* {forward}`AddCommGrpCat.prop_inverseImage_isTorsion_iff`: a module lies in the torsion class read
  in {name}`ModuleCat` over $`R` exactly when its underlying group is torsion.
* {forward}`AddCommGrpCat.isClosedUnderColimitsOfShape_discrete_inverseImage_isTorsion`: modules
  whose underlying groups are torsion are closed under coproducts.
* {forward}`AddCommGrpCat.isoModSerre_inverseImage_isTorsion_iff`: the isomorphisms modulo torsion
  are the morphisms that become bijective after tensoring with $`\mathbb{Q}`.

## References

* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953).
-/

public section

universe u

open CategoryTheory Limits

namespace AddCommGrpCat

/-- The Serre class of torsion abelian groups, in which every element has finite order. -/
def isTorsion : ObjectProperty AddCommGrpCat.{u} := fun M ↦ IsAddTorsion M

/-- An abelian group belongs to {name}`isTorsion` exactly when it is a torsion group. -/
@[simp]
lemma prop_isTorsion_iff (M : AddCommGrpCat.{u}) : isTorsion M ↔ IsAddTorsion M := Iff.rfl

/-- For the submonoid of nonzero integers, {name}`isSubmonoidTorsion` is the class of torsion
abelian groups. -/
@[simp]
lemma isSubmonoidTorsion_nonZeroDivisors :
    isSubmonoidTorsion.{u} (nonZeroDivisors ℤ) = isTorsion := by
  ext M
  rw [prop_isSubmonoidTorsion_iff, prop_isTorsion_iff]
  exact (isAddTorsion_iff_isTorsion_int (M := M)).symm

/-- Whenever $`0 \notin S`, every {lean}`S`-torsion abelian group is a torsion group. -/
lemma isSubmonoidTorsion_le_isTorsion {S : Submonoid ℤ} (h0 : (0 : ℤ) ∉ S) :
    isSubmonoidTorsion.{u} S ≤ isTorsion := fun _ hM ↦ (prop_isTorsion_iff _).2 fun x ↦ by
  obtain ⟨⟨s, hs⟩, hsx⟩ := (prop_isSubmonoidTorsion_iff S _).1 hM (x := x)
  exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨s, fun h ↦ h0 (h ▸ hs), hsx⟩

/-- Torsion abelian groups contain the zero group and are closed under subgroups, quotients and
extensions, so they form a Serre class. -/
instance : isTorsion.{u}.IsSerreClass :=
  isSubmonoidTorsion_nonZeroDivisors ▸ inferInstance

/-- A group annihilated by some power of a nonzero natural number {lean}`d` is a torsion group. -/
lemma isKilledBySomePower_le_isTorsion {d : ℕ} (hd : d ≠ 0) :
    isKilledBySomePower.{u} d ≤ isTorsion := fun M hM x ↦ by
  obtain ⟨n, hn⟩ := (prop_isKilledBySomePower_iff d M).1 hM
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨d ^ n, pow_pos (Nat.pos_of_ne_zero hd) n, by rw [← natCast_zsmul, Nat.cast_pow, hn]⟩

/-- A module lies in the torsion class read in {lean}`ModuleCat R` through the forgetful functor
exactly when its underlying abelian group is a torsion group. {tactic}`simp` proves this from
{name}`ObjectProperty.prop_inverseImage_iff` and {name}`prop_isTorsion_iff`, so it is not a
{tactic}`simp` lemma; it is the form to apply in either direction. -/
lemma prop_inverseImage_isTorsion_iff {R : Type u} [Ring R] (M : ModuleCat.{u} R) :
    isTorsion.inverseImage (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) M ↔ IsAddTorsion M :=
  Iff.rfl

/-- *Torsion is closed under direct sums.* A coproduct in {lean}`ModuleCat R` of modules whose
underlying abelian groups are torsion is torsion: it is the direct sum, each element of which is a
finite sum of elements of the summands. -/
instance isClosedUnderColimitsOfShape_discrete_inverseImage_isTorsion (R : Type u) [Ring R]
    (J : Type u) :
    (isTorsion.inverseImage (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))
      |>.IsClosedUnderColimitsOfShape (Discrete J) :=
  isSubmonoidTorsion_nonZeroDivisors ▸ inferInstance

/-- *Isomorphisms modulo torsion are the rational isomorphisms.* A morphism {lean}`f` of
$`\mathbb{Z}`-modules is an isomorphism modulo the Serre class of torsion groups, its kernel and
cokernel being torsion, exactly when $`\mathbb{Q} \otimes f` is bijective. -/
lemma isoModSerre_inverseImage_isTorsion_iff {M N : ModuleCat.{u} ℤ} (f : M ⟶ N) :
    (isTorsion.inverseImage (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})).isoModSerre f ↔
      Function.Bijective (f.hom.baseChange ℚ) := by
  rw [LinearMap.baseChange_bijective_iff_isTorsion, ObjectProperty.isoModSerre_iff,
    ObjectProperty.monoModSerre_iff, ObjectProperty.epiModSerre_iff,
    ObjectProperty.prop_iff_of_iso (isTorsion.inverseImage (forget₂ (ModuleCat.{u} ℤ) _))
      (ModuleCat.kernelIsoKer f),
    ObjectProperty.prop_iff_of_iso (isTorsion.inverseImage (forget₂ (ModuleCat.{u} ℤ) _))
      (ModuleCat.cokernelIsoRangeQuotient f)]
  -- The `ℤ`-module structures of `ModuleCat ℤ` agree with the canonical ones, as all do.
  refine and_congr ?_ ?_ <;>
    exact isAddTorsion_iff_isTorsion_int.trans (by congr!; exact Subsingleton.elim _ _)

end AddCommGrpCat
