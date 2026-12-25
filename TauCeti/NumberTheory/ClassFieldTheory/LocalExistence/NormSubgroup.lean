/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.AbsoluteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.NormLimitation
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Refinement
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import TauCeti.NumberTheory.LocalField.Norm.Open

import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import scripts.DocRoles

set_option doc.verso true

/-!
# Local norm subgroups

An open normal subgroup $`V` of the absolute Galois group of a nonarchimedean local field cuts out
the finite Galois extension $`\operatorname{classField}(K, V)`. This file attaches to $`V` the
concrete norm subgroup
$`N_{\operatorname{classField}(K, V)/K}(\operatorname{classField}(K, V)^\times)` of $`K^x`,
identifies it with the norm subgroup of the local class formation, and proves its order-theoretic
properties.

The topology statement is inherited from the local inverse-function theorem for the field norm;
finite index follows from the valuation--unit decomposition of $`K^x`. The order-theoretic
properties are those of the norm subgroups
{name (full := TauCeti.ClassFieldTheory.Formation.normSubgroup)}`Formation.normSubgroup` of the
units formation, read on $`K^x` through the order isomorphism
{forward (full := TauCeti.ClassFieldTheory.localGroundOrderIso)}`localGroundOrderIso`: monotonicity
in $`V` comes from the transitivity of the formation norm, and norm limitation shows that replacing
$`V` by its maximal abelian sublayer does not change the subgroup.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.localNormSubgroup`: the norm subgroup of the class field cut
  out by an open normal subgroup of the absolute Galois group.
* {forward}`TauCeti.ClassFieldTheory.localGroundEquiv`: the identification of $`K^x`, written
  additively, with the ground level of a finite layer of the units formation.
* {forward}`TauCeti.ClassFieldTheory.localGroundOrderIso`: the identification of the subgroups of
  $`K^x` with the subgroups of the ground level of the units formation, carrying
  {forward (full := TauCeti.ClassFieldTheory.localNormSubgroup)}`localNormSubgroup` to
  {name (full := TauCeti.ClassFieldTheory.Formation.normSubgroup)}`Formation.normSubgroup`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.isOpen_localNormSubgroup`: local norm subgroups are open.
* {forward}`TauCeti.ClassFieldTheory.finiteIndex_localNormSubgroup`: local norm subgroups have
  finite index.
* {forward}`TauCeti.ClassFieldTheory.localNormSubgroup_mono`: inclusion of layer subgroups gives
  inclusion of norm subgroups.
* {forward}`TauCeti.ClassFieldTheory.localNormSubgroup_maximalAbelianLayer`: a layer and its maximal
  abelian sublayer have the same norm subgroup.
* {forward}`TauCeti.ClassFieldTheory.localNormSubgroup_top`: the ground field has norm subgroup
  $`K^x`.

## References

* J.-P. Serre, _Local Fields_, Chapter V, §2.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §5.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.ValuativeRel

section Basic

variable (K : Type*) [Field K]

/-- *The local norm subgroup cut out by an open normal subgroup.* It is the image in $`K^x` of
the field norm from the finite Galois extension {lean}`classField K V`. -/
def localNormSubgroup (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) : Subgroup Kˣ :=
  normGroup K (classField K V)

/-- The local norm subgroup of {lean}`V` is the norm group of the class field
{lean}`classField K V`. -/
theorem localNormSubgroup_def (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    localNormSubgroup K V = normGroup K (classField K V) :=
  (rfl)

/-- Membership in a local norm subgroup means being the norm of a nonzero element of the
corresponding class field. -/
@[simp]
theorem mem_localNormSubgroup_iff {V : OpenNormalSubgroup (AbsoluteGaloisGroup K)} {x : Kˣ} :
    x ∈ localNormSubgroup K V ↔
      ∃ y : (classField K V)ˣ, Algebra.norm K (y : classField K V) = x := by
  rw [localNormSubgroup_def, mem_normGroup_iff]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- *Local norm subgroups are open.* -/
theorem isOpen_localNormSubgroup (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    IsOpen ((localNormSubgroup K V : Subgroup Kˣ) : Set Kˣ) := by
  rw [localNormSubgroup_def]
  exact isOpen_normGroup

/-- *Local norm subgroups have finite index.* -/
theorem finiteIndex_localNormSubgroup (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    (localNormSubgroup K V).FiniteIndex := by
  rw [localNormSubgroup_def]
  exact finiteIndex_normGroup

end Basic

/-! ### Comparison with the units formation -/

section Formation

variable (K : Type) [Field K]

/-- The ground level of the layer $`V \triangleleft G_K` of the units formation is $`K^x`, written
additively. This identification moves no element of the separable closure. -/
def localGroundEquiv (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    Additive Kˣ ≃+ (unitsFormation K).level (NormalLayer.ofOpenNormal V).ground :=
  unitsLevelEquiv (Algebra.ofId K (SeparableClosure K)) (fixedField_ground_ofOpenNormal K V)

/-- {name}`localGroundEquiv` sends a unit of {lean}`K` to the same unit in the coefficient module of
the units formation. -/
@[simp]
theorem localGroundEquiv_apply_coe (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (x : Additive Kˣ) :
    (dsimp% only
      ((localGroundEquiv K V x : (unitsFormation K).level (NormalLayer.ofOpenNormal V).ground) :
        (unitsFormation K).toRep.V)) =
      unitsCoeffEquivUnitsFormation K
        (Additive.ofMul (Units.map (Algebra.ofId K (SeparableClosure K) :
          K →* SeparableClosure K) x.toMul)) :=
  unitsLevelEquiv_apply_coe (Algebra.ofId K (SeparableClosure K))
    (fixedField_ground_ofOpenNormal K V) x

/-- The unit $`x \in K^x`, as an element of the ground level of the top layer, read in the ground
level of the layer $`V \triangleleft G_K`, is {lean}`localGroundEquiv K V x`. -/
theorem groundEquivOfOpenNormal_unitsLevelEquiv
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) (x : Kˣ) :
    NormalLayer.groundEquivOfOpenNormal (unitsFormation K) V
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x)) =
      localGroundEquiv K V (Additive.ofMul x) :=
  Subtype.ext (by simp)

open NormalLayer in
/-- *The field Artin map on a layer.* If
$`\sigma \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)` represents the Artin symbol
of $`x \in K^x` for a class formation {lean}`cf` on the units of {lean}`K`, then for every open
normal subgroup {lean}`V` of $`G_K` the Artin map of {lean}`cf` on the layer $`V \triangleleft G_K`
sends {lean}`x` to the class of the restriction of {lean}`σ`. -/
theorem artinMap_localGroundEquiv_of_mk_eq_fieldArtinMap (cf : ClassFormation (unitsFormation K))
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) (x : Kˣ) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = cf.fieldArtinMap x) :
    cf.artinMap (ofOpenNormal V) (localGroundEquiv K V (Additive.ofMul x)) =
      Additive.ofMul (Group.Abelianization.of ((galOfOpenNormalEquiv V).symm
        (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K ⧸ V.toSubgroup))) := by
  have hmem : (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K)
      ∈ (ofOpenNormal V).ground := by
    simp
  have hsymm : (galOfOpenNormalEquiv V).symm
      (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K ⧸ V.toSubgroup) =
      ((⟨_, hmem⟩ : (ofOpenNormal V).ground) : (ofOpenNormal V).Gal) := by
    rw [MulEquiv.symm_apply_eq, galOfOpenNormalEquiv_mk]
  rw [← groundEquivOfOpenNormal_unitsLevelEquiv K V x,
    ← ClassFormation.abelianizationRestrict_absoluteArtinMap,
    cf.absoluteArtinMap_eq_of_mk_eq_fieldArtinMap x σ hσ,
    abelianizationRestrict_mk V ⟨_, hmem⟩, hsymm]

/-- Under {name}`localGroundEquiv`, the concrete local norm subgroup is the norm subgroup of the
corresponding layer of the units formation. -/
theorem localGroundEquiv_mem_normSubgroup_iff
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) (x : Kˣ) :
    localGroundEquiv K V (Additive.ofMul x) ∈
        (NormalLayer.ofOpenNormal V).normSubgroup (unitsFormation K) ↔
      x ∈ localNormSubgroup K V := by
  rw [localNormSubgroup_def, ← unitsLevelEquiv_mem_normSubgroup_iff K (classField K V),
    fixingOpenNormalSubgroup_classField]
  rfl

/-- *Subgroups of $`K^x` are the subgroups of the ground level of the units formation.* The level of
the whole group $`G_K` is $`K^x`, written additively, so taking preimages along that identification
is an order isomorphism. It carries the concrete local norm subgroups to the norm subgroups of the
units formation ({forward}`localGroundOrderIso_localNormSubgroup`), which transports the lattice
laws of the norm subgroups of a class formation to $`K^x`. -/
def localGroundOrderIso : Subgroup Kˣ ≃o Submodule ℤ ((unitsFormation K).level ⊤) :=
  Subgroup.toAddSubgroup.trans <|
    (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
      (fixedField_toSubgroup_top_eq_fieldRange K)).symm.comapAddSubgroup.trans
        AddSubgroup.toIntSubmodule

/-- An element of the ground level lies in the image of a subgroup $`H \le K^x` under
{name}`localGroundOrderIso` exactly when the corresponding unit of {lean}`K` lies in {lean}`H`. -/
@[simp]
theorem mem_localGroundOrderIso {H : Subgroup Kˣ} {a : (unitsFormation K).level ⊤} :
    a ∈ localGroundOrderIso K H ↔
      ((unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_toSubgroup_top_eq_fieldRange K)).symm a).toMul ∈ H :=
  Iff.rfl

/-- {name}`localGroundOrderIso` carries the local norm subgroup of {lean}`V` to the norm subgroup of
the layer $`V \triangleleft G_K` of the units formation. -/
@[simp]
theorem localGroundOrderIso_localNormSubgroup
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    localGroundOrderIso K (localNormSubgroup K V) = (unitsFormation K).normSubgroup V := by
  let e := unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
    (fixedField_toSubgroup_top_eq_fieldRange K)
  ext a
  obtain ⟨x, rfl⟩ : ∃ x : Kˣ, e (Additive.ofMul x) = a := ⟨(e.symm a).toMul, by simp⟩
  rw [Formation.mem_normSubgroup, groundEquivOfOpenNormal_unitsLevelEquiv,
    localGroundEquiv_mem_normSubgroup_iff, mem_localGroundOrderIso, AddEquiv.symm_apply_apply,
    toMul_ofMul]

/-! ### Order properties -/

/-- *Local norm subgroups are monotone in the layer subgroup.* If $`V \le W`, then the class field
of $`W` is contained in that of $`V`, and every norm from the larger field is a norm from the
smaller field. -/
theorem localNormSubgroup_mono : Monotone (localNormSubgroup K) := fun V W h ↦ by
  rw [← (localGroundOrderIso K).le_iff_le, localGroundOrderIso_localNormSubgroup,
    localGroundOrderIso_localNormSubgroup]
  exact (unitsFormation K).normSubgroup_mono h

/-- *The top layer has the whole unit group as its norm subgroup.* It cuts out the ground field
itself, whose norm to itself is the identity. This pins the direction of the local class-field
correspondence. -/
@[simp]
theorem localNormSubgroup_top :
    localNormSubgroup K ⊤ = ⊤ := by
  apply (localGroundOrderIso K).injective
  rw [localGroundOrderIso_localNormSubgroup, Formation.normSubgroup_top, map_top]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- *Concrete norm limitation.* A finite Galois extension of a nonarchimedean local field and
its maximal abelian subextension have the same norm subgroup. -/
theorem localNormSubgroup_maximalAbelianLayer
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    localNormSubgroup K V.maximalAbelianLayer = localNormSubgroup K V := by
  apply (localGroundOrderIso K).injective
  rw [localGroundOrderIso_localNormSubgroup, localGroundOrderIso_localNormSubgroup,
    (localClassFormation K).normSubgroup_maximalAbelianLayer]

end Formation

end TauCeti.ClassFieldTheory
