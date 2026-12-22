/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewModule
public import TauCeti.Algebra.OreExtension.UnitResolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius cohomology as $`\operatorname{Ext}` over the skew polynomial ring

Let $`M` be a linearized Frobenius module over $`(S, \sigma)`, with $`\sigma`-semilinear Frobenius
$`F`. The skew polynomial ring $`S\{F\} = S[F; \sigma]`, with $`F \cdot a = \sigma(a) \cdot F`, is
the Ore extension {name}`TauCeti.OreExtension` with endomorphism
{name}`RingHom.toIntAlgHom` of $`\sigma` and zero derivation. Letting $`F` act by the Frobenius
makes $`M` a left $`S\{F\}`-module {name}`TauCeti.FrobeniusModuleCat.toSkewModuleCat` of $`M`, and
the unit module $`S`, with $`F` acting by $`\sigma`, is {name}`TauCeti.OreExtension.unitModuleCat`.

The Frobenius cohomology of $`M` is $`\operatorname{Ext}` over $`S\{F\}` out of the unit module:

* $`\operatorname{Ext}^0_{S\{F\}}(S, M) \simeq H^0 = \ker(F - 1)`, the Frobenius-fixed vectors;
* $`\operatorname{Ext}^1_{S\{F\}}(S, M) \simeq H^1 = M / (F - 1) M`;
* $`\operatorname{Ext}^i_{S\{F\}}(S, M) = 0` for $`i \ge 2`
  ({name}`TauCeti.OreExtension.subsingleton_ext_unitModuleCat`), matching the vanishing of the
  Frobenius cohomology outside degrees $`0` and $`1`
  ({name}`Module.End.isZero_subOneComplex_homology`).

These come from the length-one resolution of the unit module by _right_ multiplication by $`F - 1`
({name}`TauCeti.OreExtension.unitShortComplex`), which under
$`\operatorname{Hom}_{S\{F\}}(S\{F\}, M) \simeq M` becomes the differential $`F - 1` of the
Frobenius cohomology complex.

## Main definitions

* {forward}`TauCeti.FrobeniusModuleCat.extZeroAddEquiv` and
  {forward}`TauCeti.FrobeniusModuleCat.extOneAddEquiv`:
  $`\operatorname{Ext}^0_{S\{F\}}(S, M) \simeq \ker(F - 1)` and
  $`\operatorname{Ext}^1_{S\{F\}}(S, M) \simeq M / (F - 1) M`.
* {forward}`TauCeti.FrobeniusModuleCat.extZeroAddEquivHomology` and
  {forward}`TauCeti.FrobeniusModuleCat.extOneAddEquivHomology`: the same groups as the cohomology of
  the Frobenius cohomology complex in degrees $`0` and $`1`.

## Main results

* {forward}`TauCeti.FrobeniusModuleCat.coe_extZeroAddEquiv_mk₀`: a morphism $`f` from the unit
  module corresponds to the fixed vector $`f(1)`; conversely,
  {forward (full := TauCeti.FrobeniusModuleCat.extZeroAddEquiv_symm_apply)}`extZeroAddEquiv_symm_apply`
  sends a fixed vector $`m` to the morphism sending $`1` to $`m`.
* {forward}`TauCeti.FrobeniusModuleCat.extOneAddEquiv_symm_mk`: the class of $`m` in
  $`\operatorname{Ext}^1` is the pushout of the extension class of the resolution along
  $`p \mapsto p \cdot m`.
* {forward}`TauCeti.FrobeniusModuleCat.homologyZeroIso_hom_extZeroAddEquivHomology` and
  {forward}`TauCeti.FrobeniusModuleCat.extOneAddEquivHomology_symm_homologyOneIso_inv`: the
  identifications with the cohomology agree with
  {forward (full := TauCeti.FrobeniusModuleCat.extZeroAddEquiv)}`extZeroAddEquiv` and
  {forward (full := TauCeti.FrobeniusModuleCat.extOneAddEquiv)}`extOneAddEquiv` under
  {name (full := TauCeti.FrobeniusModuleCat.homologyZeroIso)}`homologyZeroIso` and
  {name (full := TauCeti.FrobeniusModuleCat.homologyOneIso)}`homologyOneIso`.

## References

* K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory: foundations_, Astérisque 371 (2015),
  Definition 1.5.4 and Remark 1.5.6.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace TauCeti.FrobeniusModuleCat

open OreExtension

variable {S : Type u} [CommRing S] {σ : S →+* S} (M : FrobeniusModuleCat σ)

/-- $`F - 1` on {lean}`M.toSkewModuleCat` is $`F - 1` on {lean}`M`. -/
private theorem symm_of_X_sub_one_smul (y : SkewModule M.skewFrobenius) :
    (SkewModule.of M.skewFrobenius).symm ((X - 1 : OreExtension σ.toIntAlgHom 0) • y) =
      M.frobeniusSubOne ((SkewModule.of M.skewFrobenius).symm y) := by
  rw [← (SkewModule.of M.skewFrobenius).apply_symm_apply y, X_sub_one_smul_of,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, frobeniusSubOne_apply]

/-- A vector of {lean}`M` is killed by $`F - 1` on {lean}`M.toSkewModuleCat` exactly when it is
Frobenius-fixed. -/
theorem of_mem_ker_X_sub_one_iff {m : M.carrier} :
    SkewModule.of M.skewFrobenius m ∈ LinearMap.ker
        (DistribSMul.toLinearMap ℤ M.toSkewModuleCat (X - 1 : OreExtension σ.toIntAlgHom 0)) ↔
      m ∈ LinearMap.ker M.frobeniusSubOne := by
  simp [sub_eq_zero]

/-- The vectors of {lean}`M.toSkewModuleCat` killed by $`F - 1` are the Frobenius-fixed vectors of
{lean}`M`. -/
private theorem map_ker_X_sub_one :
    (LinearMap.ker (DistribSMul.toLinearMap ℤ M.toSkewModuleCat
        (X - 1 : OreExtension σ.toIntAlgHom 0))).map
        ((SkewModule.of M.skewFrobenius).symm.toIntLinearEquiv :
          M.toSkewModuleCat →ₗ[ℤ] M.carrier) =
      (LinearMap.ker M.frobeniusSubOne).restrictScalars ℤ := by
  ext m
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, DistribSMul.toLinearMap_apply,
    ← (SkewModule.of M.skewFrobenius).symm.map_eq_zero_iff, symm_of_X_sub_one_smul]
  simp

/-- The Frobenius-fixed vectors of {lean}`M` are the vectors of {lean}`M.toSkewModuleCat` killed by
$`F - 1`. -/
private def kerAddEquiv :
    LinearMap.ker
        (DistribSMul.toLinearMap ℤ M.toSkewModuleCat (X - 1 : OreExtension σ.toIntAlgHom 0)) ≃+
      LinearMap.ker M.frobeniusSubOne :=
  (LinearEquiv.ofSubmodules _ _ _ (map_ker_X_sub_one M)).toAddEquiv

private theorem coe_kerAddEquiv_apply
    (x : LinearMap.ker
      (DistribSMul.toLinearMap ℤ M.toSkewModuleCat (X - 1 : OreExtension σ.toIntAlgHom 0))) :
    (kerAddEquiv M x : M.carrier) = (SkewModule.of M.skewFrobenius).symm x :=
  LinearEquiv.ofSubmodules_apply _ (map_ker_X_sub_one M) x

/-- The cokernel of $`F - 1` on {lean}`M` is that of $`F - 1` on {lean}`M.toSkewModuleCat`. -/
private def quotientAddEquiv :
    M.toSkewModuleCat ⧸
        LinearMap.range (DistribSMul.toLinearMap ℤ M.toSkewModuleCat
          (X - 1 : OreExtension σ.toIntAlgHom 0)) ≃+
      M.carrier ⧸ LinearMap.range M.frobeniusSubOne :=
  LinearEquiv.toAddEquiv <|
    (Submodule.Quotient.equiv _ ((LinearMap.range M.frobeniusSubOne).restrictScalars ℤ)
      (SkewModule.of M.skewFrobenius).symm.toIntLinearEquiv <| by
        ext m
        simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.restrictScalars_mem]
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨(SkewModule.of M.skewFrobenius).symm y, (symm_of_X_sub_one_smul M y).symm⟩
        · rintro ⟨y, rfl⟩
          refine ⟨_, ⟨SkewModule.of M.skewFrobenius y, rfl⟩, ?_⟩
          exact (symm_of_X_sub_one_smul M _).trans
            (congrArg M.frobeniusSubOne ((SkewModule.of M.skewFrobenius).symm_apply_apply y))).trans
    (Submodule.Quotient.restrictScalarsEquiv ℤ _)

private theorem quotientAddEquiv_symm_mk (m : M.carrier) :
    (quotientAddEquiv M).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (SkewModule.of M.skewFrobenius m) := by
  simp only [quotientAddEquiv, LinearEquiv.coe_toAddEquiv, ← LinearEquiv.coe_toAddEquiv_symm,
    LinearEquiv.coe_addEquiv_apply, LinearEquiv.symm_trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.Quotient.equiv_symm,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap,
    AddEquiv.toIntLinearEquiv_symm, LinearEquiv.symm_symm, AddEquiv.coe_toIntLinearEquiv]

/-- $`\operatorname{Ext}^0` over the skew polynomial ring $`S\{F\}` from the unit module {lean}`S`
to {lean}`M` is the group $`\ker (F - 1)` of Frobenius-fixed vectors of {lean}`M`. -/
def extZeroAddEquiv :
    Ext.{u} (unitModuleCat σ.toIntAlgHom) M.toSkewModuleCat 0 ≃+ LinearMap.ker M.frobeniusSubOne :=
  (OreExtension.extZeroAddEquiv _ _).trans (kerAddEquiv M)

/-- The class in $`\operatorname{Ext}^0` of a morphism {lean}`f` from the unit module to {lean}`M`
is the Frobenius-fixed vector $`f(1)`. -/
@[simp]
theorem coe_extZeroAddEquiv_mk₀ (f : unitModuleCat σ.toIntAlgHom ⟶ M.toSkewModuleCat) :
    (M.extZeroAddEquiv (Ext.mk₀ f) : M.carrier) =
      (SkewModule.of M.skewFrobenius).symm
        (f (SkewModule.of (σ.toIntAlgHom : S →+* S).toSemilinearMap 1)) :=
  (coe_kerAddEquiv_apply M _).trans
    (congrArg (SkewModule.of M.skewFrobenius).symm (OreExtension.coe_extZeroAddEquiv_mk₀ _ _ f))

/-- A Frobenius-fixed vector {lean}`m` corresponds to the class in $`\operatorname{Ext}^0` of the
morphism from the unit module to {lean}`M` sending $`1` to {lean}`m`. -/
@[simp]
theorem extZeroAddEquiv_symm_apply (m : LinearMap.ker M.frobeniusSubOne) :
    M.extZeroAddEquiv.symm m = Ext.mk₀ (homOfMemKer σ.toIntAlgHom M.toSkewModuleCat
      ⟨SkewModule.of M.skewFrobenius m, (M.of_mem_ker_X_sub_one_iff).mpr m.property⟩) :=
  M.extZeroAddEquiv.symm_apply_eq.mpr <| Subtype.ext <| by
    rw [coe_extZeroAddEquiv_mk₀, homOfMemKer_apply]
    simp

/-- $`\operatorname{Ext}^1` over the skew polynomial ring $`S\{F\}` from the unit module {lean}`S`
to {lean}`M` is the cokernel $`M / (F - 1) M`. -/
def extOneAddEquiv :
    Ext.{u} (unitModuleCat σ.toIntAlgHom) M.toSkewModuleCat 1 ≃+
      M.carrier ⧸ LinearMap.range M.frobeniusSubOne :=
  (OreExtension.extOneAddEquiv _ _).trans (quotientAddEquiv M)

/-- Under {name}`extOneAddEquiv`, the class of $`m \in M` is the pushout of the extension class of
the resolution $`0 \to S\{F\} \to S\{F\} \to S \to 0` along the map $`S\{F\} \to M`,
$`p \mapsto p \cdot m`. -/
@[simp]
theorem extOneAddEquiv_symm_mk (m : M.carrier) :
    M.extOneAddEquiv.symm (Submodule.Quotient.mk m) =
      (unitShortComplex_shortExact σ.toIntAlgHom).extClass.comp
        (Ext.mk₀ (ModuleCat.ofHom (LinearMap.toSpanSingleton _ M.toSkewModuleCat
          (SkewModule.of M.skewFrobenius m)))) (add_zero 1) := by
  rw [extOneAddEquiv, AddEquiv.symm_trans_apply, quotientAddEquiv_symm_mk,
    OreExtension.extOneAddEquiv_symm_mk]

/-- $`\operatorname{Ext}^0_{S\{F\}}(S, M)` is the Frobenius cohomology of {lean}`M` in degree $`0`.
-/
def extZeroAddEquivHomology :
    Ext.{u} (unitModuleCat σ.toIntAlgHom) M.toSkewModuleCat 0 ≃+ M.cochainComplex.homology 0 :=
  M.extZeroAddEquiv.trans M.homologyZeroIso.toLinearEquiv.symm.toAddEquiv

/-- $`\operatorname{Ext}^1_{S\{F\}}(S, M)` is the Frobenius cohomology of {lean}`M` in degree $`1`.
-/
def extOneAddEquivHomology :
    Ext.{u} (unitModuleCat σ.toIntAlgHom) M.toSkewModuleCat 1 ≃+ M.cochainComplex.homology 1 :=
  M.extOneAddEquiv.trans M.homologyOneIso.toLinearEquiv.symm.toAddEquiv

/-- Under {name}`homologyZeroIso`, the degree $`0` cohomology class of
$`e \in \operatorname{Ext}^0_{S\{F\}}(S, M)` is the Frobenius-fixed vector
{lean}`extZeroAddEquiv M e`. -/
@[simp]
theorem homologyZeroIso_hom_extZeroAddEquivHomology
    (e : Ext.{u} (unitModuleCat σ.toIntAlgHom) M.toSkewModuleCat 0) :
    M.homologyZeroIso.hom (M.extZeroAddEquivHomology e) = M.extZeroAddEquiv e :=
  M.homologyZeroIso.toLinearEquiv.apply_symm_apply (M.extZeroAddEquiv e)

/-- The degree $`1` cohomology class corresponding under {name}`homologyOneIso` to
$`x \in M / (F - 1) M` is the class in $`\operatorname{Ext}^1_{S\{F\}}(S, M)` corresponding to
{lean}`x` under {name}`extOneAddEquiv`. -/
@[simp]
theorem extOneAddEquivHomology_symm_homologyOneIso_inv
    (x : M.carrier ⧸ LinearMap.range M.frobeniusSubOne) :
    M.extOneAddEquivHomology.symm (M.homologyOneIso.inv x) = M.extOneAddEquiv.symm x :=
  congrArg M.extOneAddEquiv.symm (M.homologyOneIso.toLinearEquiv.apply_symm_apply x)

end TauCeti.FrobeniusModuleCat
