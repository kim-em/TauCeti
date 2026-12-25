/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Abelian.Maximal
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Restriction
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.NormSubgroup
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import scripts.DocRoles

set_option doc.verso true

/-!
# The absolute local Artin map

Let $`K` be a nonarchimedean local field. The local class formation
{name}`TauCeti.ClassFieldTheory.localClassFormation` of $`K` lives on the formation of $`(K^s)^x`
over the absolute Galois group $`G_K = \operatorname{Gal}(K^s/K)`. Its ground level is $`K^x`. Its
absolute Artin map
{name (full := TauCeti.ClassFieldTheory.ClassFormation.absoluteArtinMap)}`ClassFormation.absoluteArtinMap`
is the inverse limit of the finite Artin maps. Reading it through these identifications gives the
*absolute local Artin map*

```
artinMap K : Kˣ →* G_K^ab,
```

normalized, like the finite local Artin maps, by arithmetic Frobenius. Its target is
{name}`Field.absoluteGaloisGroupAbelianization` of $`K`, the topological abelianization of Mathlib's
absolute Galois group $`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)`, taken at the
algebraic closure. The comparison between the two closures is
{name}`TauCeti.absoluteGaloisGroupRestrictEquiv`, restriction to the separable closure.

The finite restrictions of $`\operatorname{artinMap}(K)` are the finite local Artin maps
({forward (full := TauCeti.ClassFieldTheory.artinMap_restrict)}`artinMap_restrict`): if
$`\sigma \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)` represents the absolute Artin
symbol of $`x \in K^x`, then for every finite Galois extension $`L/K` embedded in $`K^s` by
$`\iota`, the Artin symbol of $`x` in $`\operatorname{Gal}(L/K)^{ab}` is the class of the
restriction of $`\sigma` to $`L`. The image of $`\operatorname{artinMap}(K)` is dense
({forward (full := TauCeti.ClassFieldTheory.denseRange_artinMap)}`denseRange_artinMap`), but it is
not all of $`G_K^{ab}`, so no statement about $`G_K^{ab}` follows from one about the image alone.

The norm subgroups of $`K^x` are the preimages of the open subgroups of $`G_K^{ab}`: every open
subgroup of $`G_K^{ab}` is cut out by some finite Galois extension $`L/K`, and its preimage under
{forward}`TauCeti.ClassFieldTheory.artinMap` of $`K` is the norm group $`N_{L/K}(L^x)`
({forward (full := TauCeti.ClassFieldTheory.exists_artinMap_mem_iff)}`exists_artinMap_mem_iff`), the
kernel of the finite local Artin map. Conversely every norm subgroup is such a preimage
({forward (full := TauCeti.ClassFieldTheory.exists_openSubgroup_artinMap_mem_iff)}`exists_openSubgroup_artinMap_mem_iff`).
Since norm groups of finite separable extensions are open,
{forward}`TauCeti.ClassFieldTheory.artinMap` of $`K` is continuous
({forward (full := TauCeti.ClassFieldTheory.continuous_artinMap)}`continuous_artinMap`), and its
kernel is the intersection of all norm subgroups
({forward (full := TauCeti.ClassFieldTheory.ker_artinMap_eq_iInf)}`ker_artinMap_eq_iInf`).

The absolute Artin map is functorial for the norm
({forward (full := TauCeti.ClassFieldTheory.artinMap_norm)}`artinMap_norm`). For a finite extension
$`L/K` embedded in $`K^s` by $`\operatorname{iota}`, {name}`TauCeti.absoluteGaloisGroupExtend`
applied to $`K`, $`L` and $`\operatorname{iota}` embeds $`G_L` in $`G_K` as
$`\operatorname{Gal}(K^s/\operatorname{iota}(L))`, and it carries the Artin symbol of $`x \in L^x`
to that of $`N_{L/K} x`. The proof compares the two local class formations on corresponding layers
({name}`TauCeti.ClassFieldTheory.artinMap_localFormationLayerEquiv`) and then uses the Artin–Tate
diagram for the norm inside the formation of $`K`
({name}`TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundNorm`). On ground levels, that norm
is the field norm $`N_{L/K}`
({name}`TauCeti.ClassFieldTheory.groundNorm_layerRestriction_localFormationMap`).

The absolute Artin map is natural in the local field
({forward (full := TauCeti.ClassFieldTheory.artinMap_congr)}`artinMap_congr`). A continuous
isomorphism $`e : K \simeq_{+*} K'`, extended to the algebraic closures by $`e'`, carries
$`\operatorname{Art}_K(x)` to $`\operatorname{Art}_{K'}(e(x))`. Conjugation by $`e'` is determined
only up to an inner automorphism of $`G_{K'}`, which is invisible in $`G_{K'}^{ab}`. This transports
Artin symbols across identifications of local fields, for instance from a completion of a number
field to a concrete model such as $`\mathbb{Q}_p`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.artinMap` of $`K`: the absolute local Artin map (a monoid
  homomorphism from $`K^x` to $`G_K^{ab}`).

## Main results

* {forward}`TauCeti.ClassFieldTheory.artinMap_apply`: {forward}`TauCeti.ClassFieldTheory.artinMap`
  of $`K` is the absolute Artin map of the local class formation, read through the identification of
  its ground level with $`K^x` and the comparison of absolute Galois groups.
* {forward}`TauCeti.ClassFieldTheory.artinMap_restrict`: the finite restrictions of the absolute
  local Artin map are the finite local Artin maps.
* {forward}`TauCeti.ClassFieldTheory.abelianization_of_restrictNormalHom_maximalAbelianExtension_artinMap`:
  restricting {forward}`TauCeti.ClassFieldTheory.artinMap` of $`K` at $`x` from $`K^{ab}` to a
  finite subextension $`M` computes $`\operatorname{normResidue}(K, M, x)`.
* {forward}`TauCeti.ClassFieldTheory.mem_normGroup_of_mk_eq_artinMap_of_restrictNormalHom_eq_one`,
  {forward}`TauCeti.ClassFieldTheory.mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap`,
  {forward}`TauCeti.ClassFieldTheory.mem_normGroup_of_mk_eq_artinMap_of_fixes`: an element whose
  Artin symbol restricts trivially to (or fixes) a finite Galois extension $`M/K` is a norm from
  $`M`, and conversely when $`M/K` is abelian.
* {forward}`TauCeti.ClassFieldTheory.mem_normGroup_fixedField_iff`: for a finite abelian extension
  $`M/K`, an element is a norm from the fixed field of $`H \le \operatorname{Gal}(M/K)` exactly when
  its norm residue symbol lies in $`H`.
* {forward}`TauCeti.ClassFieldTheory.denseRange_artinMap`: the absolute local Artin map has dense
  image.
* {forward}`TauCeti.ClassFieldTheory.exists_artinMap_mem_iff`: the preimage of an open subgroup of
  $`G_K^{ab}` is a norm subgroup.
* {forward}`TauCeti.ClassFieldTheory.exists_openSubgroup_artinMap_mem_iff`: every norm subgroup is
  the preimage of an open subgroup of $`G_K^{ab}`.
* {forward}`TauCeti.ClassFieldTheory.continuous_artinMap`: the absolute local Artin map is
  continuous.
* {forward}`TauCeti.ClassFieldTheory.ker_artinMap_eq_iInf`: its kernel is the intersection of all
  norm subgroups.
* {forward}`TauCeti.ClassFieldTheory.artinMap_norm`: the absolute local Artin map is functorial for
  the norm of a finite extension.
* {forward}`TauCeti.ClassFieldTheory.artinMap_congr`: the absolute local Artin map is natural for
  continuous isomorphisms of local fields.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter V, §1.
* J.-P. Serre, _Local class field theory_, in J. W. S. Cassels and A. Fröhlich (eds.),
  _Algebraic Number Theory_, Chapter VI, §2.
* J.-P. Serre, _Local Fields_, Chapter XI, §3 (functoriality of the reciprocity map).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open NormalLayer

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The *absolute local Artin map* (a monoid homomorphism from $`K^x` to $`G_K^{ab}`) of a
nonarchimedean local field {lean}`K`, into the topological abelianization of the absolute Galois
group {lean}`Gal(AlgebraicClosure K/K)`. It is the map {name}`ClassFormation.fieldArtinMap` of the
local class formation, that is, its absolute Artin map ({forward}`artinMap_apply`), the inverse
limit of the finite local Artin maps ({forward}`artinMap_restrict`). It has dense image
({forward}`denseRange_artinMap`). -/
def artinMap : Kˣ →* Field.absoluteGaloisGroupAbelianization K :=
  (localClassFormation K).fieldArtinMap

/-- *The absolute local Artin map is the absolute Artin map of the local class formation*: the
absolute Artin symbol of $`x \in K^x`, regarded as an element of the ground level
$`((K^s)^x)^{G_K}`, carried from $`\operatorname{Gal}(K^s/K)^{ab}` to
$`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)^{ab}`. -/
theorem artinMap_apply (x : Kˣ) :
    artinMap K x = (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
      ((localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x))).toMul :=
  (localClassFormation K).fieldArtinMap_apply x

/-- *The finite restrictions of the absolute local Artin map are the finite local Artin maps.* If
$`\sigma \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)` represents the absolute Artin
symbol of $`x \in K^x`, then for every finite Galois extension $`L/K` embedded in the separable
closure by {lean}`ι`, the Artin symbol of {lean}`x` in $`\operatorname{Gal}(L/K)^{ab}` is the class
of the restriction of {lean}`σ` to {lean}`L`. -/
theorem artinMap_restrict (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) (x : Kˣ) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    localArtinMap K L ι (Additive.ofMul x) =
      Additive.ofMul
        (Group.Abelianization.of (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ))) := by
  set V := fixingOpenNormalSubgroup K L
  set a := unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
    (fixedField_toSubgroup_top_eq_fieldRange K)
    (Additive.ofMul x)
  -- The absolute Artin symbol of `x` for the local class formation is the class of the
  -- restriction of `σ` to the separable closure.
  have habs : (localClassFormation K).absoluteArtinMap a =
      Additive.ofMul ((absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    (localClassFormation K).absoluteArtinMap_eq_of_mk_eq_fieldArtinMap x σ hσ
  have hground : groundEquivOfOpenNormal (unitsFormation K) V a =
      unitsLevelEquiv (Algebra.ofId K (SeparableClosure K)) (fixedField_ground_ofOpenNormal K V)
        (Additive.ofMul x) :=
    Subtype.ext (by simp [a])
  have hmem : (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K) ∈
      (ofOpenNormal V).ground := by
    simp
  rw [localArtinMap_apply, localArtinEquiv_mk, ← hground,
    ← (localClassFormation K).abelianizationRestrict_absoluteArtinMap, habs,
    abelianizationRestrict_mk V ⟨_, hmem⟩, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
    Group.abelianizationCongr_of, layerGalEquiv_mk]

/-- *Finite restrictions of {lean}`artinMap K` on $`K^{ab}/K`.* Let {lean}`M` be a finite
intermediate field of {lean}`maximalAbelianExtension K (AlgebraicClosure K)` over {lean}`K`. Reading
{lean}`artinMap K x` as an automorphism of $`K^{ab}` via
{name}`topologicalAbelianizationEquivMaximalAbelianExtension` and restricting to {lean}`M` computes
{lean}`normResidue K M x`. -/
theorem abelianization_of_restrictNormalHom_maximalAbelianExtension_artinMap
    (M : IntermediateField K (maximalAbelianExtension K (AlgebraicClosure K)))
    [FiniteDimensional K M] (x : Kˣ) :
    Group.Abelianization.of
        (AlgEquiv.restrictNormalHom M
          (topologicalAbelianizationEquivMaximalAbelianExtension K (AlgebraicClosure K)
            (artinMap K x))) =
      normResidue K M (x : Kˣ ⧸ normGroup K M) := by
  let Kab := maximalAbelianExtension K (AlgebraicClosure K)
  let ιSep : Kab →ₐ[K] SeparableClosure K :=
    IntermediateField.inclusion
      (maximalAbelianExtension_le_separableClosure K (AlgebraicClosure K))
  let ι : M →ₐ[K] SeparableClosure K := ιSep.comp M.val
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K x)
  let σ₀ : Gal(AlgebraicClosure K/K) := σ
  have hmk :
      topologicalAbelianizationEquivMaximalAbelianExtension K (AlgebraicClosure K)
          (artinMap K x) =
        AlgEquiv.restrictNormalHom Kab σ₀ := by
    rw [← hσ]
    exact AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk σ₀
  have hcomp : Kab.val.comp M.val = (separableClosure K (AlgebraicClosure K)).val.comp ι :=
    AlgHom.ext fun _ ↦ rfl
  have hres :
      AlgEquiv.restrictNormalHom M
          (topologicalAbelianizationEquivMaximalAbelianExtension K (AlgebraicClosure K)
            (artinMap K x)) =
        ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) := by
    rw [hmk, absoluteGaloisGroupRestrictEquiv_apply K σ₀,
      ← IntermediateField.restrictNormalHom_val M, ← IntermediateField.restrictNormalHom_val Kab,
      ← IntermediateField.restrictNormalHom_val (separableClosure K (AlgebraicClosure K)),
      AlgHom.restrictNormalHom_restrictNormalHom, AlgHom.restrictNormalHom_restrictNormalHom,
      hcomp]
  rw [hres, normResidue_mk K M ι x, artinMap_restrict K M ι x σ hσ, toMul_ofMul]

/-- If a representative $`\sigma \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)` of
the absolute Artin symbol of $`x \in K^x` restricts trivially to a finite Galois extension $`L/K`
along {lean}`ι : L →ₐ[K] SeparableClosure K`, then {lean}`x` is a norm from {lean}`L`. -/
theorem mem_normGroup_of_mk_eq_artinMap_of_restrictNormalHom_eq_one (L : Type*) [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    {x : Kˣ} (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x)
    (h : ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) = 1) :
    x ∈ normGroup K L := by
  rw [← localArtinMap_eq_zero_iff K L ι, artinMap_restrict K L ι x σ hσ, h, map_one, ofMul_one]

open scoped IsMulCommutative in
/-- *Abelian Artin-restriction norm criterion.* For a finite abelian Galois extension $`L/K`
embedded in {lean}`SeparableClosure K` by {lean}`ι`, an element $`x \in K^x` is a norm from
{lean}`L` if and only if any representative
$`\sigma \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)` of {lean}`artinMap K x`
restricts to $`1` on {lean}`L`. -/
theorem mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap (L : Type*) [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (ι : L →ₐ[K] SeparableClosure K) {x : Kˣ} (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    x ∈ normGroup K L ↔ ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) = 1 := by
  rw [← localArtinMap_eq_zero_iff K L ι, artinMap_restrict K L ι x σ hσ, ofMul_eq_zero,
    ← map_one Group.Abelianization.of, Group.Abelianization.of_injective.eq_iff]

/-- *An Artin symbol that fixes a finite Galois extension comes from a norm.* If
$`\sigma \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)` represents the absolute Artin
symbol of $`x \in K^x` and fixes pointwise a finite Galois extension {lean}`M` of {lean}`K` inside
the algebraic closure, then {lean}`x` is a norm from {lean}`M`. This is {name}`artinMap_restrict`
combined with the kernel of the finite local Artin map ({name}`localArtinMap_eq_zero_iff`). -/
theorem mem_normGroup_of_mk_eq_artinMap_of_fixes {x : Kˣ} (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x)
    (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [IsGalois K M]
    (hσM : ∀ z : M, DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ (z : AlgebraicClosure K) = z) :
    x ∈ normGroup K M := by
  -- `M` is separable over `K`, so it embeds in the separable closure.
  let ι : M →ₐ[K] SeparableClosure K :=
    M.val.codRestrict (separableClosure K (AlgebraicClosure K)).toSubalgebra
      fun z ↦ mem_separableClosure_iff.2 ((Algebra.IsSeparable.isSeparable K z).map M.val
        M.val.injective)
  refine mem_normGroup_of_mk_eq_artinMap_of_restrictNormalHom_eq_one K M ι σ hσ ?_
  refine AlgEquiv.ext fun y ↦ ι.injective <|
    (ι.restrictNormalHom_commutes _ y).trans (Subtype.ext ?_)
  rw [AlgEquiv.one_apply]
  refine (coe_absoluteGaloisGroupRestrictEquiv_apply K σ (ι y)).trans ?_
  have hιy : ((ι y : SeparableClosure K) : AlgebraicClosure K) = y :=
    AlgHom.coe_codRestrict _ _ _ y
  rw [hιy, hσM y]
  exact hιy.symm

variable {K} {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M] [IsAbelianGalois K M] in
/-- *Norms from a subextension of an abelian extension.* Let $`M/K` be a finite abelian extension
and {name}`H` a subgroup of $`\operatorname{Gal}(M/K)`. If $`\sigma \in \operatorname{Gal}(M/K)` is
the norm residue symbol of $`u \in K^x`, then {lean}`u` is a norm from the fixed field of {name}`H`
exactly when $`\sigma \in H`. -/
theorem mem_normGroup_fixedField_iff (H : Subgroup Gal(M/K)) {u : Kˣ} {σ : Gal(M/K)}
    (hσ : Group.Abelianization.of σ = normResidue K M u) :
    u ∈ normGroup K (IntermediateField.fixedField H) ↔ σ ∈ H := by
  have := IsAbelianGalois.tower_bot K (IntermediateField.fixedField H) M
  let ι : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap K u)
  -- `σ` is the restriction of a representative `τ` of the absolute Artin symbol of `u`, and the
  -- Artin symbol of `u` for the fixed field is the restriction of `σ`.
  have hστ : σ = ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K τ) := by
    refine Group.Abelianization.of_injective ?_
    rw [hσ, normResidue_mk K M ι, artinMap_restrict K M ι u τ hτ, toMul_ofMul]
  rw [← localArtinMap_eq_zero_iff K _ (ι.comp (IntermediateField.fixedField H).val),
    artinMap_restrict K _ _ u τ hτ, ← AlgHom.restrictNormalHom_restrictNormalHom, ← hστ,
    IntermediateField.restrictNormalHom_val, ofMul_eq_zero,
    abelianization_of_restrictNormalHom_fixedField_eq_one_iff]

/-- *The absolute local Artin map has dense image*: it reaches every finite quotient of
$`G_K^{ab}`, because every finite local Artin map is surjective. -/
theorem denseRange_artinMap : DenseRange (artinMap K) := by
  have hfun : ⇑(artinMap K) =
      ⇑(absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr ∘
      (fun a ↦ ((localClassFormation K).absoluteArtinMap a).toMul) ∘
      ⇑(unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_toSubgroup_top_eq_fieldRange K)) ∘
      Additive.ofMul :=
    funext (artinMap_apply K)
  rw [hfun, DenseRange, ← Function.comp_assoc,
    ((unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
      (fixedField_toSubgroup_top_eq_fieldRange K)).surjective.comp
        Additive.ofMul.surjective).range_comp]
  exact (ContinuousMulEquiv.surjective _).denseRange.comp
    (localClassFormation K).denseRange_absoluteArtinMap (map_continuous _)

/-- *The preimage of an open subgroup under the absolute local Artin map is a norm subgroup.* For
every open subgroup {lean}`U` of $`G_K^{ab}` there is an open normal subgroup $`V` of $`G_K`,
cutting out the finite Galois extension $`\operatorname{classField}(K, V)`, such that the Artin
symbol of $`x \in K^x` lies in {lean}`U` exactly when $`x` is a norm from
$`\operatorname{classField}(K, V)`.
-/
theorem exists_artinMap_mem_iff
    (U : OpenSubgroup (Field.absoluteGaloisGroupAbelianization K)) :
    ∃ V : OpenNormalSubgroup (AbsoluteGaloisGroup K), ∀ x : Kˣ,
      artinMap K x ∈ U ↔ x ∈ localNormSubgroup K V := by
  set e := (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
  obtain ⟨V, hV⟩ := (localClassFormation K).exists_absoluteArtinMap_mem_iff
    (U.comap (e : TopologicalAbelianization (AbsoluteGaloisGroup K) →* _) (map_continuous e))
  refine ⟨V, fun x ↦ ?_⟩
  rw [← localGroundEquiv_mem_normSubgroup_iff, ← groundEquivOfOpenNormal_unitsLevelEquiv, ← hV,
    OpenSubgroup.mem_comap, MonoidHom.coe_ofClass, artinMap_apply]

/-- *Every local norm subgroup is the preimage of an open subgroup under the absolute local Artin
map.* For every open normal subgroup {lean}`V` of $`G_K` there is an open subgroup $`U` of
$`G_K^{ab}`, the kernel of the projection
$`G_K^{ab} \to \operatorname{Gal}(\operatorname{classField}(K, V)/K)^{ab}`, such that the Artin
symbol of $`x \in K^x` lies in $`U` exactly when $`x` is a norm from {lean}`classField K V`. This is
the converse of {name}`exists_artinMap_mem_iff`. -/
theorem exists_openSubgroup_artinMap_mem_iff (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    ∃ U : OpenSubgroup (Field.absoluteGaloisGroupAbelianization K), ∀ x : Kˣ,
      artinMap K x ∈ U ↔ x ∈ localNormSubgroup K V := by
  set e := (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
  -- the kernel of the projection onto `(G_K/V)^ab` contains the open image of `V`
  let ρ := MonoidHom.toAdditive.symm (abelianizationRestrict V)
  have hmem (y : TopologicalAbelianization (AbsoluteGaloisGroup K)) :
      y ∈ ρ.ker ↔ abelianizationRestrict V (Additive.ofMul y) = 0 :=
    MonoidHom.mem_ker.trans toMul_eq_one
  have hρ : IsOpen (ρ.ker : Set (TopologicalAbelianization (AbsoluteGaloisGroup K))) := by
    refine Subgroup.isOpen_mono (H₁ := V.toSubgroup.map (QuotientGroup.mk' _)) ?_
      (QuotientGroup.isOpenMap_coe _ V.isOpen)
    rintro _ ⟨g, hgV, rfl⟩
    have hg : g ∈ (ofOpenNormal V).ground := by simp
    rw [QuotientGroup.mk'_apply, hmem, abelianizationRestrict_mk V ⟨g, hg⟩, ofMul_eq_zero,
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr (by simpa using hgV)),
      map_one]
  refine ⟨(⟨ρ.ker, hρ⟩ : OpenSubgroup _).comap (e.symm : _ →* _) (map_continuous e.symm),
    fun x ↦ ?_⟩
  rw [OpenSubgroup.mem_comap, ← OpenSubgroup.mem_toSubgroup, MonoidHom.coe_ofClass,
    artinMap_apply, ContinuousMulEquiv.symm_apply_apply, hmem, ofMul_toMul,
    (localClassFormation K).abelianizationRestrict_absoluteArtinMap_eq_zero_iff,
    groundEquivOfOpenNormal_unitsLevelEquiv, localGroundEquiv_mem_normSubgroup_iff]

/-- *The absolute local Artin map is continuous.* The preimage of an open subgroup of $`G_K^{ab}` is
a norm subgroup ({name}`exists_artinMap_mem_iff`), and norm subgroups of finite separable extensions
are open in $`K^x`. -/
theorem continuous_artinMap : Continuous (artinMap K) := by
  refine continuous_of_continuousAt_one (artinMap K) fun N hN ↦ ?_
  rw [map_one] at hN
  obtain ⟨W, hWN, hWo, hW1⟩ := mem_nhds_iff.mp hN
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo hW1
  obtain ⟨V, hV⟩ := exists_artinMap_mem_iff K U.toOpenSubgroup
  exact Filter.mem_map.mpr <| Filter.mem_of_superset
    ((isOpen_localNormSubgroup K V).mem_nhds (one_mem _)) fun x hx ↦ hWN (hU ((hV x).mpr hx))

/-- *The kernel of the absolute local Artin map is the intersection of all norm subgroups*: the
Artin symbol of $`x \in K^x` is trivial exactly when $`x` is a norm from every finite Galois
extension of {lean}`K`. This says nothing about whether that intersection is trivial. -/
theorem ker_artinMap_eq_iInf :
    (artinMap K).ker = ⨅ V : OpenNormalSubgroup (AbsoluteGaloisGroup K), localNormSubgroup K V := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_iInf, artinMap_apply,
    map_eq_one_iff _ (ContinuousMulEquiv.injective _), toMul_eq_one,
    ClassFormation.absoluteArtinMap_eq_zero_iff]
  refine forall_congr' fun V ↦ ?_
  rw [groundEquivOfOpenNormal_unitsLevelEquiv, localGroundEquiv_mem_normSubgroup_iff]

/-! ### Norm functoriality -/

section Norm

variable {K} (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (iota : L →ₐ[K] SeparableClosure K) [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L]

/-- The norm functoriality of the absolute Artin maps of the local class formations of {lean}`L` and
{lean}`K`, read in the finite quotient of $`G_K^{ab}` cut out by an open normal subgroup
$`V \le \operatorname{Gal}(K^s/\operatorname{iota}(L))`. -/
private theorem abelianizationRestrict_absoluteArtinMap_normUnits
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hV : V ≤ (galoisSubgroup K L iota).toSubgroup) (x : Lˣ) (τ : AbsoluteGaloisGroup L)
    (hτ : (localClassFormation L).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId L (SeparableClosure L))
          (fixedField_toSubgroup_top_eq_fieldRange L)
          (Additive.ofMul x)) =
      Additive.ofMul (τ : TopologicalAbelianization (AbsoluteGaloisGroup L))) :
    abelianizationRestrict V ((localClassFormation K).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul (Algebra.normUnits K x)))) =
      abelianizationRestrict V (Additive.ofMul ((localFormationHom K L iota τ :
        AbsoluteGaloisGroup K) : TopologicalAbelianization (AbsoluteGaloisGroup K))) := by
  let V' := V.comap (localFormationHom K L iota) (continuous_localFormationHom K L iota)
  have T := layerRestriction_localFormationMap K L iota V hV
  have hτs :
      localFormationHom K L iota τ ∈ ((ofOpenNormal V').localFormationMap K L iota).ground := by
    rw [← OpenSubgroup.mem_toSubgroup, localFormationMap_ofOpenNormal_ground_toSubgroup K L iota,
      ← range_localFormationHom]
    exact ⟨τ, rfl⟩
  have hτV' : τ ∈ (ofOpenNormal V').ground := by simp
  -- The steps below are written with `Eq.trans` and `congrArg`: rewriting in these goals is slow.
  -- In the layer `V ◁ G_K`, `N x` is the norm of `iota x` from the restricted layer
  -- `V ◁ Gal(Kˢ/iota(L))`, which corresponds to the layer `V' ◁ G_L` over `L`.
  have hNx : localGroundEquiv K V (Additive.ofMul (Algebra.normUnits K x)) =
      T.groundNorm (unitsFormation K)
        ((localFormationLayerEquiv K L iota (ofOpenNormal V')).groundEquiv
          (localGroundEquiv L V' (Additive.ofMul x))) :=
    (groundNorm_layerRestriction_localFormationMap K L iota V hV _).symm.trans
      (congrArg (T.groundNorm (unitsFormation K))
        (groundEquiv_localFormationLayerEquiv_localGroundEquiv K L iota V' _).symm)
  -- In the layer `V' ◁ G_L`, the finite Artin symbol of `x` is the class of `τ`.
  have hL : (localClassFormation L).artinMap (ofOpenNormal V')
        (localGroundEquiv L V' (Additive.ofMul x)) =
      Additive.ofMul (Group.Abelianization.of
        ((⟨τ, hτV'⟩ : (ofOpenNormal V').ground) : (ofOpenNormal V').Gal)) :=
    (congrArg _ (groundEquivOfOpenNormal_unitsLevelEquiv L V' x).symm).trans
      (((localClassFormation L).abelianizationRestrict_absoluteArtinMap V' _).symm.trans
        ((congrArg _ hτ).trans (abelianizationRestrict_mk V' ⟨τ, hτV'⟩)))
  -- Pass to the layer `V ◁ G_K`, apply the Artin-Tate norm diagram to `hNx`, and compare the two
  -- local class formations to reach `hL`.
  refine ((localClassFormation K).abelianizationRestrict_absoluteArtinMap V _).trans ?_
  refine (congrArg ((localClassFormation K).artinMap (ofOpenNormal V))
    ((groundEquivOfOpenNormal_unitsLevelEquiv K V _).trans hNx)).trans ?_
  refine ((localClassFormation K).artinMap_groundNorm T _).trans ?_
  refine (congrArg T.inclusionHom ((artinMap_localFormationLayerEquiv K L iota _ _).trans
    (congrArg _ hL))).trans ?_
  refine Eq.trans ?_ (abelianizationRestrict_mk V ⟨localFormationHom K L iota τ, by simp⟩).symm
  rw [MulEquiv.toAdditive_apply_apply, toMul_ofMul, Group.abelianizationCongr_of,
    localFormationLayerEquiv_galEquiv_mk K L iota _ _ ⟨_, hτs⟩ rfl,
    LayerRestriction.inclusionHom_of, LayerRestriction.galHom_mk]
  exact congrArg (fun w ↦ Additive.ofMul (Group.Abelianization.of
    (QuotientGroup.mk w : (ofOpenNormal V).Gal))) (Subtype.ext (Subgroup.coe_inclusion _ _))

/-- *Norm functoriality of the absolute local Artin map.* Let $`L/K` be a finite extension of
nonarchimedean local fields, embedded in $`K^s` by {lean}`iota`. If
$`\tau \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(L)/L)` represents the absolute Artin
symbol of $`x \in L^x`, then its image under the embedding
{lean}`absoluteGaloisGroupExtend K L iota`, from $`G_L` to $`G_K`, represents the absolute Artin
symbol of the norm $`N_{L/K} x`: in $`G_K^{ab}`,

```
Art_K (N_{L/K} x) = absoluteGaloisGroupExtend K L iota (Art_L x).
```
-/
theorem artinMap_norm (x : Lˣ) (τ : Field.absoluteGaloisGroup L)
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization L) = artinMap L x) :
    (absoluteGaloisGroupExtend K L iota τ : Field.absoluteGaloisGroupAbelianization K) =
      artinMap K (Algebra.normUnits K x) := by
  -- On the separable closures the absolute Artin symbol of `x` is the class of the restriction
  -- `τ'` of `τ`, and `absoluteGaloisGroupExtend` is `localFormationHom`.
  set τ' := absoluteGaloisGroupRestrictEquiv L τ
  have habs := (localClassFormation L).absoluteArtinMap_eq_of_mk_eq_fieldArtinMap x τ hτ
  -- It suffices to compare the two symbols in the quotients cut out by the open normal subgroups
  -- of `G_K` contained in `Gal(Kˢ/iota(L))`.
  -- Instance search does not find zero-dimensionality within its default budget here, so
  -- assemble it from the Krull topology being Hausdorff, compact and totally disconnected.
  have : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (galoisSubgroup K L iota).isOpen (one_mem _)
  have key : (localClassFormation K).absoluteArtinMap
      (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_toSubgroup_top_eq_fieldRange K)
        (Additive.ofMul (Algebra.normUnits K x))) =
      Additive.ofMul ((localFormationHom K L iota τ' : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    eq_of_forall_le_abelianizationRestrict_eq N fun V hV ↦
      abelianizationRestrict_absoluteArtinMap_normUnits L iota V
        ((OpenNormalSubgroup.toSubgroup_le.mpr hV).trans hN) x τ' habs
  rw [artinMap_apply, key, toMul_ofMul, ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
  congr 1
  rw [ContinuousMulEquiv.eq_symm_apply, absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend,
    localFormationHom_apply]

end Norm

/-! ### Naturality in the local field -/

section Congr

variable {K} {K' : Type} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']

/-- *The absolute local Artin map is natural in the local field.* Let {lean}`e : K ≃+* K'` be a
continuous isomorphism of nonarchimedean local fields and {lean}`e'` an extension of {lean}`e` to
the algebraic closures. If $`\sigma \in G_K` represents the absolute Artin symbol of $`x \in K^x`,
then its conjugate $`\sigma' = e' \circ \sigma \circ e'^{-1} \in G_{K'}` represents the absolute
Artin symbol of {lean}`e x`:

```
Art_{K'} (e x) = e' ∘ Art_K (x) ∘ e'⁻¹.
```

Two extensions of {lean}`e` differ by an element of $`G_{K'}`, and conjugation by it is invisible in
$`G_{K'}^{ab}`, so every extension {lean}`e'` is allowed. Continuity of {lean}`e` is what makes it
compatible with the valuations of {lean}`K` and {lean}`K'`. -/
theorem artinMap_congr (e : K ≃+* K') (he : Continuous e)
    (e' : AlgebraicClosure K ≃+* AlgebraicClosure K')
    (he' : ∀ c : K, e' (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K' (AlgebraicClosure K') (e c))
    (x : Kˣ) (σ : Field.absoluteGaloisGroup K) (σ' : Field.absoluteGaloisGroup K')
    (hσσ' : ∀ y : AlgebraicClosure K, e' (σ.toRingEquiv y) = σ'.toRingEquiv (e' y))
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    (σ' : Field.absoluteGaloisGroupAbelianization K') =
      artinMap K' (Units.map e.toMonoidHom x) := by
  -- Regard `K` as an extension of degree one of `K'` along `e⁻¹`.
  let _ : Algebra K' K := e.symm.toRingHom.toAlgebra
  let eA : K' ≃ₐ[K'] K := AlgEquiv.ofCommutes (e := e.symm) fun _ ↦ rfl
  have : FiniteDimensional K' K := eA.toLinearEquiv.finiteDimensional
  have : ValuativeExtension K' K := ⟨fun {a b} ↦ by
    rw [RingHom.algebraMap_toAlgebra, ← e.toRingHom.map_vle_map_iff_of_continuous he]
    simp⟩
  let iota : K →ₐ[K'] SeparableClosure K' := (Algebra.ofId K' (SeparableClosure K')).comp eA.symm
  -- Along `iota`, `absoluteGaloisGroupExtend` is conjugation by `e'` up to an inner automorphism,
  -- and the norm of `K/K'` is `e`, so `artinMap_norm` gives the claim.
  obtain ⟨γ, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj K' K iota e' he'
  have hnorm : Algebra.normUnits K' x = Units.map e.toMonoidHom x := by
    ext
    rw [Algebra.coe_normUnits, ← eA.apply_symm_apply (x : K), Algebra.norm_eq_of_algEquiv,
      Algebra.norm_self, MonoidHom.id_apply, Units.coe_map]
    -- `eA⁻¹` is `e` as a function.
    rfl
  rw [← hnorm, ← artinMap_norm K iota x σ hσ, hγ σ σ' hσσ', QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_cancel_comm]

end Congr

end TauCeti.ClassFieldTheory
