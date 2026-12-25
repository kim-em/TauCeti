/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.DecompositionRestrict
public import TauCeti.NumberTheory.ClassFieldTheory.ClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.AbsoluteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Artin map of a class formation on the units of a field

Let $`F` be a class formation on the formation $`\operatorname{unitsFormation}(K)` of $`(K^s)^x`
over the absolute Galois group $`G_K = \operatorname{Gal}(K^s/K)` of a field $`K`. Its ground level
is $`K^x`, and its absolute Artin map
{name (full := TauCeti.ClassFieldTheory.ClassFormation.absoluteArtinMap)}`ClassFormation.absoluteArtinMap`
lands in $`\operatorname{Gal}(K^s/K)^{ab}`. Reading it through these identifications gives the
*Artin map of $`F` on $`K^x`*

```
F.fieldArtinMap : Kˣ →* G_K^ab,
```

into {name}`Field.absoluteGaloisGroupAbelianization` of $`K`, the topological abelianization of
Mathlib's absolute Galois group $`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)`. The
comparison between the two closures is {name}`TauCeti.absoluteGaloisGroupRestrictEquiv`, restriction
to the separable closure.

This is the common construction behind the nonarchimedean local Artin map
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap")}`TauCeti.ClassFieldTheory.artinMap`
and the archimedean Artin maps
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ArtinMap")}`TauCeti.ClassFieldTheory.infiniteArtinAt`;
it uses no property of $`K` or of $`F`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.ClassFormation.fieldArtinMap`: the Artin map (a monoid
  homomorphism $`K^x \to G_K^{ab}`) of a class formation on $`\operatorname{unitsFormation}(K)`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.ClassFormation.fieldArtinMap_apply`:
  {forward}`TauCeti.ClassFieldTheory.ClassFormation.fieldArtinMap` of $`F` is the absolute Artin map
  of $`F`, read on $`K^x` and in $`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)^{ab}`.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.absoluteArtinMap_eq_of_mk_eq_fieldArtinMap`: a
  representative of $`\operatorname{fieldArtinMap}_F(x)` restricts to a representative of the
  absolute Artin symbol of $`x`.
* {forward}`TauCeti.ClassFieldTheory.decompositionRestrict_ofMul` compares
  {forward_lean (ns := TauCeti.ClassFieldTheory.ClassFormation)}`decompositionRestrict` with
  {name (full := TauCeti.ClassFieldTheory.NormalLayer.abelianizationRestrict)}`NormalLayer.abelianizationRestrict`
  and {name (full := TauCeti.ClassFieldTheory.layerGalEquiv)}`layerGalEquiv`.
* {forward}`TauCeti.ClassFieldTheory.eq_of_forall_decompositionRestrict_eq`: the finite abelian
  layers separate the points of $`G_F^{ab}`.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

namespace ClassFormation

variable {K : Type} [Field K] (F : ClassFormation (unitsFormation K))

/-- The *Artin map (a monoid homomorphism $`K^x \to G_K^{ab}`) of a class formation {lean}`F` on
{lean}`unitsFormation K`*: the absolute Artin map of {lean}`F` ({forward}`fieldArtinMap_apply`),
read on $`K^x` through the identification of the ground level, and in the topological abelianization
of Mathlib's absolute Galois group {lean}`Gal(AlgebraicClosure K/K)`. -/
def fieldArtinMap : Kˣ →* Field.absoluteGaloisGroupAbelianization K :=
  (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr.toMonoidHom.comp
    (MonoidHom.toAdditive.symm
      (F.absoluteArtinMap.comp
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)).toAddMonoidHom))

/-- *{lean}`F.fieldArtinMap` is the absolute Artin map of {lean}`F`*: the absolute Artin symbol of
$`x \in K^x`, regarded as an element of the ground level $`((K^s)^x)^{G_K}`, carried from
$`\operatorname{Gal}(K^s/K)^{ab}` to
$`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)^{ab}`. -/
theorem fieldArtinMap_apply (x : Kˣ) :
    F.fieldArtinMap x = (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
      (F.absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x))).toMul := by
  rw [fieldArtinMap, MonoidHom.comp_apply, MonoidHom.toAdditive_symm_apply_apply]
  simp only [ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp, AddMonoidHom.coe_ofClass,
    Function.comp_apply, MonoidHom.coe_ofClass, ContinuousMulEquiv.coe_toMulEquiv]

/-- If $`\sigma \in \operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)` represents
{lean}`F.fieldArtinMap x`, then the absolute Artin symbol of {lean}`x` for {lean}`F` is the class of
the restriction of {lean}`σ` to the separable closure. -/
theorem absoluteArtinMap_eq_of_mk_eq_fieldArtinMap (x : Kˣ) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = F.fieldArtinMap x) :
    F.absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
          (fixedField_toSubgroup_top_eq_fieldRange K)
          (Additive.ofMul x)) =
      Additive.ofMul ((absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) := by
  rw [← ContinuousMulEquiv.topologicalAbelianizationCongr_mk, hσ, fieldArtinMap_apply,
    ← ContinuousMulEquiv.topologicalAbelianizationCongr_symm,
    ContinuousMulEquiv.apply_symm_apply, ofMul_toMul]

end ClassFormation

section Finite

variable {F : Type} {E : Type*} [Field F] [Field E] [Algebra F E]
  [FiniteDimensional F E] [IsGalois F E]

/-- The additive form of {name}`decompositionRestrict` for a finite Galois extension is the
restriction of its normal layer, transported along the separable-closure and layer Galois
equivalences. -/
theorem decompositionRestrict_ofMul (ι : E →ₐ[F] SeparableClosure F)
    (x : Field.absoluteGaloisGroupAbelianization F) :
    MonoidHom.toAdditive (decompositionRestrict F F E) (.ofMul x) =
      MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr
        (NormalLayer.abelianizationRestrict (fixingOpenNormalSubgroup F E)
          (.ofMul ((absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr x))) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg : absoluteGaloisGroupRestrictEquiv F g ∈
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup F E)).ground := by simp
  rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk,
    NormalLayer.abelianizationRestrict_mk _ ⟨_, hg⟩]
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    decompositionRestrict_mk_eq_restrictNormalHom_separableClosure ι,
    MulEquiv.toAdditive_apply_apply, Group.abelianizationCongr_of, layerGalEquiv_mk]

end Finite

/-- *The finite abelian layers separate the points of $`G_F^{ab}`.* Two elements of the
abelianized absolute Galois group of a field {lean}`F` are equal if their restrictions to the
abelianized Galois group of every finite abelian extension of {lean}`F` agree. -/
theorem eq_of_forall_decompositionRestrict_eq {F : Type} [Field F]
    {a b : Field.absoluteGaloisGroupAbelianization F}
    (h : ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [IsAbelianGalois F L],
      decompositionRestrict F F L a = decompositionRestrict F F L b) :
    a = b := by
  apply (absoluteGaloisGroupRestrictEquiv F).topologicalAbelianizationCongr.injective
  refine Additive.ofMul.injective
    (NormalLayer.eq_of_forall_isAbelianClassFieldLayer_abelianizationRestrict_eq fun V hV ↦ ?_)
  let ι := (classField F V).val
  let _ : IsAbelianGalois F (classField F V) := isAbelianGalois_classField_iff.mpr hV
  rw [← fixingOpenNormalSubgroup_classField V]
  apply (MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr).injective
  rw [← decompositionRestrict_ofMul ι, ← decompositionRestrict_ofMul ι]
  exact congrArg Additive.ofMul (h (classField F V))

end TauCeti.ClassFieldTheory
