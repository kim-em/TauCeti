/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjunctions and bijective Ext comparison maps for functors

For an adjunction $`\mathrm{adj} : \varphi \dashv U` between categories $`\varphi : C' \to C` and
$`U : C \to C'`, whiskering on the left produces an adjunction
{name (full := CategoryTheory.Adjunction.whiskerLeft)}`Adjunction.whiskerLeft` of $`\mathrm{adj}`
between restriction along $`U` and restriction along $`\varphi` on {name}`AddCommGrpCat`-valued
functors. Combining this with Mathlib's
{name (full := CategoryTheory.Adjunction.extEquiv)}`Adjunction.extEquiv` and
{name}`CategoryTheory.Functor.isExtComparisonBijective_of_leftAdjoint_iso`, we identify the counit
and unit {name (full := CategoryTheory.Functor.extComparison)}`extComparison` maps with
{name}`Equiv.symm` of {name (full := CategoryTheory.Adjunction.extEquiv)}`extEquiv` for
{name (full := CategoryTheory.Adjunction.whiskerLeft)}`whiskerLeft` of $`\mathrm{adj}` and
{name (full := CategoryTheory.Adjunction.extEquiv)}`extEquiv` for
{name (full := CategoryTheory.Adjunction.whiskerLeft)}`whiskerLeft` of $`\mathrm{adj}` and deduce
that both comparisons are bijective in every degree (including for {name}`ModuleCat` $`S`-valued
coefficients):

* {forward}`CategoryTheory.Adjunction.extComparison_unit_eq_whiskerLeft_extEquiv` and
  {forward}`CategoryTheory.Adjunction.extComparison_counit_eq_whiskerLeft_extEquiv_symm`
* {forward}`CategoryTheory.Adjunction.isExtComparisonBijective_counit` and
  {forward}`CategoryTheory.Adjunction.isExtComparisonBijective_unit`
* {forward}`CategoryTheory.Adjunction.bijective_extComparisonLinearMap_counit` and
  {forward}`CategoryTheory.Adjunction.bijective_extComparisonLinearMap_unit`

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC),
  [src/Lib/Cohomology/Etale/BijectiveComparisons.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/Cohomology/Etale/BijectiveComparisons.lean)
  (the source's lemma New.Variety.Comparison.isBijective_of_adj), generalized from free abelian
  functors $`\mathbb{Z}[Y']` to arbitrary functors $`N' : C' \to \mathrm{AddCommGrpCat}` and
  {name}`ModuleCat` $`S`-valued coefficients, via
  {name (full := CategoryTheory.Adjunction.whiskerLeft)}`Adjunction.whiskerLeft` and
  {name (full := CategoryTheory.Adjunction.extEquiv)}`Adjunction.extEquiv`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open CategoryTheory Abelian Functor

universe t t' w v u v' u'

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {φ : C' ⥤ C} {U : C ⥤ C'} (adj : φ ⊣ U)

/-- The unit comparison map along {lean}`φ` agrees with {name}`Adjunction.extEquiv` for
{name (full := CategoryTheory.Adjunction.whiskerLeft)}`Adjunction.whiskerLeft` of $`\mathrm{adj}`.
-/
theorem extComparison_unit_eq_whiskerLeft_extEquiv (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (y : Ext.{t} (U ⋙ N') F n) :
    extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
        ((adj.whiskerLeft (C := AddCommGrpCat.{w})).unit.app N') n y =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv y := by
  rw [extComparison_apply, Adjunction.extEquiv_apply]
  simp [Ext.comp_mk₀_id]

/-- The counit comparison map along {lean}`U` agrees with {name}`Equiv.symm` of
{name (full := CategoryTheory.Adjunction.extEquiv)}`Adjunction.extEquiv` for
{name (full := CategoryTheory.Adjunction.whiskerLeft)}`Adjunction.whiskerLeft` of $`\mathrm{adj}`.
-/
theorem extComparison_counit_eq_whiskerLeft_extEquiv_symm (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (x : Ext.{t'} N' (φ ⋙ F) n) :
    extComparison.{t', t} U ((adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app F)
        (𝟙 (U ⋙ N')) n x =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv.symm x := by
  rw [extComparison_apply, Adjunction.extEquiv_symm_apply]
  simp [Ext.mk₀_id_comp]

/-- For an adjunction {lean}`adj : φ ⊣ U`, restriction along {lean}`U` followed by the counit gives
a bijective Ext comparison
$`\operatorname{Ext}^n(N', \varphi \ggg F) \simeq \operatorname{Ext}^n(U \ggg N', F)` in every
degree. -/
theorem isExtComparisonBijective_counit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t', t} U ((adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app F)
      (𝟙 (U ⋙ N')) :=
  (isExtComparisonBijective_iff _ _ _).mpr fun n ↦ by
    have hfun : ⇑(extComparison.{t', t} U
          ((adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app F) (𝟙 (U ⋙ N')) n) =
        ⇑((adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv (X := N') (Y := F) (n := n)).symm :=
      funext (adj.extComparison_counit_eq_whiskerLeft_extEquiv_symm N' F n)
    rw [hfun]
    exact ((adj.whiskerLeft (C := AddCommGrpCat.{w})).extEquiv
      (X := N') (Y := F) (n := n)).symm.bijective

/-- For an adjunction {lean}`adj : φ ⊣ U`, restriction along {lean}`φ` followed by pulling back
along the unit gives a bijective Ext comparison
$`\operatorname{Ext}^n(U \ggg N', F) \simeq \operatorname{Ext}^n(N', \varphi \ggg F)` in every
degree.
-/
theorem isExtComparisonBijective_unit (N' : C' ⥤ AddCommGrpCat.{w})
    (F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t, t'} φ (𝟙 (φ ⋙ F))
      ((adj.whiskerLeft (C := AddCommGrpCat.{w})).unit.app N') :=
  isExtComparisonBijective_of_leftAdjoint_iso φ (adj.whiskerLeft (C := AddCommGrpCat.{w}))
    (Iso.refl (U ⋙ N')) (by simp)

/-- For an adjunction {lean}`adj : φ ⊣ U` and module-valued coefficients
{lean}`Φ : C ⥤ ModuleCat S`, the counit linear comparison map on
{name (full := TauCeti.Abelian.ExtWithAction)}`ExtWithAction` is bijective in every degree. -/
theorem bijective_extComparisonLinearMap_counit {S : Type*} [Ring S]
    (N' : C' ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extComparisonLinearMap.{t', t} (φ := U)
      ((adj.whiskerLeft (C := ModuleCat.{w} S)).counit.app Φ) (𝟙 (U ⋙ N')) n) := by
  have hβ : moduleCoeffMap ((adj.whiskerLeft (C := ModuleCat.{w} S)).counit.app Φ) =
      (adj.whiskerLeft (C := AddCommGrpCat.{w})).counit.app (moduleCoeff Φ) := by
    ext c; simp [moduleCoeffMap, moduleCoeff]
  rw [bijective_extComparisonLinearMap_iff, hβ]
  exact (adj.isExtComparisonBijective_counit N' (moduleCoeff Φ)).bijective n

/-- For an adjunction {lean}`adj : φ ⊣ U` and module-valued coefficients
{lean}`Φ : C ⥤ ModuleCat S`, the unit linear comparison map on
{name (full := TauCeti.Abelian.ExtWithAction)}`ExtWithAction` is bijective in every degree. -/
theorem bijective_extComparisonLinearMap_unit {S : Type*} [Ring S]
    (N' : C' ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extComparisonLinearMap.{t, t'} (φ := φ) (𝟙 (φ ⋙ Φ))
      ((adj.whiskerLeft (C := AddCommGrpCat.{w})).unit.app N') n) := by
  have hβ : moduleCoeffMap (𝟙 (φ ⋙ Φ)) = 𝟙 (φ ⋙ moduleCoeff Φ) := by
    ext c'; simp [moduleCoeffMap, moduleCoeff]
  rw [bijective_extComparisonLinearMap_iff, hβ]
  exact (adj.isExtComparisonBijective_unit N' (moduleCoeff Φ)).bijective n

end CategoryTheory.Adjunction
