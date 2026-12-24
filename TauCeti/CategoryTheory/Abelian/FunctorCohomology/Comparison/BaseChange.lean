/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ScalarUnitIso
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Base-change transport for $`\operatorname{Ext}` comparison maps

This file proves base-change transport principles for
{name (full := CategoryTheory.Functor.IsExtComparisonBijective)}`IsExtComparisonBijective` used in
passing from mod-$`p`/almost coefficients to completed period coefficients:

* {forward}`CategoryTheory.Functor.extComparisonLinearMap_comp_extBaseChange` and
  {forward}`CategoryTheory.Functor.IsExtComparisonBijective.tensorLeft`:
  {name (full := CategoryTheory.Functor.extComparisonLinearMap)}`extComparisonLinearMap` commutes
  with {name (full := CategoryTheory.Functor.extBaseChange)}`extBaseChange`, so comparison
  bijectivity passes to $`M \otimes_{S} -` whenever $`\operatorname{extBaseChange}(M)` is bijective
  on source and target.
* {forward}`CategoryTheory.Functor.IsExtComparisonBijective.tensorLeft_of_comp_eq_smul_id`:
  combining base change with {name}`ModuleCat.tensorLeftIsoOfCompEqSmul`, if
  $`u : P \longrightarrow B` admits componentwise maps $`v(b)` composing with the component
  {name}`CategoryTheory.NatTrans.app` of $`u` at $`b` to $`\tau \cdot 𝟙` in both orders,
  $`\operatorname{algebraMap}(S, K, \tau)` is a unit, and $`\operatorname{extBaseChange}(K)` is
  bijective on source and target for $`P \ggg Q`, then $`\operatorname{Ext}` comparison bijectivity
  transports from $`P \ggg Q` to $`B \ggg Q \ggg (K \otimes_{S} -)`.

## References

* grh-lean (https://github.com/lsernau/grh-lean at commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean (the source's theorem transporting
  coefficient comparison bijectivity from almost coefficients to the period algebra).
-/

public section

open CategoryTheory MonoidalCategory TensorProduct
open TauCeti.Abelian

namespace CategoryTheory.Functor

universe t t' u u' v v' w uD vD

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}} {φ : C' ⥤ C}

/-- {name}`extComparisonLinearMap` commutes with the base-change map {name}`extBaseChange`. -/
theorem extComparisonLinearMap_comp_extBaseChange
    {S : Type w} [CommRing S] (M : Type w) [AddCommGroup M] [Module S M]
    {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N) (n : ℕ) :
    (extComparisonLinearMap.{t, t'}
        ((Functor.associator φ Φ (MonoidalCategory.tensorLeft (ModuleCat.of S M))).inv ≫
          whiskerRight β (MonoidalCategory.tensorLeft (ModuleCat.of S M))) α n).comp
        (extBaseChange.{t} M N Φ n) =
      (extBaseChange.{t'} M N' Φ' n).comp
        (LinearMap.lTensor M (extComparisonLinearMap.{t, t'} β α n)) := by
  refine TensorProduct.ext' fun m x ↦ (ExtWithAction.toExt _).injective ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, extComparisonLinearMap_apply,
    extBaseChange_tmul]
  exact extComparison_comp_mk₀ φ (whiskerLeft_tensorLeftMk_comp_moduleCoeffMap m β) α
    (ExtWithAction.toExt _ x)

/-- If the $`\operatorname{Ext}` comparison map for {lean}`β` is bijective and
$`\operatorname{extBaseChange}(M)` is bijective on source and target, then the $`\operatorname{Ext}`
comparison map for $`M \otimes_{S} \beta` is bijective. -/
theorem IsExtComparisonBijective.tensorLeft
    {S : Type w} [CommRing S] (M : Type w) [AddCommGroup M] [Module S M]
    {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {β : φ ⋙ Φ ⟶ Φ'} {α : N' ⟶ φ ⋙ N}
    (hβ : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap β) α)
    (hN : ∀ n, Function.Bijective (extBaseChange.{t} M N Φ n))
    (hN' : ∀ n, Function.Bijective (extBaseChange.{t'} M N' Φ' n)) :
    IsExtComparisonBijective.{t, t'} φ
      (moduleCoeffMap
        ((Functor.associator φ Φ (MonoidalCategory.tensorLeft (ModuleCat.of S M))).inv ≫
          whiskerRight β (MonoidalCategory.tensorLeft (ModuleCat.of S M)))) α := by
  rw [isExtComparisonBijective_moduleCoeffMap_iff] at hβ ⊢
  intro n
  have hten : Function.Bijective (LinearMap.lTensor M (extComparisonLinearMap.{t, t'} β α n)) :=
    ((LinearEquiv.ofBijective _ (hβ n)).lTensor M).bijective
  have heq := congrArg DFunLike.coe (extComparisonLinearMap_comp_extBaseChange.{t, t'} M β α n)
  simp only [LinearMap.coe_comp] at heq
  exact ((hN n).of_comp_iff _).mp (heq.symm ▸ (hN' n).comp hten)

/-- Combining base change and scalar-unit inversion: if $`\operatorname{Ext}` comparison is
bijective for {lean}`P ⋙ Q`, $`\operatorname{extBaseChange}(K)` is bijective on source and target
for {lean}`P ⋙ Q`, and $`u : P \longrightarrow B` has componentwise inverses up to {lean}`τ` with
{lean}`algebraMap S K τ` a unit, then $`\operatorname{Ext}` comparison is bijective for
{lean}`B ⋙ Q ⋙ tensorLeft (ModuleCat.of S K)`. -/
theorem IsExtComparisonBijective.tensorLeft_of_comp_eq_smul_id
    {D : Type uD} [Category.{vD} D] {S K : Type w} [CommRing S] [Ring K] [Algebra S K]
    {τ : S} (hτ : IsUnit (algebraMap S K τ))
    (Q : ModuleCat.{w} S ⥤ ModuleCat.{w} S) [Q.Linear S]
    {P B : D ⥤ ModuleCat.{w} S} (u : P ⟶ B) (v : ∀ b : D, B.obj b ⟶ P.obj b)
    (huv : ∀ b : D, u.app b ≫ v b = τ • 𝟙 (P.obj b))
    (hvu : ∀ b : D, v b ≫ u.app b = τ • 𝟙 (B.obj b))
    {ψ : C ⥤ D} {ψ' : C' ⥤ D} {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N}
    (hβ : IsExtComparisonBijective.{t, t'} φ
      (moduleCoeffMap ((Functor.associator φ ψ (P ⋙ Q)).inv ≫ whiskerRight β (P ⋙ Q))) α)
    (hN : ∀ n, Function.Bijective (extBaseChange.{t} K N (ψ ⋙ P ⋙ Q) n))
    (hN' : ∀ n, Function.Bijective (extBaseChange.{t'} K N' (ψ' ⋙ P ⋙ Q) n)) :
    IsExtComparisonBijective.{t, t'} φ
      (moduleCoeffMap
        ((Functor.associator φ ψ
            (B ⋙ Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K))).inv ≫
          whiskerRight β (B ⋙ Q ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K))))
      α := by
  let U := ModuleCat.tensorLeftIsoOfCompEqSmul hτ Q u v huv hvu
  refine (isExtComparisonBijective_iff_of_coeff_iso
    (isoWhiskerRight (ψ.isoWhiskerLeft U) (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))
    (isoWhiskerRight (ψ'.isoWhiskerLeft U) (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))
    ?_).mp (hβ.tensorLeft K hN hN')
  ext A x
  simp only [NatTrans.comp_app, whiskerLeft_app, isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    whiskerRight_app, Functor.associator_inv_app, Category.id_comp, ← Functor.map_comp]
  exact congrArg (fun f ↦ (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).map f x)
    (U.hom.naturality (β.app A))

end CategoryTheory.Functor
