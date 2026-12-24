/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
import Mathlib.Algebra.Category.ModuleCat.Limits
import TauCeti.CategoryTheory.Limits.Types.Products

set_option doc.verso true

/-!
# Stability of partitions under product-preserving functors and isomorphisms

Let $`C` be a category equipped with a functor $`\iota` from $`C` to {name}`CommRingCat`. A
coefficient functor $`F` from $`C` to {name}`AddCommGrpCat` has partitions
({name}`CategoryTheory.HasPartitions` for $`\iota` and $`F`) when objects of $`C` admit universal
quotients by non-trivial idempotents and $`F` turns every binary product decomposition
$`\iota(A) \simeq \iota(B_1) \times \iota(B_2)` into a binary product decomposition
$`F(A) \simeq F(B_1) \times F(B_2)`.

This file records the categorical stability properties of
{name (full := CategoryTheory.HasPartitions)}`HasPartitions`:

* {name (full := CategoryTheory.HasPartitions)}`HasPartitions` is invariant under natural
  isomorphism ({forward}`CategoryTheory.HasPartitions.of_iso`,
  {forward}`CategoryTheory.HasPartitions.iff_of_iso`).
* If a functor $`\Phi` from $`C` to $`D` composed with a binary-product-reflecting functor $`G` from
  $`D` to {name}`AddCommGrpCat` has partitions, then $`\Phi` composed with any
  binary-product-preserving functor $`U` from $`D` to {name}`AddCommGrpCat` has partitions
  ({forward}`CategoryTheory.HasPartitions.comp_of_reflects`).
* In particular, {name (full := CategoryTheory.HasPartitions)}`HasPartitions` is preserved by
  post-composition with any binary-product-preserving functor on {name}`AddCommGrpCat`
  ({forward}`CategoryTheory.HasPartitions.comp`), by universe lifting
  ({forward}`CategoryTheory.HasPartitions.ulift`), and by binary-product-preserving functors between
  categories of modules up to natural isomorphism
  ({forward}`CategoryTheory.HasPartitions.of_moduleCat_comp`,
  {forward}`CategoryTheory.HasPartitions.of_moduleCat_comp_iso`).

In $`p`-adic comparison for functor cohomology, these stability lemmas pass
{name (full := CategoryTheory.HasPartitions)}`HasPartitions` from tilts and Witt vectors through
base change, $`p`-adic completion, and natural isomorphisms to period coefficient functors.

## Main results

* {forward}`CategoryTheory.HasPartitions.of_iso`,
  {forward}`CategoryTheory.HasPartitions.iff_of_iso`: invariance of
  {name (full := CategoryTheory.HasPartitions)}`HasPartitions` under natural isomorphism.
* {forward}`CategoryTheory.HasPartitions.comp_of_reflects`: stability of
  {name (full := CategoryTheory.HasPartitions)}`HasPartitions` when passing from a
  binary-product-reflecting functor $`G` from $`D` to {name}`AddCommGrpCat` to a
  binary-product-preserving functor $`U` from $`D` to {name}`AddCommGrpCat`.
* {forward}`CategoryTheory.HasPartitions.comp`, {forward}`CategoryTheory.HasPartitions.ulift`:
  stability of {name (full := CategoryTheory.HasPartitions)}`HasPartitions` under
  binary-product-preserving functors on {name}`AddCommGrpCat` and under
  {name}`AddCommGrpCat.uliftFunctor`.
* {forward}`CategoryTheory.HasPartitions.of_moduleCat_comp`,
  {forward}`CategoryTheory.HasPartitions.of_moduleCat_comp_iso`: stability of
  {name (full := CategoryTheory.HasPartitions)}`HasPartitions` for module-valued coefficient
  functors under binary-product-preserving functors and natural isomorphisms.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file
  [src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean][PeriodCoefficients], section
  TiltProducts ([`Function.Bijective.map_prod`][PeriodCoefficients-67],
  [`New.Variety.hasPartitions_periodAlg`][PeriodCoefficients-144]); Apache 2.0, Copyright 2026
  Anthropic, PBC.

[PeriodCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
[PeriodCoefficients-67]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean#L67
[PeriodCoefficients-144]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean#L144
-/

public section

open CategoryTheory Limits

universe u v u₁ v₁ u₂ v₂ w w'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{u₁}}

/-- {name}`HasPartitions` is preserved by natural isomorphisms of coefficient functors. -/
theorem HasPartitions.of_iso {F G : C ⥤ AddCommGrpCat.{w}} (hF : HasPartitions ι F)
    (e : F ≅ G) : HasPartitions ι G where
  exists_quotient := hF.exists_quotient
  bijective_prod {A B₁ B₂} π₁ π₂ hπ := by
    have h₁ : Function.Bijective fun x : F.obj A ↦ (F.map π₁ x, F.map π₂ x) :=
      hF.bijective_prod π₁ π₂ hπ
    have h_nat {B : C} (π : A ⟶ B) (x : G.obj A) :
        e.hom.app B (F.map π (e.inv.app A x)) = G.map π x := by
      simp
    have h_eq : (fun x : G.obj A ↦ (G.map π₁ x, G.map π₂ x)) =
        Prod.map (e.hom.app B₁) (e.hom.app B₂) ∘ (fun x ↦ (F.map π₁ x, F.map π₂ x)) ∘
          (e.inv.app A) :=
      funext fun x ↦ Prod.ext (h_nat π₁ x).symm (h_nat π₂ x).symm
    rw [h_eq]
    exact (((e.app B₁).addCommGroupIsoToAddEquiv.bijective.prodMap
      (e.app B₂).addCommGroupIsoToAddEquiv.bijective).comp h₁).comp
      (e.app A).addCommGroupIsoToAddEquiv.symm.bijective

/-- Naturally isomorphic coefficient functors have partitions simultaneously. -/
theorem HasPartitions.iff_of_iso {F G : C ⥤ AddCommGrpCat.{w}} (e : F ≅ G) :
    HasPartitions ι F ↔ HasPartitions ι G :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- If {lean}`Φ : C ⥤ D` composed with a binary-product-reflecting functor
{lean}`G : D ⥤ AddCommGrpCat` has partitions, then {lean}`Φ` composed with any
binary-product-preserving functor {lean}`U : D ⥤ AddCommGrpCat` also has partitions. -/
theorem HasPartitions.comp_of_reflects {D : Type u₂} [Category.{v₂} D] {Φ : C ⥤ D}
    {G : D ⥤ AddCommGrpCat.{w}} [ReflectsLimitsOfShape (Discrete WalkingPair) G]
    (hΦ : HasPartitions ι (Φ ⋙ G))
    (U : D ⥤ AddCommGrpCat.{w'}) [PreservesLimitsOfShape (Discrete WalkingPair) U] :
    HasPartitions ι (Φ ⋙ U) where
  exists_quotient := hΦ.exists_quotient
  bijective_prod π₁ π₂ hπ := by
    have hG : Function.Bijective fun x : (G ⋙ forget AddCommGrpCat.{w}).obj (Φ.obj _) ↦
        ((G ⋙ forget AddCommGrpCat.{w}).map (Φ.map π₁) x,
          (G ⋙ forget AddCommGrpCat.{w}).map (Φ.map π₂) x) := by
      simpa only [Functor.comp_obj, forget_obj, Functor.comp_map,
        ConcreteCategory.forget_map_eq_ofHom, TypeCat.ofHom_apply] using
        hΦ.bijective_prod π₁ π₂ hπ
    simpa only [Functor.comp_obj, forget_obj, Functor.comp_map,
      ConcreteCategory.forget_map_eq_ofHom, TypeCat.ofHom_apply] using
      (U ⋙ forget AddCommGrpCat.{w'}).bijective_pi_prod_map_of_bijective
        (F := G ⋙ forget AddCommGrpCat.{w}) hG

/-- Post-composing a coefficient functor with partitions by a binary-product-preserving functor
{lean}`AddCommGrpCat ⥤ AddCommGrpCat` yields a coefficient functor with partitions. -/
theorem HasPartitions.comp {F : C ⥤ AddCommGrpCat.{w}} (hF : HasPartitions ι F)
    (U : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w'})
    [PreservesLimitsOfShape (Discrete WalkingPair) U] :
    HasPartitions ι (F ⋙ U) :=
  (hF.of_iso (Functor.rightUnitor F).symm).comp_of_reflects U

/-- Universe lifting preserves {name}`HasPartitions`. -/
theorem HasPartitions.ulift {F : C ⥤ AddCommGrpCat.{w}} (hF : HasPartitions ι F) :
    HasPartitions ι (F ⋙ AddCommGrpCat.uliftFunctor.{w', w}) :=
  hF.comp AddCommGrpCat.uliftFunctor.{w', w}

/-- Post-composing a module-valued coefficient functor with partitions by a functor
{lean}`ModuleCat S ⥤ ModuleCat T` that preserves binary products preserves {name}`HasPartitions`. -/
theorem HasPartitions.of_moduleCat_comp {S : Type u₂} [Ring S] {T : Type v₂} [Ring T]
    {Φ : C ⥤ ModuleCat.{v₁} S}
    (hΦ : HasPartitions ι (Φ ⋙ forget₂ (ModuleCat.{v₁} S) AddCommGrpCat.{v₁}))
    (U : ModuleCat.{v₁} S ⥤ ModuleCat.{w} T)
    [PreservesLimitsOfShape (Discrete WalkingPair) U] :
    HasPartitions ι (Φ ⋙ U ⋙ forget₂ (ModuleCat.{w} T) AddCommGrpCat.{w}) :=
  hΦ.comp_of_reflects (U ⋙ forget₂ (ModuleCat.{w} T) AddCommGrpCat.{w})

/-- If {lean}`Φ` has partitions, {lean}`U : ModuleCat S ⥤ ModuleCat T` preserves binary products,
and {lean}`Φ ⋙ U ≅ Ψ`, then {lean}`Ψ` has partitions as an abelian-group-valued coefficient functor.
-/
theorem HasPartitions.of_moduleCat_comp_iso {S : Type u₂} [Ring S] {T : Type v₂} [Ring T]
    {Φ : C ⥤ ModuleCat.{v₁} S} {Ψ : C ⥤ ModuleCat.{w} T}
    (hΦ : HasPartitions ι (Φ ⋙ forget₂ (ModuleCat.{v₁} S) AddCommGrpCat.{v₁}))
    (U : ModuleCat.{v₁} S ⥤ ModuleCat.{w} T)
    [PreservesLimitsOfShape (Discrete WalkingPair) U]
    (e : Φ ⋙ U ≅ Ψ) :
    HasPartitions ι (Ψ ⋙ forget₂ (ModuleCat.{w} T) AddCommGrpCat.{w}) :=
  (hΦ.of_moduleCat_comp U).of_iso ((Functor.associator Φ U _).symm ≪≫ Functor.isoWhiskerRight e _)

end CategoryTheory
