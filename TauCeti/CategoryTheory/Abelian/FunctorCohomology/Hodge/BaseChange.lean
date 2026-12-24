/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.RestrictScalars
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change for Hodge cohomology

Given a homomorphism of commutative rings $`f` from $`E` to $`k` and a functor $`N` from
{name}`CommAlgCat` $`E` to {name}`AddCommGrpCat`, restriction of scalars along $`f` induces an
$`f`-semilinear base-change map
$`\operatorname{hodgeCohomologyBaseChange}(N, f, q) : H^q_{\mathrm{Hdg}}(N) \to
H^q_{\mathrm{Hdg}}(N \circ \operatorname{restrictScalars}(f))`. It is
compatible with pullbacks
({forward (full := CategoryTheory.NatTrans.hodgeCohomologyBaseChange_hodgeCohomologyPullback)}`NatTrans.hodgeCohomologyBaseChange_hodgeCohomologyPullback`),
intertwines scaling by $`c : E` with scaling by $`f(c) : k`
({forward (full := CategoryTheory.Functor.hodgeCohomologyBaseChange_hodgeCohomologyScale)}`Functor.hodgeCohomologyBaseChange_hodgeCohomologyScale`),
and satisfies identity and composition laws
({forward (full := CategoryTheory.Functor.hodgeCohomologyBaseChange_id)}`Functor.hodgeCohomologyBaseChange_id`,
{forward (full := CategoryTheory.Functor.hodgeCohomologyBaseChange_comp)}`Functor.hodgeCohomologyBaseChange_comp`).

## Main definitions and results

* {forward}`CategoryTheory.Functor.hodgeCohomologyBaseChange`: $`f`-semilinear base-change map on
  {name (full := CategoryTheory.Functor.HodgeCohomology)}`HodgeCohomology`, with {attr}`@[simp]`
  characterizing lemmas
  {forward (full := CategoryTheory.Functor.toExt_hodgeCohomologyBaseChange)}`toExt_hodgeCohomologyBaseChange`
  and
  {forward (full := CategoryTheory.Functor.hodgeCohomologyBaseChange_toExt_symm)}`hodgeCohomologyBaseChange_toExt_symm`.
* {forward}`CategoryTheory.NatTrans.hodgeCohomologyBaseChange_hodgeCohomologyPullback`:
  {attr}`@[simp]` compatibility of base change with
  {name (full := CategoryTheory.NatTrans.hodgeCohomologyPullback)}`NatTrans.hodgeCohomologyPullback`.
* {forward}`CategoryTheory.Functor.hodgeCohomologyBaseChange_hodgeCohomologyScale`: {attr}`@[simp]`
  compatibility of base change with
  {name (full := CategoryTheory.Functor.hodgeCohomologyScale)}`Functor.hodgeCohomologyScale`.
* {forward}`CategoryTheory.Functor.hodgeCohomologyBaseChange_id` and
  {forward}`CategoryTheory.Functor.hodgeCohomologyBaseChange_comp`: identity and composition laws
  for base change.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/Cohomology/Hodge/Site.lean][Site] (the source's Hodge base-change map, its
compatibility lemma with maps), generalized from an $`E`-algebra $`k` in universe $`0` to an
arbitrary ring homomorphism $`f` from $`E` to $`k` in any universe and upgraded to an
$`f`-semilinear map.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Site]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/Site.lean
-/

public section

open CategoryTheory Abelian TauCeti.Abelian TauCeti.CommAlgCat

universe t t' t'' u

namespace CategoryTheory

variable {E k : Type u} [CommRing E] [CommRing k]
variable [HasExt.{t} (HodgePair.{u} E ⥤ AddCommGrpCat.{u})]
variable [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

namespace Functor

/-- Base change on Hodge cohomology along a ring homomorphism {lean}`f : E →+* k`: an
{lean}`f`-semilinear map
$`H^q_{\mathrm{Hdg}}(N) \to H^q_{\mathrm{Hdg}}(N \circ \operatorname{CommAlgCat.restrictScalars}(f))`. -/
noncomputable def hodgeCohomologyBaseChange
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (q : ℕ) :
    N.HodgeCohomology.{t} q →ₛₗ[f]
      (_root_.CommAlgCat.restrictScalars f ⋙ N).HodgeCohomology.{t'} q :=
  f.extComparisonSemilinearMap (φ := f.hodgePairRestrictScalars)
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
    f.whiskerLeft_hodgePairRestrictScalars_exteriorAction
    (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) q

/-- Underlying {name}`Ext` formula for {name}`hodgeCohomologyBaseChange`. -/
@[simp]
theorem toExt_hodgeCohomologyBaseChange
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (N.hodgeCohomologyBaseChange.{t, t'} f q x) =
      extComparison f.hodgePairRestrictScalars
        f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
        (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) q
        (ExtWithAction.toExt _ x) :=
  f.toExt_extComparisonSemilinearMap f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
    f.whiskerLeft_hodgePairRestrictScalars_exteriorAction
    (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) q x

/-- Evaluation of {name}`hodgeCohomologyBaseChange` on a class built with
the inverse ({name}`Equiv.symm`) of {name}`ExtWithAction.toExt`. -/
@[simp]
theorem hodgeCohomologyBaseChange_toExt_symm
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (q : ℕ)
    (y : Ext.{t} (HodgePair.sqZeroExt ⋙ N) (HodgePair.exteriorAddCommGrp (k := E)) q) :
    N.hodgeCohomologyBaseChange.{t, t'} f q ((ExtWithAction.toExt _).symm y) =
      (ExtWithAction.toExt _).symm
        (extComparison f.hodgePairRestrictScalars
          f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
          (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) q y) :=
  f.extComparisonSemilinearMap_toExt_symm (φ := f.hodgePairRestrictScalars)
    (N := HodgePair.sqZeroExt ⋙ N)
    (N' := HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f ⋙ N)
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
    f.whiskerLeft_hodgePairRestrictScalars_exteriorAction
    (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N) q y

/-- Base change intertwines scaling by $`c : E` with scaling by {lean}`f c : k`. -/
@[simp]
theorem hodgeCohomologyBaseChange_hodgeCohomologyScale
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (c : E) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    N.hodgeCohomologyBaseChange.{t, t'} f q (N.hodgeCohomologyScale c q x) =
      (_root_.CommAlgCat.restrictScalars f ⋙ N).hodgeCohomologyScale (f c) q
        (N.hodgeCohomologyBaseChange.{t, t'} f q x) := by
  let a' : (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f ⋙ N) ⟶
      (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f ⋙ N) :=
    whiskerRight (HodgePair.scaleEnd (f c))
      (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f ⋙ N)
  let γ : (HodgePair.sqZeroExt ⋙ N) ⟶ (HodgePair.sqZeroExt ⋙ N) :=
    whiskerRight (HodgePair.scaleEnd c) (HodgePair.sqZeroExt ⋙ N)
  have hsq :
      whiskerRight (HodgePair.scaleEnd (f c))
          (HodgePair.sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f) ≫
        f.hodgePairRestrictScalarsSqZeroExtIso.inv =
      f.hodgePairRestrictScalarsSqZeroExtIso.inv ≫
        f.hodgePairRestrictScalars.whiskerLeft
          (whiskerRight (HodgePair.scaleEnd c) HodgePair.sqZeroExt) :=
    (Functor.whiskerLeft_comp_whiskerRight
      (HodgePair.scaleEnd (f c)) f.hodgePairRestrictScalarsSqZeroExtIso.inv).symm.trans <|
      congrArg (f.hodgePairRestrictScalarsSqZeroExtIso.inv ≫ ·)
        (congrArg (fun τ ↦ whiskerRight τ HodgePair.sqZeroExt)
          (f.whiskerRight_scaleEnd_hodgePairRestrictScalars c))
  have hnat : a' ≫ whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N =
      whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N ≫
        f.hodgePairRestrictScalars.whiskerLeft γ := by
    have h := congrArg (fun τ ↦ whiskerRight τ N) hsq
    simp only [Functor.whiskerRight_comp] at h
    exact h
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_hodgeCohomologyBaseChange, toExt_hodgeCohomologyScale]
  rw [toExt_hodgeCohomologyBaseChange]
  exact (mk₀_comp_extComparison f.hodgePairRestrictScalars
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom
    (a' := a') (γ := γ) hnat (ExtWithAction.toExt _ x)).symm

/-- Base change along the identity ring homomorphism agrees with pullback along
{name}`RingHom.commAlgCatRestrictScalarsId`. -/
@[simp]
theorem hodgeCohomologyBaseChange_id
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    N.hodgeCohomologyBaseChange.{t, t} (RingHom.id E) q x =
      NatTrans.hodgeCohomologyPullback
        (whiskerRight ((RingHom.id E).commAlgCatRestrictScalarsId.{u} rfl).hom N) q x := by
  have hα :
      whiskerRight (RingHom.id E).hodgePairRestrictScalarsSqZeroExtIso.inv N ≫
        whiskerRight ((RingHom.id E).hodgePairRestrictScalarsId rfl).hom
          (HodgePair.sqZeroExt ⋙ N) =
      HodgePair.sqZeroExt.whiskerLeft
        (whiskerRight ((RingHom.id E).commAlgCatRestrictScalarsId.{u} rfl).hom N) := by
    have h := congrArg (fun τ ↦ whiskerRight τ N)
      ((RingHom.id E).hodgePairRestrictScalarsSqZeroExtIso_inv_comp_hodgePairRestrictScalarsId rfl)
    simp only [Functor.whiskerRight_comp] at h
    exact h
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_hodgeCohomologyBaseChange, NatTrans.toExt_hodgeCohomologyPullback]
  rw [← (RingHom.id E).whiskerRight_hodgePairRestrictScalarsId_exteriorAddCommGrp rfl,
    NatTrans.extComparison_whiskerRight, extComparison_id_apply, hα]
  exact congrArg (fun e ↦ (Ext.mk₀ _).comp e (zero_add q))
    (Ext.comp_mk₀_id (ExtWithAction.toExt _ x))

/-- Base change along {lean}`g.comp f` agrees with successive base changes along {lean}`f` and
{lean}`g`, up to pullback along {lean}`f.commAlgCatRestrictScalarsComp g`. -/
theorem hodgeCohomologyBaseChange_comp {L : Type u} [CommRing L]
    [HasExt.{t''} (HodgePair.{u} L ⥤ AddCommGrpCat.{u})]
    (N : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}) (f : E →+* k) (g : k →+* L) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    (_root_.CommAlgCat.restrictScalars f ⋙ N).hodgeCohomologyBaseChange.{t', t''} g q
        (N.hodgeCohomologyBaseChange.{t, t'} f q x) =
      NatTrans.hodgeCohomologyPullback
        (whiskerRight (f.commAlgCatRestrictScalarsComp.{u} g (g.comp f) rfl).inv N) q
        (N.hodgeCohomologyBaseChange.{t, t''} (g.comp f) q x) := by
  have hα :
      (whiskerRight g.hodgePairRestrictScalarsSqZeroExtIso.inv
          (_root_.CommAlgCat.restrictScalars f ⋙ N) ≫
        g.hodgePairRestrictScalars.whiskerLeft
          (whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv N)) ≫
        whiskerRight (f.hodgePairRestrictScalarsComp g (g.comp f) rfl).inv
          (HodgePair.sqZeroExt ⋙ N) =
      HodgePair.sqZeroExt.whiskerLeft
          (whiskerRight (f.commAlgCatRestrictScalarsComp.{u} g (g.comp f) rfl).inv N) ≫
        whiskerRight (g.comp f).hodgePairRestrictScalarsSqZeroExtIso.inv N := by
    have h := congrArg (fun τ ↦ whiskerRight τ N)
      (f.hodgePairRestrictScalarsSqZeroExtIso_inv_comp_hodgePairRestrictScalarsComp
        g (g.comp f) rfl)
    simp only [Functor.whiskerRight_comp] at h
    exact h
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_hodgeCohomologyBaseChange, NatTrans.toExt_hodgeCohomologyPullback]
  rw [extComparison_extComparison,
    ← f.whiskerRight_hodgePairRestrictScalarsComp_exteriorAddCommGrp g (g.comp f) rfl,
    extComparison_whiskerRight_comp, hα, ← mk₀_comp_extComparison_comp]

end Functor

namespace NatTrans

/-- Base change commutes with pullback along a natural transformation
$`\alpha : N' \longrightarrow N`. -/
@[simp]
theorem hodgeCohomologyBaseChange_hodgeCohomologyPullback
    {N N' : _root_.CommAlgCat.{u} E ⥤ AddCommGrpCat.{u}} (α : N' ⟶ N) (f : E →+* k) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    N'.hodgeCohomologyBaseChange.{t, t'} f q (NatTrans.hodgeCohomologyPullback α q x) =
      NatTrans.hodgeCohomologyPullback
        (Functor.whiskerLeft (_root_.CommAlgCat.restrictScalars f) α) q
        (N.hodgeCohomologyBaseChange.{t, t'} f q x) := by
  apply (ExtWithAction.toExt _).injective
  simp only [Functor.toExt_hodgeCohomologyBaseChange, toExt_hodgeCohomologyPullback]
  refine (Functor.mk₀_comp_extComparison f.hodgePairRestrictScalars
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom ?_ (ExtWithAction.toExt _ x)).symm
  exact Functor.whiskerLeft_comp_whiskerRight
    f.hodgePairRestrictScalarsSqZeroExtIso.inv α

end NatTrans

end CategoryTheory
