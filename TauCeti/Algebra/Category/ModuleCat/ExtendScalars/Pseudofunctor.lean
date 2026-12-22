/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import scripts.DocRoles

set_option doc.verso true

/-!
# The module pseudofunctor with values in adjunctions

Mathlib's {name}`CommRingCat.moduleCatExtendScalarsPseudofunctor` sends a commutative ring $`R` to
{name}`ModuleCat` over $`R` and a ring map $`f : R \longrightarrow S` to extension of scalars
$`S \otimes_R -`. Each extension of scalars has restriction of scalars as a right adjoint
({name}`ModuleCat.extendRestrictScalarsAdj`), and the unit and composition isomorphisms of extension
of scalars are by definition the conjugates of the inverses of those of restriction of scalars. This
file packages these adjunctions into a pseudofunctor
{forward}`TauCeti.CommRingCat.moduleCatAdjPseudofunctor` from
{lean}`CategoryTheory.LocallyDiscrete CommRingCat` to
{lean}`CategoryTheory.Bicategory.Adj CategoryTheory.Cat`, whose left adjoints, identity and
composition isomorphisms are those of {name}`CommRingCat.moduleCatExtendScalarsPseudofunctor`, and
whose right components are the inverses of {name}`ModuleCat.restrictScalarsId` and
{name}`ModuleCat.restrictScalarsComp`. Pseudofunctors into
{lean}`CategoryTheory.Bicategory.Adj CategoryTheory.Cat` are the input of the comparison between
descent data and coalgebras.

## Main declarations

* {forward}`TauCeti.CommRingCat.moduleCatAdjPseudofunctor`: the pseudofunctor sending
  $`f : R \longrightarrow S` to the adjunction
  $`\operatorname{extendScalars}(f) \dashv \operatorname{restrictScalars}(f)`.
-/

public section

universe u

open CategoryTheory ModuleCat Bicategory

namespace TauCeti.CommRingCat

/-- The pseudofunctor from {lean}`LocallyDiscrete CommRingCat` to {lean}`Adj Cat` sending a
commutative ring $`R` to {name}`ModuleCat` over $`R` and a ring map $`f` to the adjunction between
extension and restriction of scalars along $`f`. The forward identity and composition isomorphisms
have left components {name}`ModuleCat.extendScalarsId` and {name}`ModuleCat.extendScalarsComp`, and
right components the inverses of {name}`ModuleCat.restrictScalarsId` and
{name}`ModuleCat.restrictScalarsComp` (right components of $`2`-morphisms of {lean}`Adj Cat` go in
the opposite direction). -/
@[expose, simps! obj map mapId mapComp]
noncomputable def moduleCatAdjPseudofunctor :
    LocallyDiscrete CommRingCat.{u} ⥤ᵖ Adj Cat.{u, u + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun R ↦ .mk (Cat.of (ModuleCat.{u} R)))
    (fun f ↦ .mk (extendRestrictScalarsAdj f.hom).toCat)
    -- The conditions on right adjoints hold because `extendScalarsId` and `extendScalarsComp`
    -- are defined as conjugates of `restrictScalarsId` and `restrictScalarsComp`.
    (fun R ↦ Adj.iso₂Mk (Cat.Hom.isoMk (extendScalarsId R))
      (Cat.Hom.isoMk (restrictScalarsId R).symm) (by
        ext1
        rw [Bicategory.toNatTrans_conjugateEquiv]
        simp [extendScalarsId]))
    (fun f g ↦ Adj.iso₂Mk (Cat.Hom.isoMk (extendScalarsComp f.hom g.hom))
      (Cat.Hom.isoMk (restrictScalarsComp f.hom g.hom).symm) (by
        ext1
        rw [Bicategory.toNatTrans_conjugateEquiv]
        simp [extendScalarsComp, Adjunction.toCat_comp_toCat]))
    -- A `2`-morphism of `Adj Cat` is determined by its left component, so the coherence laws are
    -- those of `CommRingCat.moduleCatExtendScalarsPseudofunctor`.
    (fun f g h ↦ by
      ext1
      simp only [Adj.comp_τl, Adj.iso₂Mk_hom_τl, Adj.iso₂Mk_inv_τl]
      ext1
      simpa using extendScalars_assoc' f.hom g.hom h.hom)
    (fun f ↦ by
      ext1
      simp only [Adj.comp_τl, Adj.iso₂Mk_hom_τl]
      ext1
      simpa using extendScalars_id_comp f.hom)
    (fun f ↦ by
      ext1
      simp only [Adj.comp_τl, Adj.iso₂Mk_hom_τl]
      ext1
      simpa using extendScalars_comp_id f.hom)

end TauCeti.CommRingCat


