/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Comparison

set_option doc.verso true

/-!
# Total Ext groups of corepresentable functors

If $`Y \colon C \to \mathrm{Type}_w` is corepresented by $`A \in C` (via
$`e` of type {name}`CategoryTheory.Functor.CorepresentableBy`), then the free abelian functor
$`\mathbb{Z}[Y] = Y \circ \mathrm{free}`, the composite of $`Y` with
{name}`AddCommGrpCat.free`, is projective ({name}`CategoryTheory.projective_free`), so its
higher Ext groups vanish and $`\operatorname{TotalExt}(\mathbb{Z}[Y], G)` (see
{name}`CategoryTheory.Abelian.TotalExt`) is concentrated in degree zero. Composing with the
additive Yoneda isomorphism
{name}`CategoryTheory.Functor.CorepresentableBy.freeHomAddEquiv`
identifies $`G(A)` with $`\operatorname{TotalExt}(\mathbb{Z}[Y], G)`.

## Main definitions and results

* {forward}`CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv`: the additive isomorphism
  $`G(A) \simeq_{+} \operatorname{TotalExt}(\mathbb{Z}[Y], G)`.
* {forward}`CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv_comp_mk₀` and
  {forward}`CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv_symm_comp_mk₀`:
  naturality in $`G`.
* {forward}`CategoryTheory.Functor.CorepresentableBy.mk₀_comp_totalExtAddEquiv` and
  {forward}`CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv_symm_mk₀_comp`:
  naturality along a morphism $`\psi \colon Y' \longrightarrow Y` of corepresentable functors.
* {forward}`CategoryTheory.Functor.CorepresentableBy.totalExtComparison_totalExtAddEquiv` and
  {forward}`CategoryTheory.Functor.CorepresentableBy.totalExtAddEquiv_symm_totalExtComparison`:
  compatibility with {name}`CategoryTheory.Functor.totalExtComparison`.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean (commit
  [cf8d5798][grh-commit], Apache 2.0, Copyright 2026 Anthropic, PBC), files
  [src/Lib/Cohomology/Hodge/CupProduct.lean][grh-CP]
  ([New.Variety.TotalH.sectionEquiv][grh-CP-399],
  [New.Variety.TotalH.bijective\_directSum\_of\_zero\_reprBy][grh-CP-391]) and
  [src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean][grh-TLF]
  ([New.Variety.TotalH.comp\_homClass\_sectionEquiv][grh-TLF-103]). Adapted for arbitrary
  corepresentable functors on an arbitrary category.

[grh-commit]: https://github.com/lsernau/grh-lean/commit/cf8d57980d503952316f62ee86a46790e7d60e8c
[grh-CP]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/CupProduct.lean
[grh-CP-399]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/CupProduct.lean#L399
[grh-CP-391]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/CupProduct.lean#L391
[grh-TLF]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean
[grh-TLF-103]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean#L103
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Functor.CorepresentableBy

section Basic

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A) (G : C ⥤ AddCommGrpCat.{w})

/-- *Total-Ext Yoneda isomorphism.* If {lean}`Y : C ⥤ Type w` is corepresented by {lean}`A`, then
{lean}`TotalExt (Y ⋙ AddCommGrpCat.free) G` is concentrated in degree zero and is canonically
isomorphic to {lean}`G.obj A`. -/
noncomputable def totalExtAddEquiv : G.obj A ≃+ TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G :=
  have : Y.IsCorepresentable := e.isCorepresentable
  (e.freeHomAddEquiv G).symm.trans TotalExt.addEquivOfProjective

/-- {name}`totalExtAddEquiv` sends $`g \in G(A)` to the degree-zero class of its Yoneda morphism. -/
@[simp]
lemma totalExtAddEquiv_apply (g : G.obj A) :
    e.totalExtAddEquiv G g = TotalExt.mk₀ ((e.freeHomAddEquiv G).symm g) := by
  have : Y.IsCorepresentable := e.isCorepresentable
  simp [totalExtAddEquiv]

/-- The inverse of {name}`totalExtAddEquiv` evaluates the degree-zero component at the universal
element. -/
lemma totalExtAddEquiv_symm_apply (x : TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G) :
    (e.totalExtAddEquiv G).symm x = e.freeHomAddEquiv G (Ext.addEquiv₀ (x 0)) := by
  have : Y.IsCorepresentable := e.isCorepresentable
  simp [totalExtAddEquiv, TotalExt.addEquivOfProjective_symm_apply]

/-- On the degree-zero class of {lean}`f : Y ⋙ AddCommGrpCat.free ⟶ G`,
{lean}`(e.totalExtAddEquiv G).symm` recovers {lean}`e.freeHomAddEquiv G f`. -/
@[simp]
lemma totalExtAddEquiv_symm_mk₀ (f : Y ⋙ AddCommGrpCat.free ⟶ G) :
    (e.totalExtAddEquiv G).symm (TotalExt.mk₀ f) = e.freeHomAddEquiv G f := by
  have : Y.IsCorepresentable := e.isCorepresentable
  simp [totalExtAddEquiv]

/-- Naturality of {name}`totalExtAddEquiv` in the coefficient functor {lean}`G`. -/
lemma totalExtAddEquiv_comp_mk₀ {G' : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ G') (g : G.obj A) :
    TotalExt.comp (e.totalExtAddEquiv G g) (TotalExt.mk₀ α) =
      e.totalExtAddEquiv G' (α.app A g) := by
  rw [totalExtAddEquiv_apply, TotalExt.mk₀_comp_mk₀, totalExtAddEquiv_apply]
  congr 1
  apply (e.freeHomAddEquiv G').injective
  rw [e.freeHomAddEquiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Naturality of {lean}`(e.totalExtAddEquiv G).symm` in the coefficient functor {lean}`G`. -/
@[simp]
lemma totalExtAddEquiv_symm_comp_mk₀ {G' : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ G')
    (x : TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G) :
    (e.totalExtAddEquiv G').symm (TotalExt.comp x (TotalExt.mk₀ α)) =
      α.app A ((e.totalExtAddEquiv G).symm x) := by
  obtain ⟨g, rfl⟩ := (e.totalExtAddEquiv G).surjective x
  rw [e.totalExtAddEquiv_comp_mk₀ G α g, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- Naturality of {name}`totalExtAddEquiv` along $`\psi : Y' \longrightarrow Y`: precomposition with
$`\mathbb{Z}[\psi]` corresponds to applying {lean}`G.map` to the induced morphism
$`A \longrightarrow A'`. -/
lemma mk₀_comp_totalExtAddEquiv {Y' : C ⥤ Type w} {A' : C} (e' : Y'.CorepresentableBy A')
    (ψ : Y' ⟶ Y) (g : G.obj A) :
    TotalExt.comp (TotalExt.mk₀ (Functor.whiskerRight ψ AddCommGrpCat.free))
        (e.totalExtAddEquiv G g) =
      e'.totalExtAddEquiv G (G.map (e.homEquiv.symm (ψ.app A' (e'.homEquiv (𝟙 A')))) g) := by
  rw [totalExtAddEquiv_apply, TotalExt.mk₀_comp_mk₀, totalExtAddEquiv_apply]
  congr 1
  apply (e'.freeHomAddEquiv G).injective
  rw [AddEquiv.apply_symm_apply, e.freeHomAddEquiv_whiskerRight_comp e', AddEquiv.apply_symm_apply]

/-- Naturality of {lean}`(e.totalExtAddEquiv G).symm` along $`\psi : Y' \longrightarrow Y`. -/
lemma totalExtAddEquiv_symm_mk₀_comp {Y' : C ⥤ Type w} {A' : C} (e' : Y'.CorepresentableBy A')
    (ψ : Y' ⟶ Y) (x : TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G) :
    (e'.totalExtAddEquiv G).symm
        (TotalExt.comp (TotalExt.mk₀ (Functor.whiskerRight ψ AddCommGrpCat.free)) x) =
      G.map (e.homEquiv.symm (ψ.app A' (e'.homEquiv (𝟙 A')))) ((e.totalExtAddEquiv G).symm x) := by
  obtain ⟨g, rfl⟩ := (e.totalExtAddEquiv G).surjective x
  rw [e.mk₀_comp_totalExtAddEquiv G e' ψ g, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end Basic

section Comparison

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A)
  {Y' : C' ⥤ Type w} {A' : C'} (e' : Y'.CorepresentableBy A')

/-- Compatibility of {name}`totalExtAddEquiv` with {name}`Functor.totalExtComparison`. -/
lemma totalExtComparison_totalExtAddEquiv (φ : C' ⥤ C) {G : C ⥤ AddCommGrpCat.{w}}
    {G' : C' ⥤ AddCommGrpCat.{w}} (β : φ ⋙ G ⟶ G') (α : Y' ⟶ φ ⋙ Y) (g : G.obj A) :
    Functor.totalExtComparison φ β (Functor.whiskerRight α AddCommGrpCat.free)
        (e.totalExtAddEquiv G g) =
      e'.totalExtAddEquiv G'
        (β.app A' (G.map (e.homEquiv.symm (α.app A' (e'.homEquiv (𝟙 A')))) g)) := by
  rw [totalExtAddEquiv_apply, totalExtAddEquiv_apply, Functor.totalExtComparison_apply,
    TotalExt.map_mk₀, TotalExt.mk₀_comp_mk₀, TotalExt.mk₀_comp_mk₀]
  congr 1
  apply (e'.freeHomAddEquiv G').injective
  rw [AddEquiv.apply_symm_apply, e'.freeHomAddEquiv_comp, e'.freeHomAddEquiv_apply,
    NatTrans.comp_app, Functor.whiskerRight_app]
  exact congrArg (β.app A')
    (e.freeHomAddEquiv_symm_apply_app_of G g (α.app A' (e'.homEquiv (𝟙 A'))))

/-- Compatibility of {lean}`(e.totalExtAddEquiv G).symm` with {name}`Functor.totalExtComparison`. -/
lemma totalExtAddEquiv_symm_totalExtComparison (φ : C' ⥤ C) {G : C ⥤ AddCommGrpCat.{w}}
    {G' : C' ⥤ AddCommGrpCat.{w}} (β : φ ⋙ G ⟶ G') (α : Y' ⟶ φ ⋙ Y)
    (x : TotalExt.{t} (Y ⋙ AddCommGrpCat.free) G) :
    (e'.totalExtAddEquiv G').symm
        (Functor.totalExtComparison φ β (Functor.whiskerRight α AddCommGrpCat.free) x) =
      β.app A' (G.map (e.homEquiv.symm (α.app A' (e'.homEquiv (𝟙 A'))))
        ((e.totalExtAddEquiv G).symm x)) := by
  obtain ⟨g, rfl⟩ := (e.totalExtAddEquiv G).surjective x
  rw [e.totalExtComparison_totalExtAddEquiv e' φ β α g, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]

end Comparison

end CategoryTheory.Functor.CorepresentableBy
