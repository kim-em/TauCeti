/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.Ring.Projective.Line
public import TauCeti.Algebra.Category.Ring.Units
public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathcal{O}(1)` 1-cocycle and extension class on the projective line

For a ring-valued functor $`g` from $`C` to {name}`CommRingCat`, the transition units
{name}`TauCeti.projLine.rowUnit` of the chosen unimodular rows of {name}`TauCeti.projLine` assemble
into a 1-cocycle {forward}`TauCeti.projLineCocycle` $`g` from
$`\mathbb{Z}[g \ggg \operatorname{projLine}]` to $`g` composed with
{name}`CommRingCat.additiveUnits`, independently of any Kummer or divisibility assumption. Its
extension class
$`\operatorname{projLineO1Class}(g) \in \operatorname{Ext}^1(\mathbb{Z}[g \ggg \operatorname{projLine}], g \ggg G_m)`
is compatible with restriction along any functor $`\varphi : C' \to C` and vanishes upon pullback
along any map $`b : Y \longrightarrow g \ggg \operatorname{projLine}` admitting a unit
trivialization (in particular, along any equivariant coordinate that is a unit, including the first
or second coordinate of {name (full := TauCeti.projLine.unimodularRow)}`unimodularRow`, and on the
standard affine and infinity charts
{name (full := TauCeti.projLine.affineChart)}`projLine.affineChart` and
{name (full := TauCeti.projLine.inftyChart)}`projLine.inftyChart`).

## Main definitions

* {forward}`TauCeti.projLineCocycle`: the 1-cocycle of $`\mathcal{O}(1)` from
  $`\mathbb{Z}[g \ggg \operatorname{projLine}]` to $`g` composed with
  {name}`CommRingCat.additiveUnits`, with
  {forward}`TauCeti.projLineCocycle_component`, {forward}`TauCeti.projLineCocycle_component_freeMk`,
  and {forward}`TauCeti.projLineCocycle_whiskerLeft`.
* {forward}`TauCeti.projLineO1Class`: the extension class of {forward}`TauCeti.projLineCocycle` $`g`
  in $`\mathrm{Ext}^1(\mathbb{Z}[g \ggg \mathrm{projLine}], g \ggg \mathrm{additiveUnits})`,
  with
  {forward}`TauCeti.projLineO1Class_def`.

## Main results

* {forward}`TauCeti.mapExactFunctor_projLineO1Class_whiskeringLeft`: compatibility of $`o` with
  restriction along $`\varphi : C' \to C`.
* {forward}`TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_units`,
  {forward}`TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_coord`,
  {forward}`TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst`,
  {forward}`TauCeti.mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd`,
  {forward}`TauCeti.mk₀_comp_projLineO1Class_affineChart_eq_zero`, and
  {forward}`TauCeti.mk₀_comp_projLineO1Class_inftyChart_eq_zero`: vanishing of $`o` under unit
  trivializations, unit coordinates, and on the standard charts of
  {forward_lean (ns := TauCeti)}`projLine`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/Cohomology/ProjectiveLine/ChernClass.lean][ChernClass] (the source's cocycle of
the projective line and the source's lemma on the vanishing of the pulled-back eta class at units),
generalized from the source's category of test objects over $`A` to arbitrary functors $`g` from
$`C` to {name}`CommRingCat` and built directly on {name}`TauCeti.projLine` and
{name}`TauCeti.FunctorCocycle`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ChernClass]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The 1-cocycle of $`\mathcal{O}(1)` from $`\mathbb{Z}[g \ggg \operatorname{projLine}]` to
{lean}`g ⋙ CommRingCat.additiveUnits`, sending a generator $`q \in \operatorname{projLine}(g(c))`
along $`f : c \longrightarrow d` to $`\operatorname{ofMul}(\operatorname{rowUnit}(g(f), q))`. -/
noncomputable def projLineCocycle (g : C ⥤ CommRingCat.{w}) :
    FunctorCocycle (g ⋙ projLine ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) where
  component {c d} f :=
    AddCommGrpCat.freeDesc fun q ↦
      CommRingCat.additiveUnitsEquiv (g.obj d) (Additive.ofMul (projLine.rowUnit (g.map f) q))
  cocycle_comp {c d e} f h := by
    rw [AddCommGrpCat.freeDesc_comp,
      Functor.comp_map (F := g) (G := projLine ⋙ AddCommGrpCat.free),
      Functor.comp_map (F := projLine), AddCommGrpCat.free_map_comp_freeDesc]
    refine AddCommGrpCat.free_hom_ext fun q ↦ ?_
    simp only [AddCommGrpCat.hom_add_apply, AddCommGrpCat.freeDesc_apply, Function.comp_apply,
      Functor.comp_map (F := g)]
    rw [CommRingCat.additiveUnits_map_additiveUnitsEquiv]
    simp only [g.map_comp, projLine.rowUnit_comp, ofMul_mul, map_add]
    -- Reconciles `+` on `(g ⋙ CommRingCat.additiveUnits).obj e` and `additiveUnits.obj (g.obj e)`.
    rfl

/-- Explicit formula for the component of {lean}`projLineCocycle g` along
$`f : c \longrightarrow d`. -/
theorem projLineCocycle_component (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d) :
    (projLineCocycle g).component f =
      AddCommGrpCat.freeDesc fun q ↦
        CommRingCat.additiveUnitsEquiv (g.obj d)
          (Additive.ofMul (projLine.rowUnit (g.map f) q)) := by
  rfl

/-- Evaluating {lean}`projLineCocycle g` on a generator {lean}`AddCommGrpCat.freeMk q` yields
{lean}`CommRingCat.additiveUnitsEquiv (g.obj d) (Additive.ofMul (projLine.rowUnit (g.map f) q))`. -/
theorem projLineCocycle_component_freeMk (g : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (q : projLine.obj (g.obj c)) :
    (projLineCocycle g).component f (AddCommGrpCat.freeMk q) =
      CommRingCat.additiveUnitsEquiv (g.obj d) (Additive.ofMul (projLine.rowUnit (g.map f) q)) := by
  rw [projLineCocycle_component, AddCommGrpCat.freeDesc_apply]

/-- Restricting {lean}`projLineCocycle g` along {lean}`φ : C' ⥤ C` yields
{lean}`projLineCocycle (φ ⋙ g)`. -/
@[simp]
theorem projLineCocycle_whiskerLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w}) :
    (projLineCocycle g).whiskerLeft φ = projLineCocycle (φ ⋙ g) := by
  refine FunctorCocycle.ext (funext fun c ↦ funext fun d ↦ funext fun f ↦ ?_)
  rw [FunctorCocycle.whiskerLeft_component, projLineCocycle_component, projLineCocycle_component,
    Functor.comp_map]
  -- Both sides are `freeDesc` of the same function into `CommRingCat.additiveUnits.obj _`.
  rfl

/-- The extension class of $`\mathcal{O}(1)` in
{lean}`Ext (g ⋙ projLine ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) 1`. -/
noncomputable def projLineO1Class (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    Ext.{t} (g ⋙ projLine ⋙ AddCommGrpCat.free) (g ⋙ CommRingCat.additiveUnits) 1 :=
  (projLineCocycle g).extClass

/-- Defining equation of {name}`TauCeti.projLineO1Class`. -/
theorem projLineO1Class_def (g : C ⥤ CommRingCat.{w}) [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    projLineO1Class.{t} g = (projLineCocycle g).extClass := by
  rfl

/-- Restricting {lean}`projLineO1Class g` along {lean}`φ : C' ⥤ C` yields
{lean}`projLineO1Class (φ ⋙ g)`. -/
@[simp]
theorem mapExactFunctor_projLineO1Class_whiskeringLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (projLineO1Class.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      projLineO1Class.{t'} (φ ⋙ g) := by
  rw [projLineO1Class_def, projLineO1Class_def,
    FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft, projLineCocycle_whiskerLeft]

/-- The $`\mathcal{O}(1)` class {lean}`projLineO1Class g` pulls back to zero along
{lean}`b : Y ⟶ g ⋙ projLine` whenever there is a family of units $`v(c, x) : g(c)^\times` satisfying
the twisted naturality identity
{lean}`∀ {c d : C} (f : c ⟶ d) (x : Y.obj c), Units.map (g.map f).hom.toMonoidHom (v c x) = projLine.rowUnit (g.map f) (b.app c x) * v d (Y.map f x)`.
-/
theorem mk₀_comp_projLineO1Class_eq_zero_of_units {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (v : ∀ c : C, Y.obj c → (g.obj c)ˣ)
    (hv : ∀ {c d : C} (f : c ⟶ d) (x : Y.obj c),
      Units.map (g.map f).hom.toMonoidHom (v c x) =
        projLine.rowUnit (g.map f) (b.app c x) * v d (Y.map f x)) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 := by
  rw [projLineO1Class_def]
  let u (c : C) : (Y ⋙ AddCommGrpCat.free).obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj c :=
    AddCommGrpCat.freeDesc fun x ↦ CommRingCat.additiveUnitsEquiv (g.obj c) (Additive.ofMul (v c x))
  refine (projLineCocycle g).mk₀_comp_extClass_eq_zero_of_coboundary _ u fun {c d} f ↦ ?_
  simp only [u, NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.comp_id, projLineCocycle_component, AddCommGrpCat.freeDesc_comp,
    Functor.comp_map (F := Y), AddCommGrpCat.free_map_comp_freeDesc]
  refine AddCommGrpCat.free_hom_ext fun x ↦ ?_
  simp only [AddCommGrpCat.hom_add_apply, AddCommGrpCat.freeDesc_apply, Function.comp_apply,
    Functor.comp_map (F := g)]
  rw [CommRingCat.additiveUnits_map_additiveUnitsEquiv, hv f x, ofMul_mul, map_add]

/-- The $`\mathcal{O}(1)` class {lean}`projLineO1Class g` pulls back to zero along
{lean}`b : Y ⟶ g ⋙ projLine` whenever an equivariant coordinate {lean}`coord` of {name}`projLine`
(transforming by {name}`projLine.rowUnit`) takes unit values on the image of {lean}`b`. -/
theorem mk₀_comp_projLineO1Class_eq_zero_of_coord {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w}
    (coord : ∀ {R : CommRingCat.{w}}, projLine.obj R → R)
    (hcoord : ∀ {R S : CommRingCat.{w}} (φ : R ⟶ S) (q : projLine.obj R),
      φ (coord q) = projLine.rowUnit φ q * coord (projLine.map φ q))
    (b : Y ⟶ g ⋙ projLine) (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (coord (b.app c x))) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 := by
  refine mk₀_comp_projLineO1Class_eq_zero_of_units b (fun c x ↦ (hunit c x).unit) fun {c d} f x ↦
    Units.ext ?_
  have hnat : projLine.map (g.map f) (b.app c x) = b.app d (Y.map f x) :=
    (NatTrans.naturality_apply b f x).symm
  simpa only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    IsUnit.unit_spec, ← hnat] using hcoord (g.map f) (b.app c x)

/-- The $`\mathcal{O}(1)` class {lean}`projLineO1Class g` pulls back to zero along any map
{lean}`b : Y ⟶ g ⋙ projLine` whose image lands in the locus where the first coordinate of
{name (full := TauCeti.projLine.unimodularRow)}`unimodularRow` is a unit. -/
theorem mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 :=
  mk₀_comp_projLineO1Class_eq_zero_of_coord (fun q ↦ (projLine.unimodularRow q).fst)
    (fun φ q ↦ projLine.fst_unimodularRow_map φ q) b hunit

/-- The $`\mathcal{O}(1)` class {lean}`projLineO1Class g` pulls back to zero along any map
{lean}`b : Y ⟶ g ⋙ projLine` whose image lands in the locus where the second coordinate of
{name (full := TauCeti.projLine.unimodularRow)}`unimodularRow` is a unit. -/
theorem mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd {g : C ⥤ CommRingCat.{w}}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 :=
  mk₀_comp_projLineO1Class_eq_zero_of_coord (fun q ↦ (projLine.unimodularRow q).snd)
    (fun φ q ↦ projLine.snd_unimodularRow_map φ q) b hunit

/-- The $`\mathcal{O}(1)` class {lean}`projLineO1Class g` restricts to zero on the standard affine
chart {name}`projLine.affineChart` (where the first coordinate of
{name (full := TauCeti.projLine.unimodularRow)}`unimodularRow` is a unit). -/
@[simp]
theorem mk₀_comp_projLineO1Class_affineChart_eq_zero (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    (Ext.mk₀ (Functor.whiskerRight (g.whiskerLeft projLine.affineChart.ι) AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 :=
  mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst (g.whiskerLeft projLine.affineChart.ι)
    fun _ x ↦ (projLine.mem_affineChart_iff x.val).mp x.property

/-- The $`\mathcal{O}(1)` class {lean}`projLineO1Class g` restricts to zero on the standard infinity
chart {name}`projLine.inftyChart` (where the second coordinate of
{name (full := TauCeti.projLine.unimodularRow)}`unimodularRow` is a unit). -/
@[simp]
theorem mk₀_comp_projLineO1Class_inftyChart_eq_zero (g : C ⥤ CommRingCat.{w})
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    (Ext.mk₀ (Functor.whiskerRight (g.whiskerLeft projLine.inftyChart.ι) AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineO1Class.{t} g) (zero_add 1) = 0 :=
  mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd (g.whiskerLeft projLine.inftyChart.ι)
    fun _ x ↦ (projLine.mem_inftyChart_iff x.val).mp x.property

end TauCeti
