/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ProjectiveLine.O1Class
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern class $`\eta` of $`\mathcal{O}(1)` on the projective line

For a ring-valued functor $`g` from $`C` to {name}`CommRingCat` whose unit groups
$`\operatorname{additiveUnits}(g(c))` are $`\mathbb{N}`-divisible (in particular, when every $`g(c)`
is absolutely integrally closed), the Yoneda product of the $`\mathcal{O}(1)` extension class
$`\operatorname{projLineO1Class}(g) \in \operatorname{Ext}^1(\mathbb{Z}[g \ggg \operatorname{projLine}], g \ggg G_m)`
with the Kummer extension class {name}`CategoryTheory.Functor.tateExtClass` defines the first Chern
class
$`\operatorname{projLineEtaClass}(g) \in \operatorname{Ext}^2(\mathbb{Z}[g \ggg \operatorname{projLine}], \mathbb{T}_g)`
of $`\mathcal{O}(1)`.

We prove compatibility of {forward (full := TauCeti.projLineEtaClass)}`projLineEtaClass` with
restriction along any functor $`\varphi \colon C' \to C`, and deduce its vanishing along any
morphism pulling $`\operatorname{projLineO1Class}(g)` back to zero
({forward}`TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero`), yielding coboundary,
unit-family, coordinate-unit, and standard-chart vanishing corollaries directly from their
$`\operatorname{Ext}^1` counterparts.

## Main definitions

* {forward}`TauCeti.projLineEtaClass`: the first Chern class $`\eta = o \cdot k` of
  $`\mathcal{O}(1)` in
  $`\operatorname{Ext}^2(\mathbb{Z}[g \ggg \operatorname{projLine}], (g \ggg \operatorname{additiveUnits}).\operatorname{tateFunctor})`,
  with {forward}`TauCeti.projLineEtaClass_def` and
  {forward}`TauCeti.projLineEtaClass_congr_divisibleBy`.

## Main results

* {forward}`TauCeti.mapExactFunctor_projLineEtaClass_whiskeringLeft` and
  {forward}`TauCeti.mapExactFunctor_projLineEtaClass_whiskeringLeft_of_divisibleBy`: compatibility
  of $`\eta` with restriction along $`\varphi \colon C' \to C` (both for the inherited
  {name}`IsDivisibleBy` instances and for any independently supplied target instances).
* {forward}`TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero`: pullback vanishing of
  $`\eta` from pullback vanishing of $`o`.
* {forward}`TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_coboundary`,
  {forward}`TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_units`,
  {forward}`TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst`,
  {forward}`TauCeti.mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd`,
  {forward}`TauCeti.mk₀_comp_projLineEtaClass_affineChart_eq_zero`, and
  {forward}`TauCeti.mk₀_comp_projLineEtaClass_inftyChart_eq_zero`: vanishing of $`\eta` under
  coboundary and unit trivializations, and on the standard charts of
  {forward_lean (ns := TauCeti)}`projLine`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/Cohomology/ProjectiveLine/ChernClass.lean][ChernClass] (the source's eta class
definition, its restriction-compatibility lemma, its coboundary vanishing lemma, and its unit
pullback vanishing lemma), generalized from the source's category of test objects over a ring $`A`
to arbitrary functors $`g` from $`C` to {name}`CommRingCat` with $`\mathbb{N}`-divisible unit groups
and built directly on {name}`TauCeti.projLineO1Class` and
{name}`CategoryTheory.Functor.tateExtClass`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ChernClass]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The first Chern class $`\eta = o \cdot k` of $`\mathcal{O}(1)` in
$`\operatorname{Ext}^2(\mathbb{Z}[g \ggg \operatorname{projLine}], (g \ggg \operatorname{additiveUnits}).\operatorname{tateFunctor})`:
the Yoneda product of {lean}`projLineO1Class g` with the Kummer extension
class {name}`Functor.tateExtClass`. -/
noncomputable def projLineEtaClass (g : C ⥤ CommRingCat.{w})
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    Ext.{t} (g ⋙ projLine ⋙ AddCommGrpCat.free)
      (g ⋙ CommRingCat.additiveUnits).tateFunctor 2 :=
  (projLineO1Class.{t} g).comp (Functor.tateExtClass.{t} (g ⋙ CommRingCat.additiveUnits)) rfl

/-- Defining equation of {name}`TauCeti.projLineEtaClass`. -/
theorem projLineEtaClass_def (g : C ⥤ CommRingCat.{w})
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    projLineEtaClass.{t} g =
      (projLineO1Class.{t} g).comp
        (Functor.tateExtClass.{t} (g ⋙ CommRingCat.additiveUnits)) rfl := by
  rfl

/-- {name}`TauCeti.projLineEtaClass` is independent of the choice of {name}`IsDivisibleBy`
instances. -/
theorem projLineEtaClass_congr_divisibleBy (g : C ⥤ CommRingCat.{w})
    (h₁ h₂ : ∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ)
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    @projLineEtaClass.{t} _ _ g h₁ _ = @projLineEtaClass.{t} _ _ g h₂ _ := by
  rfl

/-- Restricting {lean}`projLineEtaClass g` along {lean}`φ : C' ⥤ C` yields
$`\operatorname{projLineEtaClass}(\varphi \ggg g)` with the inherited {name}`IsDivisibleBy`
instances. -/
@[simp]
theorem mapExactFunctor_projLineEtaClass_whiskeringLeft (φ : C' ⥤ C) (g : C ⥤ CommRingCat.{w})
    [hdiv : ∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (projLineEtaClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      @projLineEtaClass.{t'} _ _ (φ ⋙ g) (fun c ↦ hdiv (φ.obj c)) _ := by
  rw [projLineEtaClass_def, projLineEtaClass_def, Ext.mapExactFunctor_comp,
    mapExactFunctor_projLineO1Class_whiskeringLeft,
    Functor.mapExactFunctor_tateExtClass_whiskeringLeft]
  -- Both sides carry the same `IsDivisibleBy` instance `fun c ↦ hdiv (φ.obj c)` on
  -- `(φ ⋙ g ⋙ CommRingCat.additiveUnits).obj c = CommRingCat.additiveUnits.obj (g.obj (φ.obj c))`.
  rfl

/-- Restricting {lean}`projLineEtaClass g` along {lean}`φ : C' ⥤ C` yields
{lean}`projLineEtaClass (φ ⋙ g)` for any choice of {name}`IsDivisibleBy` instances on
{lean}`(φ ⋙ g) ⋙ CommRingCat.additiveUnits`. -/
theorem mapExactFunctor_projLineEtaClass_whiskeringLeft_of_divisibleBy (φ : C' ⥤ C)
    (g : C ⥤ CommRingCat.{w})
    [hdiv : ∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [hdiv' : ∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj ((φ ⋙ g).obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (projLineEtaClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      projLineEtaClass.{t'} (φ ⋙ g) := by
  rw [mapExactFunctor_projLineEtaClass_whiskeringLeft,
    projLineEtaClass_congr_divisibleBy (φ ⋙ g) (fun c ↦ hdiv (φ.obj c)) hdiv']

/-- If {lean}`α : N ⟶ g ⋙ projLine ⋙ AddCommGrpCat.free` pulls {lean}`projLineO1Class g` back to
zero, then it pulls {lean}`projLineEtaClass g` back to zero. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero {g : C ⥤ CommRingCat.{w}}
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {N : C ⥤ AddCommGrpCat.{w}}
    (α : N ⟶ g ⋙ projLine ⋙ AddCommGrpCat.free)
    (h : (Ext.mk₀ α).comp (projLineO1Class.{t} g) (zero_add 1) = 0) :
    (Ext.mk₀ α).comp (projLineEtaClass.{t} g) (zero_add 2) = 0 := by
  rw [projLineEtaClass_def, ← Ext.comp_assoc_of_first_deg_zero, h, Ext.zero_comp]

/-- If {lean}`α : N ⟶ g ⋙ projLine ⋙ AddCommGrpCat.free` trivializes {lean}`projLineCocycle g` as a
coboundary, then {lean}`projLineEtaClass g` pulls back to zero along {lean}`α`. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_coboundary {g : C ⥤ CommRingCat.{w}}
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {N : C ⥤ AddCommGrpCat.{w}}
    (α : N ⟶ g ⋙ projLine ⋙ AddCommGrpCat.free)
    (u : ∀ c : C, N.obj c ⟶ (g ⋙ CommRingCat.additiveUnits).obj c)
    (hu : ∀ {c d : C} (f : c ⟶ d),
      u c ≫ (g ⋙ CommRingCat.additiveUnits).map f =
        α.app c ≫ (projLineCocycle g).component f + N.map f ≫ u d) :
    (Ext.mk₀ α).comp (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero α <| by
    rw [projLineO1Class_def]
    exact (projLineCocycle g).mk₀_comp_extClass_eq_zero_of_coboundary α u hu

/-- The first Chern class {lean}`projLineEtaClass g` pulls back to zero along
{lean}`b : Y ⟶ g ⋙ projLine` whenever there is a family of units $`v(c, x) \in g(c)^\times`
satisfying the twisted naturality identity
{lean}`∀ {c d : C} (f : c ⟶ d) (x : Y.obj c), Units.map (g.map f).hom.toMonoidHom (v c x) = projLine.rowUnit (g.map f) (b.app c x) * v d (Y.map f x)`.
-/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_units {g : C ⥤ CommRingCat.{w}}
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (v : ∀ c : C, Y.obj c → (g.obj c)ˣ)
    (hv : ∀ {c d : C} (f : c ⟶ d) (x : Y.obj c),
      Units.map (g.map f).hom.toMonoidHom (v c x) =
        projLine.rowUnit (g.map f) (b.app c x) * v d (Y.map f x)) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_eq_zero_of_units b v hv)

/-- The first Chern class {lean}`projLineEtaClass g` pulls back to zero along any map
{lean}`b : Y ⟶ g ⋙ projLine` where the first coordinate of {name}`projLine.unimodularRow` is a unit.
-/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst {g : C ⥤ CommRingCat.{w}}
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).fst) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_eq_zero_of_isUnit_fst b hunit)

/-- The first Chern class {lean}`projLineEtaClass g` pulls back to zero along any map
{lean}`b : Y ⟶ g ⋙ projLine` where the second coordinate of {name}`projLine.unimodularRow` is a
unit. -/
theorem mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_snd {g : C ⥤ CommRingCat.{w}}
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {Y : C ⥤ Type w} (b : Y ⟶ g ⋙ projLine)
    (hunit : ∀ (c : C) (x : Y.obj c), IsUnit (projLine.unimodularRow (b.app c x)).snd) :
    (Ext.mk₀ (Functor.whiskerRight b AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_eq_zero_of_isUnit_snd b hunit)

/-- The first Chern class {lean}`projLineEtaClass g` restricts to zero on the standard affine chart
{name}`projLine.affineChart` (where the first coordinate of {name}`projLine.unimodularRow` is a
unit). -/
@[simp]
theorem mk₀_comp_projLineEtaClass_affineChart_eq_zero (g : C ⥤ CommRingCat.{w})
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    (Ext.mk₀ (Functor.whiskerRight (g.whiskerLeft projLine.affineChart.ι) AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_affineChart_eq_zero g)

/-- The first Chern class {lean}`projLineEtaClass g` restricts to zero on the standard infinity
chart {name}`projLine.inftyChart` (where the second coordinate of {name}`projLine.unimodularRow` is
a unit). -/
@[simp]
theorem mk₀_comp_projLineEtaClass_inftyChart_eq_zero (g : C ⥤ CommRingCat.{w})
    [∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    (Ext.mk₀ (Functor.whiskerRight (g.whiskerLeft projLine.inftyChart.ι) AddCommGrpCat.free ≫
        (Functor.associator g projLine AddCommGrpCat.free).hom)).comp
      (projLineEtaClass.{t} g) (zero_add 2) = 0 :=
  mk₀_comp_projLineEtaClass_eq_zero_of_o1Class_eq_zero _
    (mk₀_comp_projLineO1Class_inftyChart_eq_zero g)

end TauCeti
