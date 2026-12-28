/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WangSequence

set_option doc.verso true

/-!
# Lines for the cohomology of functors on $`C \times B\mathbb{N}`

A functor on $`C \times B\mathbb{N}` ({name}`CategoryTheory.TimesBNat` of $`C`) is a functor on
$`C` together with an endomorphism, the action of $`1 \in \mathbb{N}`; a functor $`U` on $`C` is
read on $`C \times B\mathbb{N}` through {name}`CategoryTheory.TimesBNat.proj` of $`C`, with
$`\mathbb{N}` acting trivially. A map $`a : Y \longrightarrow U \circ \operatorname{proj}` from a
functor $`Y : C \times B\mathbb{N} \longrightarrow \mathrm{Type}_w` is a _line_ for coefficients
$`F` from $`C` to {name}`AddCommGrpCat` ({forward}`CategoryTheory.TimesBNat.IsLineFor` of $`F`
and $`a`) if pulling back along $`a` identifies the cohomology
$`\operatorname{Ext}^n(\mathbb{Z}[U], F)` of $`U` on $`C` with the cohomology
$`\operatorname{Ext}^n(\mathbb{Z}[Y], F \circ \operatorname{proj})` of $`Y` on
$`C \times B\mathbb{N}`, in every degree. Lines replace, one coordinate and one endomorphism at a
time, the continuous cohomology of $`\mathbb{Z}_p^d` in toric towers.

The basic line is the projection $`X \times \mathbb{N} \longrightarrow X`
({forward}`CategoryTheory.TimesBNat.isLineFor_prodNatFst`), where $`\mathbb{N}` acts on
$`X \times \mathbb{N}` by translation of the second factor. The free abelian functor on
$`X \times \mathbb{N}` is the induced functor
$`\operatorname{ind} \mathbb{Z}[X] = (\mathbb{N} \to_0 \mathbb{Z}[X])`
({forward}`CategoryTheory.TimesBNat.prodNatCompFreeIso`), under which the projection becomes the
counit {name}`CategoryTheory.TimesBNat.indProj` of $`\mathbb{Z}[X]`; Shapiro's lemma for
$`\mathbb{N}` ({name}`CategoryTheory.TimesBNat.isExtComparisonBijective_indProj`) then says that
it is a line.

## Main definitions

* {forward}`CategoryTheory.TimesBNat.prodNat` of $`C`: the functor $`X \mapsto X \times \mathbb{N}`
  from set-valued functors on $`C` to set-valued functors on $`C \times B\mathbb{N}`, with its
  projection $`X \times \mathbb{N} \longrightarrow X`
  ({forward}`CategoryTheory.TimesBNat.prodNatFst` of $`X`).
* {forward}`CategoryTheory.TimesBNat.IsLineFor` of $`F` and $`a`: $`a` is a line for the
  coefficients $`F`.

## Main results

* {forward}`CategoryTheory.TimesBNat.prodNatCompFreeIso`:
  $`\mathbb{Z}[X \times \mathbb{N}] \cong \operatorname{ind} \mathbb{Z}[X]`, compatibly with the
  projections ({forward}`CategoryTheory.TimesBNat.prodNatCompFreeIso_hom_comp_indProj`).
* {forward}`CategoryTheory.TimesBNat.isLineFor_prodNatFst`: the projection
  $`X \times \mathbb{N} \longrightarrow X` is a line for every coefficient functor.

## References

* G. Faltings, _p-adic Hodge theory_, J. Amer. Math. Soc. 1 (1988), and P. Scholze, *p-adic Hodge
  theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Lemmas 4.5 and 5.5: the toric
  towers whose cohomology lines compute.
* ShortProof: grh-lean, https://github.com/lsernau/grh-lean at commit
  [72fead10][grh-commit], file [src/Lib/PadicComparison/ToricTower.lean][grh-file]
  (declarations [New.Variety.IsLine][grh-107], [New.Variety.TimesBNat.isLine\_fst][grh-112]);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Generalized from {lean}`Type 1` to arbitrary
  universes; the proof here goes through Shapiro's lemma
  {name}`CategoryTheory.TimesBNat.isExtComparisonBijective_indProj` instead.

## Provenance

Adapted from the file Line.lean of Tau Ceti pull request #46956 by Dharmavati213, with its
induction functor replaced by {name}`CategoryTheory.TimesBNat.ind` and
{name}`CategoryTheory.TimesBNat.indAdj`.

[grh-commit]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
[grh-file]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean
[grh-107]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L107
[grh-112]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L112
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Functor

universe t t' w v u

namespace CategoryTheory

namespace TimesBNat

variable (C : Type u) [Category.{v} C]

/-- The functor $`X \mapsto X \times \mathbb{N}` from set-valued functors on {lean}`C` to set-valued
functors on $`C \times B\mathbb{N}`: $`(X \times \mathbb{N})(c, *)` is $`X(c) \times \mathbb{N}`, a
morphism $`f` of {lean}`C` acting on the first factor through $`X(f)` and $`k \in \mathbb{N}` acting
on the second factor by translation $`n \mapsto n + k`. -/
@[expose]
def prodNat : (C ⥤ Type w) ⥤ TimesBNat C ⥤ Type w where
  obj X :=
    { obj c := X.obj c.1 × ℕ
      map {c d} f := ↾fun p ↦ (X.map f.1 p.1, p.2 + Multiplicative.toAdd f.2)
      map_id c := by
        ext p
        · simp
        · simp [SingleObj.id_as_one]
      map_comp f g := by
        ext p
        · simp
        · -- Composition in `Bℕ` is multiplication in `Multiplicative ℕ`, that is, addition in `ℕ`.
          simp only [prod_comp, map_comp, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
            TypeCat.Fun.coe_mk]
          rw [SingleObj.comp_as_mul, toAdd_mul]
          ring }
  map φ :=
    { app c := ↾fun p ↦ (φ.app c.1 p.1, p.2)
      naturality c d f := by
        ext p
        · simp [NatTrans.naturality_apply]
        · simp }

variable {C}

@[simp]
lemma prodNat_obj_obj (X : C ⥤ Type w) (c : TimesBNat C) :
    ((prodNat C).obj X).obj c = (X.obj c.1 × ℕ) :=
  (rfl)

/-- $`X \times \mathbb{N}` acts on $`(x, k)` through {lean}`X` and by translation of {lean}`k`. Not
a {tactic}`simp` lemma, as are none of the lemmas below evaluating maps of $`X \times \mathbb{N}` on
elements: {tactic}`simp` rewrites the types in their left-hand sides. -/
lemma prodNat_obj_map_apply (X : C ⥤ Type w) {c d : TimesBNat C} (f : c ⟶ d) (x : X.obj c.1)
    (k : ℕ) :
    ((prodNat C).obj X).map f ((x, k) : ((prodNat C).obj X).obj c) =
      ((X.map f.1 x, k + Multiplicative.toAdd (α := ℕ) f.2) : ((prodNat C).obj X).obj d) :=
  (rfl)

/-- $`\varphi \times \mathbb{N}` acts on $`(x, k)` through {lean}`φ`. -/
lemma prodNat_map_app_apply {X X' : C ⥤ Type w} (φ : X ⟶ X') (c : TimesBNat C) (x : X.obj c.1)
    (k : ℕ) :
    ((prodNat C).map φ).app c ((x, k) : ((prodNat C).obj X).obj c) =
      ((φ.app c.1 x, k) : ((prodNat C).obj X').obj c) :=
  (rfl)

/-- The projection $`X \times \mathbb{N} \longrightarrow X`, with {lean}`X` read on
$`C \times B\mathbb{N}` through {lean}`proj C` ($`\mathbb{N}` acting trivially). -/
def prodNatFst (X : C ⥤ Type w) : (prodNat C).obj X ⟶ proj C ⋙ X where
  app _ := ↾fun p ↦ p.1

/-- The projection sends $`(x, k)` to {lean}`x`. -/
lemma prodNatFst_app_apply (X : C ⥤ Type w) (c : TimesBNat C) (x : X.obj c.1) (k : ℕ) :
    (prodNatFst X).app c ((x, k) : ((prodNat C).obj X).obj c) = x :=
  (rfl)

/-- The projection $`X \times \mathbb{N} \longrightarrow X` is natural in {lean}`X`. -/
@[reassoc]
lemma prodNat_map_comp_prodNatFst {X X' : C ⥤ Type w} (φ : X ⟶ X') :
    (prodNat C).map φ ≫ prodNatFst X' = prodNatFst X ≫ (proj C).whiskerLeft φ :=
  NatTrans.ext (funext fun _ ↦ rfl)

/-- The free abelian functor on $`X \times \mathbb{N}` is the induced functor
$`\operatorname{ind} \mathbb{Z}[X] = (\mathbb{N} \to_0 \mathbb{Z}[X])`, the generator of
$`(x, k)` corresponding to the coefficient {name}`Finsupp.single` applied to $`k` and $`x`.
-/
noncomputable def prodNatCompFreeIso (X : C ⥤ Type w) :
    (prodNat C).obj X ⋙ AddCommGrpCat.free ≅ (ind C).obj (X ⋙ AddCommGrpCat.free) :=
  NatIso.ofComponents (fun c ↦ AddEquiv.toAddCommGrpIso
    (AddMonoidHom.toAddEquiv (M := FreeAddCommGroup (X.obj c.1 × ℕ))
      (N := ℕ →₀ FreeAddCommGroup (X.obj c.1))
      (FreeAddCommGroup.lift fun p : X.obj c.1 × ℕ ↦ Finsupp.single p.2 (FreeAddCommGroup.of p.1))
      (Finsupp.liftAddHom fun k ↦ FreeAddCommGroup.map (·, k))
      (by ext; simp) (Finsupp.addHom_ext' fun k ↦ by ext; simp)))
    (fun {c d} f ↦ AddCommGrpCat.hom_ext
      -- The components are homomorphisms of free abelian groups and of finitely supported
      -- functions; `show` states naturality on these underlying types, where `simp` applies.
      (show (FreeAddCommGroup.lift fun p : X.obj d.1 × ℕ ↦
            Finsupp.single p.2 (FreeAddCommGroup.of p.1)).comp
          (FreeAddCommGroup.map fun p : X.obj c.1 × ℕ ↦
            (X.map f.1 p.1, p.2 + Multiplicative.toAdd f.2)) =
        ((Finsupp.mapDomain.addMonoidHom (· + Multiplicative.toAdd f.2)).comp
          (Finsupp.mapRange.addMonoidHom (FreeAddCommGroup.map (X.map f.1)))).comp
          (FreeAddCommGroup.lift fun p : X.obj c.1 × ℕ ↦
            Finsupp.single p.2 (FreeAddCommGroup.of p.1)) from by ext; simp))

/-- The generator of $`(x, k)` corresponds to the coefficient {name}`Finsupp.single` applied to $`k`
and $`x`. -/
lemma prodNatCompFreeIso_hom_app_of (X : C ⥤ Type w) (c : TimesBNat C) (x : X.obj c.1) (k : ℕ) :
    (prodNatCompFreeIso X).hom.app c (FreeAddCommGroup.of (x, k)) =
      (Finsupp.single k (FreeAddCommGroup.of x) : ((ind C).obj (X ⋙ AddCommGrpCat.free)).obj c) :=
  FreeAddCommGroup.lift_apply_of _ _

/-- The coefficient {name}`Finsupp.single` applied to $`k` and $`x` corresponds to the generator of
$`(x, k)`. -/
lemma prodNatCompFreeIso_inv_app_single (X : C ⥤ Type w) (c : TimesBNat C) (x : X.obj c.1)
    (k : ℕ) :
    (prodNatCompFreeIso X).inv.app c
        (Finsupp.single k (FreeAddCommGroup.of x) : ((ind C).obj (X ⋙ AddCommGrpCat.free)).obj c) =
      FreeAddCommGroup.of (x, k) := by
  rw [← prodNatCompFreeIso_hom_app_of]
  exact ConcreteCategory.congr_hom ((prodNatCompFreeIso X).hom_inv_id_app c) _

/-- Under {name}`prodNatCompFreeIso`, the counit $`\operatorname{indProj}(\mathbb{Z}[X])` becomes
the projection $`X \times \mathbb{N} \longrightarrow X`. -/
@[reassoc]
lemma prodNatCompFreeIso_hom_comp_indProj (X : C ⥤ Type w) :
    (prodNatCompFreeIso X).hom ≫ indProj (X ⋙ AddCommGrpCat.free) =
      whiskerRight (prodNatFst X) AddCommGrpCat.free :=
  NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext
    -- The components are homomorphisms out of a free abelian group; `show` states the identity on
    -- these underlying types, where it is checked on the generator of `(x, k)`, which goes to
    -- `single k x` and then to the generator of `x`.
    (show ((indProj (X ⋙ AddCommGrpCat.free)).app c).hom.comp
        (FreeAddCommGroup.lift fun p : X.obj c.1 × ℕ ↦
          Finsupp.single p.2 (FreeAddCommGroup.of p.1)) =
      FreeAddCommGroup.map fun p : X.obj c.1 × ℕ ↦ p.1 from by
      ext ⟨x, k⟩
      rw [AddMonoidHom.comp_apply]
      exact (congrArg ((indProj (X ⋙ AddCommGrpCat.free)).app c).hom
        (FreeAddCommGroup.lift_apply_of _ (x, k))).trans
        ((indProj_app_single _ c k _).trans (FreeAddCommGroup.map_of_apply _).symm)))

/-- A map {lean}`a : Y ⟶ proj ⋙ U` from a functor {lean}`Y : TimesBNat C ⥤ Type w` to a functor
{lean}`U : C ⥤ Type w`, read on $`C \times B\mathbb{N}` with $`\mathbb{N}` acting trivially, is a
_line_ for the coefficients {lean}`F : C ⥤ AddCommGrpCat` if restriction along {lean}`proj C`
followed by pull-back along $`\mathbb{Z}[a]`,
$`\operatorname{Ext}^n(\mathbb{Z}[U], F) \longrightarrow \operatorname{Ext}^n(\mathbb{Z}[Y], F \circ \operatorname{proj})`,
is bijective for every $`n`, the left side computed on {lean}`C` and the right side on
$`C \times B\mathbb{N}`. -/
def IsLineFor [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})]
    (F : C ⥤ AddCommGrpCat.{w}) {Y : TimesBNat C ⥤ Type w} {U : C ⥤ Type w}
    (a : Y ⟶ proj C ⋙ U) : Prop :=
  IsExtComparisonBijective.{t, t'} (N := U ⋙ AddCommGrpCat.free) (proj C) (𝟙 (proj C ⋙ F))
    (whiskerRight a AddCommGrpCat.free)

/-- {lean}`a` is a line exactly when its comparison maps along {lean}`proj C` are bijective. -/
lemma isLineFor_iff [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})] (F : C ⥤ AddCommGrpCat.{w})
    {Y : TimesBNat C ⥤ Type w} {U : C ⥤ Type w} (a : Y ⟶ proj C ⋙ U) :
    IsLineFor.{t, t'} F a ↔ IsExtComparisonBijective.{t, t'} (N := U ⋙ AddCommGrpCat.free)
      (proj C) (𝟙 (proj C ⋙ F)) (whiskerRight a AddCommGrpCat.free) :=
  Iff.rfl

/-- *The projection $`X \times \mathbb{N} \longrightarrow X` is a line* for every coefficient
functor. -/
theorem isLineFor_prodNatFst [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})] (F : C ⥤ AddCommGrpCat.{w})
    (X : C ⥤ Type w) : IsLineFor.{t, t'} F (prodNatFst X) := by
  -- The comparison along the projection is the one along `indProj ℤ[X]` (Shapiro's lemma)
  -- composed with the one along the isomorphism `ℤ[X × ℕ] ≅ ind ℤ[X]`.
  have h := (isExtComparisonBijective_indProj.{t, t'} (X ⋙ AddCommGrpCat.free) F).comp
    (isExtComparisonBijective_id_of_isIso.{t'} (𝟙 (proj C ⋙ F)) (prodNatCompFreeIso X).hom)
  -- Whiskering on the left by `𝟭` is the identity by definition.
  have hα : (prodNatCompFreeIso X).hom ≫
      (𝟭 (TimesBNat C)).whiskerLeft (indProj (X ⋙ AddCommGrpCat.free)) =
        whiskerRight (prodNatFst X) AddCommGrpCat.free :=
    prodNatCompFreeIso_hom_comp_indProj X
  rw [hα] at h
  -- `𝟭 ⋙ proj C` is `proj C` and `𝟙 ≫ 𝟙` is `𝟙` by definition; `rw` cannot rewrite them, since
  -- the composite functor occurs in the types of the coefficient maps.
  exact h

end TimesBNat

end CategoryTheory
