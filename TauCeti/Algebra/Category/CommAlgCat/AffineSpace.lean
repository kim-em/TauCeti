/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSpace
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Basic
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.Ideal.Maps

set_option doc.verso true

/-!
# Unimodular subfunctor and coordinate appending on affine space

Let $`k` be a commutative ring. Transporting {name}`TauCeti.FunctorOfPoints.affineSpaceFunctor`
along {forward_lean (ns := TauCeti.CommAlgCat)}`CategoryTheory.opOp (CommAlgCat k)` gives affine
space $`\mathbb{A}^\iota` as a covariant functor on
{forward_lean (ns := TauCeti.CommAlgCat)}`CommAlgCat k`. This file defines its punctured
(unimodular) open subfunctor $`\mathbb{A}^\iota \setminus \{0\}`, coordinate appending
$`\mathbb{A}^d \times \mathbb{A}^1 \to \mathbb{A}^{d + 1}`, and its compatibility with unimodular
loci. These provide the functorial building blocks for Grothendieck-symbol and point-class
constructions.

## Main definitions

* {forward}`TauCeti.CommAlgCat.unimodular`: the subfunctor of
  {forward_lean (ns := CategoryTheory)}`opOp (CommAlgCat k) ⋙
  TauCeti.FunctorOfPoints.affineSpaceFunctor k ι`
  consisting of tuples whose entries generate the unit ideal.
* {forward}`TauCeti.CommAlgCat.affineSpaceSnoc`: the natural transformation
  $`\mathbb{A}^d \times \mathbb{A}^1 \to \mathbb{A}^{d + 1}` appending a last coordinate.

## Main results

* {forward}`TauCeti.CommAlgCat.mem_unimodular_iff`,
  {forward}`TauCeti.CommAlgCat.unimodular_obj_eq_openSubfunctor_preimage`,
  {forward}`TauCeti.CommAlgCat.affineSpaceSnoc_app_apply`:
  membership, open-subfunctor identification, and evaluation lemmas for
  {forward}`TauCeti.CommAlgCat.unimodular` and {forward}`TauCeti.CommAlgCat.affineSpaceSnoc`.
* {forward}`TauCeti.CommAlgCat.unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc`:
  if either $`v \in \mathbb{A}^d` or $`x \in \mathbb{A}^1` is unimodular, then
  $`(v, x) \in \mathbb{A}^{d + 1}` is unimodular.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, files
  src/Lib/General/Geometry/EtaleCharts.lean (the source's unimodular locus) and
  src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean (the source's coordinate-appending map on
  affine space and its lemma that a unimodular factor makes the appended tuple unimodular);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary commutative base
  rings, index types, and universes.
-/

public section

open CategoryTheory CartesianMonoidalCategory TauCeti.FunctorOfPoints
open scoped MonoidalCategory

universe u v w

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- On objects, {lean}`opOp (CommAlgCat k) ⋙ affineSpaceFunctor k ι` evaluates to $`\iota \to A`.
Not {attr}`@[simp]`: {tactic}`simp` already unfolds the composite through {name}`Functor.comp_obj`
and {name}`opOp_obj`. -/
lemma opOp_comp_affineSpaceFunctor_obj (ι : Type v) (A : CommAlgCat.{w} k) :
    (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, v, w} k ι).obj A = (ι → A) :=
  rfl

/-- On morphisms, {lean}`opOp (CommAlgCat k) ⋙ affineSpaceFunctor k ι` acts by postcomposition with
{lean}`φ.hom`. Not {attr}`@[simp]`: {tactic}`simp` already unfolds the composite through
{name}`Functor.comp_map` and {name}`opOp_map`. -/
lemma opOp_comp_affineSpaceFunctor_map_apply {ι : Type v} {A B : CommAlgCat.{w} k}
    (φ : A ⟶ B) (g : ι → A) :
    (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, v, w} k ι).map φ g = φ.hom ∘ g :=
  rfl

/-- The unimodular subfunctor of affine space: tuples whose entries generate the unit ideal. -/
def unimodular (ι : Type v) :
    Subfunctor (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, v, w} k ι) where
  obj A := {v : ι → A | Ideal.span (Set.range v) = ⊤}
  map f _ hv := Ideal.span_range_comp_eq_top f.hom.toRingHom hv

/-- Membership in the unimodular subfunctor of affine space. -/
@[simp]
lemma mem_unimodular_iff {ι : Type v} {A : CommAlgCat.{w} k} {v : ι → A} :
    v ∈ (unimodular.{u, v, w} k ι).obj A ↔ Ideal.span (Set.range v) = ⊤ := by
  rfl

/-- Functorial action of {lean}`(unimodular.{u, v, w} k ι).toFunctor` evaluates coordinatewise via
{lean}`f.hom`. -/
@[simp]
theorem unimodular_toFunctor_map_apply {ι : Type v} {A B : CommAlgCat.{w} k} (f : A ⟶ B)
    (v : (unimodular.{u, v, w} k ι).toFunctor.obj A) (i : ι) :
    (((unimodular.{u, v, w} k ι).toFunctor.map f v).val : ι → B) i =
      f.hom ((v.val : ι → A) i) :=
  rfl

/-- In a single universe $`u`, the {lean}`A`-points of {name}`unimodular` agree with the open
subfunctor $`D((X_i))` of $`\operatorname{Spec} k[X_i]` pulled back along
{name}`affineSpaceFunctorIsoYoneda`. -/
theorem unimodular_obj_eq_openSubfunctor_preimage (ι : Type u) (A : CommAlgCat.{u} k) :
    (unimodular.{u, u, u} k ι).obj A =
      ((openSubfunctor (CommAlgCat.of k (MvPolynomial ι k))
          (Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)))).preimage
        (affineSpaceFunctorIsoYoneda k ι).hom).obj (Opposite.op (Opposite.op A)) := by
  ext v
  simp only [Subfunctor.preimage_obj, Set.mem_preimage, affineSpaceFunctorIsoYoneda_hom_app_apply]
  rw [mem_openSubfunctor_iff, Ideal.map_span, ← Set.range_comp]
  have hcomp : (CommAlgCat.ofHom (MvPolynomial.aeval (R := k) v)).hom ∘ MvPolynomial.X = v :=
    funext (MvPolynomial.aeval_X v)
  rw [RingHom.coe_coe, hcomp]
  exact mem_unimodular_iff k

/-- The natural transformation
$`\mathbb{A}^d \times \mathbb{A}^1 \longrightarrow \mathbb{A}^{d + 1}` appending a last coordinate.
-/
def affineSpaceSnoc (d : ℕ) :
    (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin d)) ⊗
      (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin 1)) ⟶
      opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin (d + 1)) where
  app _ := TypeCat.ofHom fun p ↦ Fin.snoc p.fst (p.snd 0)
  naturality _ _ f := by
    ext ⟨v, x⟩
    -- `⊗` on `CommAlgCat k ⥤ Type _` is pointwise `Prod`, with `⊗ₘ` acting componentwise.
    exact (Fin.comp_snoc f.hom v (x 0)).symm

/-- Action of {name}`affineSpaceSnoc` on a pair of tuples. Not {attr}`@[simp]`: {tactic}`simp`
normalizes the domain and codomain types first. -/
lemma affineSpaceSnoc_app_apply (d : ℕ) (A : CommAlgCat.{w} k)
    (p : (Fin d → A) × (Fin 1 → A)) :
    (affineSpaceSnoc.{u, w} k d).app A p = Fin.snoc p.fst (p.snd 0) := by
  rfl

/-- If either $`v \in \mathbb{A}^d` or $`x \in \mathbb{A}^1` is unimodular, then
$`(v, x) \in \mathbb{A}^{d + 1}` is unimodular. -/
lemma unimodular_preimage_fst_sup_unimodular_preimage_snd_le_preimage_snoc (d : ℕ) :
    (unimodular.{u, 0, w} k (Fin d)).preimage
        (CartesianMonoidalCategory.fst
          (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin d))
          (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin 1))) ⊔
      (unimodular.{u, 0, w} k (Fin 1)).preimage
        (CartesianMonoidalCategory.snd
          (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin d))
          (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, 0, w} k (Fin 1))) ≤
      (unimodular.{u, 0, w} k (Fin (d + 1))).preimage (affineSpaceSnoc k d) := by
  -- `⊗` on `CommAlgCat k ⥤ Type _` is pointwise `Prod`, with `fst`/`snd` acting as
  -- `Prod.fst`/`Prod.snd`.
  have hsnoc {A : Type w} [CommRing A] (v : Fin d → A) (a : A)
      (h : Ideal.span (Set.range v) = ⊤ ∨ Ideal.span {a} = ⊤) :
      Ideal.span (Set.range (Fin.snoc v a)) = ⊤ := by
    rcases h with hv | ha <;> simp [Fin.range_snoc, Ideal.span_insert, *]
  rintro A ⟨v, x⟩ h
  -- Retype `v` and `x` as functions via `opOp_comp_affineSpaceFunctor_obj` for `Fin.snoc` and
  -- `mem_unimodular_iff`.
  simp only [opOp_comp_affineSpaceFunctor_obj] at v x
  simp only [Subfunctor.preimage_obj, Set.mem_preimage]
  refine (mem_unimodular_iff k (v := Fin.snoc v (x 0))).mpr (hsnoc v (x 0) (h.imp ?_ ?_))
  · intro hv
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, Functor.Monoidal.fst_app] at hv
    exact (mem_unimodular_iff k (v := v)).mp hv
  · intro hx
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, Functor.Monoidal.snd_app] at hx
    simpa only [Set.range_unique, Fin.default_eq_zero] using (mem_unimodular_iff k (v := x)).mp hx

end TauCeti.CommAlgCat
