/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Category.CommAlgCat.AffineSpace
import TauCeti.Algebra.Category.CommAlgCat.Quotient

set_option doc.verso true

/-!
# Equations cutting out loci of functors on commutative algebras

Let $`k` be a commutative ring and $`X : \mathrm{CommAlgCat}(k) \longrightarrow \mathrm{Type}` a
functor on commutative $`k`-algebras. Given a property $`P` of points of $`X`, the subfunctor
{forward}`CategoryTheory.Functor.fieldLocus` of $`X` and $`P` collects the points whose
specializations to every field satisfy $`P`, and {forward}`CategoryTheory.Functor.CutsOutLocus`
expresses that a family of equations $`f : \iota \to R` cuts out $`P` at $`x \in X(R)` (a
morphism $`\alpha : R \longrightarrow C` kills every $`f(i)` if and only if $`X(\alpha)(x)`
satisfies $`P`).

The main result
{forward}`CategoryTheory.Functor.CutsOutLocus.preimage_fieldLocus_not`
shows that equations cutting out $`P` at $`x` identify the fieldwise complement of $`P` with the
unimodular locus of the equation tuple $`f` in affine space, compatibly with base change
({forward}`CategoryTheory.Functor.CutsOutLocus.map`). Together with
{module}`TauCeti.Algebra.Category.CommAlgCat.AffineSpace`, this provides the functorial setup for
Grothendieck-symbol and point-class constructions.

## Main definitions

* {forward}`CategoryTheory.Functor.fieldLocus`: the subfunctor of $`X` of points whose image in
  $`X(K)` satisfies $`P` for every morphism to a field $`K`.
* {forward}`CategoryTheory.Functor.CutsOutLocus`: the predicate that a family $`f : \iota \to R`
  cuts out $`P` at $`x \in X(R)`.

## Main results

* {forward}`CategoryTheory.Functor.mem_fieldLocus_iff` and
  {forward}`CategoryTheory.Functor.cutsOutLocus_iff`: characterizations of
  {forward}`CategoryTheory.Functor.fieldLocus` and {forward}`CategoryTheory.Functor.CutsOutLocus`.
* {forward}`CategoryTheory.Functor.CutsOutLocus.map`: cutting out a locus is preserved under base
  change.
* {forward}`CategoryTheory.Functor.CutsOutLocus.preimage_fieldLocus_not`: the pullback of the
  fieldwise complement of $`P` along $`x` equals the pullback of
  {name}`TauCeti.CommAlgCat.unimodular` along $`g`.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, files
  [src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean][GS]
  ([New.Variety.CutsOutLocus][GS-82],
  [New.Variety.CutsOutLocus.preimage\_fieldLocus\_not][GS-115]) and
  [src/Lib/General/Geometry/EtaleCharts.lean][EC] ([New.Variety.fieldLocus][EC-102]);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary commutative base
  rings, index types, and universes.

[GS]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean
[GS-82]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean#L82
[GS-115]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean#L115
[EC]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Geometry/EtaleCharts.lean
[EC-102]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Geometry/EtaleCharts.lean#L102
-/

public section

open CategoryTheory TauCeti.CommAlgCat TauCeti.FunctorOfPoints

universe u v w w'

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k]

/-- The subfunctor of {lean}`X` of points whose image in $`X(K)` satisfies {lean}`P` for every
morphism $`\varphi : A \longrightarrow K` to a field $`K`. -/
def fieldLocus (X : CommAlgCat.{w} k ⥤ Type w')
    (P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop) : Subfunctor X where
  obj A := {x | ∀ (K : CommAlgCat.{w} k) (φ : A ⟶ K), IsField K → P K (X.map φ x)}
  map f _ hx K φ hK := by
    rw [← Functor.map_comp_apply]
    exact hx K (f ≫ φ) hK

/-- Membership in {name}`fieldLocus`. -/
@[simp]
lemma mem_fieldLocus_iff {X : CommAlgCat.{w} k ⥤ Type w'}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {A : CommAlgCat.{w} k} {x : X.obj A} :
    x ∈ (X.fieldLocus P).obj A ↔
      ∀ (K : CommAlgCat.{w} k) (φ : A ⟶ K), IsField K → P K (X.map φ x) := by
  rfl

/-- A family $`f : \iota \to R` _cuts out_ the locus {lean}`P` at $`x \in X(R)` if a
{lean}`k`-algebra morphism $`\alpha : R \longrightarrow C` kills every $`f(i)` if and only if
{lean}`X.map` applied to α and {lean}`x` satisfies {lean}`P`. -/
def CutsOutLocus (X : CommAlgCat.{w} k ⥤ Type w')
    (P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop) {R : CommAlgCat.{w} k}
    (x : X.obj R) {ι : Type v} (f : ι → R) : Prop :=
  ∀ (C : CommAlgCat.{w} k) (α : R ⟶ C),
    Ideal.span (Set.range f) ≤ RingHom.ker (α.hom : R →+* C) ↔ P C (X.map α x)

/-- Characterization of {name}`CutsOutLocus` in terms of coordinatewise vanishing of the equations.
-/
lemma cutsOutLocus_iff {X : CommAlgCat.{w} k ⥤ Type w'}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {R : CommAlgCat.{w} k}
    {x : X.obj R} {ι : Type v} {f : ι → R} :
    X.CutsOutLocus P x f ↔
      ∀ (C : CommAlgCat.{w} k) (α : R ⟶ C),
        (∀ i, α.hom (f i) = 0) ↔ P C (X.map α x) := by
  simp [CutsOutLocus, Ideal.span_le, Set.range_subset_iff]

/-- Cutting out a locus is preserved under base change along any morphism
$`\beta : R \longrightarrow S`. -/
lemma CutsOutLocus.map {X : CommAlgCat.{w} k ⥤ Type w'}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {R S : CommAlgCat.{w} k}
    {x : X.obj R} {ι : Type v} {f : ι → R} (hf : X.CutsOutLocus P x f) (β : R ⟶ S) :
    X.CutsOutLocus P (X.map β x) (β.hom ∘ f) := by
  rw [cutsOutLocus_iff]
  intro C α
  simpa [CommAlgCat.hom_comp] using cutsOutLocus_iff.mp hf C (β ≫ α)

/-- If $`g : \iota \to R` cuts out {lean}`P` at $`x \in X(R)`, then the preimage along {lean}`x` of
the field locus where {lean}`P` fails equals the preimage along {lean}`g` of the unimodular
subfunctor of affine space. -/
lemma CutsOutLocus.preimage_fieldLocus_not {X : CommAlgCat.{w} k ⥤ Type (max v w)}
    {P : ∀ (K : CommAlgCat.{w} k), X.obj K → Prop} {R : CommAlgCat.{w} k}
    {x : X.obj R} {ι : Type v} {g : ι → R} (h : X.CutsOutLocus P x g) :
    (X.fieldLocus fun K y ↦ ¬ P K y).preimage (uliftCoyonedaEquiv.symm x) =
      (unimodular.{u, v, w} k ι).preimage (uliftCoyonedaEquiv.symm g) := by
  ext C ⟨φ⟩
  have h_left : ⟨φ⟩ ∈ ((X.fieldLocus fun K y ↦ ¬ P K y).preimage
      (uliftCoyonedaEquiv.symm x)).obj C ↔
      ∀ (K : CommAlgCat.{w} k) (ψ : C ⟶ K), IsField K →
        ¬ Ideal.span (Set.range g) ≤ RingHom.ker ((φ ≫ ψ).hom : R →+* K) := by
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, mem_fieldLocus_iff,
      uliftCoyonedaEquiv_symm_apply_app x C, TypeCat.ofHom_apply, ← Functor.map_comp_apply,
      ← h _ _]
  have h_right : ⟨φ⟩ ∈ ((unimodular.{u, v, w} k ι).preimage
      (uliftCoyonedaEquiv.symm g)).obj C ↔
      (Ideal.span (Set.range g)).map (φ.hom : R →+* C) = ⊤ := by
    -- Retype `g` along `opOp_comp_affineSpaceFunctor_obj` so `uliftCoyonedaEquiv_symm_apply_app`
    -- applies directly.
    let g' : (opOp (CommAlgCat.{w} k) ⋙ affineSpaceFunctor.{u, v, w} k ι).obj R := g
    rw [Subfunctor.preimage_obj, Set.mem_preimage, uliftCoyonedaEquiv_symm_apply_app g' C]
    simp only [TypeCat.ofHom_apply, Ideal.map_span, RingHom.coe_coe, ← Set.range_comp]
    exact mem_unimodular_iff k (v := φ.hom ∘ g)
  rw [h_left, h_right, Ideal.map_eq_top_iff_forall_isField_not_le_ker]

end CategoryTheory.Functor
