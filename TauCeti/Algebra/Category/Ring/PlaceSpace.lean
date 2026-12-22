/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import TauCeti.RingTheory.Valuation.FractionGraph
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Spaces of residue places for functors on commutative rings

For a ring homomorphism $`\alpha` from $`D` to $`P`, a _residue place_
({forward}`TauCeti.ResiduePlace` α) is a prime ideal $`q` of $`P` together with a valuation subring
$`O` of $`\kappa(q)` containing $`\alpha(D)`. Given a functor $`Z` from {name}`CommRingCat` to types
and $`z \in Z(\operatorname{prodValuationRing}(\alpha))`, the *space of places*
$`\operatorname{placeSpace}(Z, \alpha, z)` (a functor from {name}`CommRingCat` to types, see
{forward}`TauCeti.ResiduePlace.placeSpace`) sends $`C` to classes of homomorphisms
$`f : \prod O \to C` modulo agreement on $`z` and on all canonical ratios
$`f(\operatorname{numerator}(\alpha, t)) : f(\operatorname{denominator}(\alpha, t))` for $`t : P`.

The space of places of a point is the functor whose properness over the base ring is studied via a
valuative criterion for functors on commutative rings. For a prime ideal $`q` of $`P`, the
subfunctor {forward (full := TauCeti.ResiduePlace.killingPlaces)}`killingPlaces` singles out the
points assigning zero to every element of $`q`, and
{forward (full := TauCeti.ResiduePlace.finiteValueSubring)}`finiteValueSubring` records the subring
of elements of $`\kappa(q)` taking finite values at such a point, which is used to factor local-ring
points through a single residue place.

## Main definitions and results

* {forward}`TauCeti.ResiduePlace`: prime of $`P` with a valuation subring of $`\kappa(q)` containing
  $`\alpha(D)`, with {forward (full := TauCeti.ResiduePlace.prodValuationRing)}`prodValuationRing`,
  {forward (full := TauCeti.ResiduePlace.projHom)}`projHom`,
  {forward (full := TauCeti.ResiduePlace.toFieldProd)}`toFieldProd`,
  {forward (full := TauCeti.ResiduePlace.denominator)}`denominator`, and
  {forward (full := TauCeti.ResiduePlace.numerator)}`numerator`.
* {forward}`TauCeti.ResiduePlace.placeSpaceSetoid`,
  {forward (full := TauCeti.ResiduePlace.placeSpaceSetoid_r)}`placeSpaceSetoid_r`,
  {forward (full := TauCeti.ResiduePlace.placeSpace)}`placeSpace`,
  {forward (full := TauCeti.ResiduePlace.placeSpace_map_mk)}`placeSpace_map_mk`,
  {forward (full := TauCeti.ResiduePlace.placeSpaceMap)}`placeSpaceMap`,
  {forward (full := TauCeti.ResiduePlace.placeSpaceMap_app_mk)}`placeSpaceMap_app_mk`: the
  space-of-places functor and its natural map to $`Z`.
* {forward}`TauCeti.ResiduePlace.placeGraph`,
  {forward (full := TauCeti.ResiduePlace.mem_placeGraph_mk_iff)}`mem_placeGraph_mk_iff`,
  {forward (full := TauCeti.ResiduePlace.placeGraph_unique)}`placeGraph_unique`,
  {forward (full := TauCeti.ResiduePlace.placeGraph_map)}`placeGraph_map`: the subring of finite
  values $`(t, c) \in P \times C`, its characterization, uniqueness, and functoriality.
* {forward}`TauCeti.ResiduePlace.killingPlaces`,
  {forward (full := TauCeti.ResiduePlace.mem_killingPlaces_obj_iff)}`mem_killingPlaces_obj_iff`,
  {forward (full := TauCeti.ResiduePlace.projHom_mem_killingPlaces)}`projHom_mem_killingPlaces`,
  {forward (full := TauCeti.ResiduePlace.finiteValueSubring)}`finiteValueSubring`,
  {forward (full := TauCeti.ResiduePlace.mem_finiteValueSubring)}`mem_finiteValueSubring`,
  {forward (full := TauCeti.ResiduePlace.mem_finiteValueSubring_iff)}`mem_finiteValueSubring_iff`:
  places killing an ideal $`I`, single-place membership, and the finite-value subring in
  $`\kappa(q)` for any prime ideal $`q`.

## Provenance

Mathematically follows the Riemann–Zariski space of places and its use in proper base change:
P. Scholze, _Étale cohomology of diamonds_, Theorem 19.2 and Lemma 19.4, after R. Huber (1993).

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
cf8d57980d503952316f62ee86a46790e7d60e8c, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean)
({forward}`TauCeti.ResiduePlace` (New.Variety.ResiduePlace in the source),
{forward (full := TauCeti.ResiduePlace.prodValuationRing)}`prodValuationRing`,
{forward (full := TauCeti.ResiduePlace.projHom)}`projHom`,
{forward (full := TauCeti.ResiduePlace.toFieldProd)}`toFieldProd`,
{forward (full := TauCeti.ResiduePlace.placeSpace)}`placeSpace`,
{forward (full := TauCeti.ResiduePlace.placeSpaceMap)}`placeSpaceMap`,
{forward (full := TauCeti.ResiduePlace.placeGraph)}`placeGraph`,
{forward (full := TauCeti.ResiduePlace.placeGraph_map)}`placeGraph_map`,
{forward (full := TauCeti.ResiduePlace.placeGraph_unique)}`placeGraph_unique`,
{forward (full := TauCeti.ResiduePlace.killingPlaces)}`killingPlaces`,
{forward (full := TauCeti.ResiduePlace.projHom_mem_killingPlaces)}`projHom_mem_killingPlaces`,
{forward (full := TauCeti.ResiduePlace.finiteValueSubring)}`finiteValueSubring`,
{forward (full := TauCeti.ResiduePlace.mem_finiteValueSubring_iff)}`mem_finiteValueSubring_iff`).
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace TauCeti

/-- For a ring homomorphism {lean}`α : D →+* P`, a residue place is a prime ideal $`q` of {lean}`P`
together with a valuation subring of $`\kappa(q)` containing the image of {lean}`D`. -/
structure ResiduePlace {D P : Type u} [CommRing D] [CommRing P] (α : D →+* P) where
  /-- A prime ideal of {lean}`P`. -/
  prime : PrimeSpectrum P
  /-- A valuation subring of the residue field at
  {name (full := TauCeti.ResiduePlace.prime)}`prime`. -/
  valuationSubring : ValuationSubring prime.asIdeal.ResidueField
  /-- The valuation subring contains the image of {lean}`D` under {lean}`α`. -/
  base_mem (d : D) : algebraMap P prime.asIdeal.ResidueField (α d) ∈ valuationSubring

namespace ResiduePlace

variable {D P : Type u} [CommRing D] [CommRing P]

/-- The product of the valuation subrings over all residue places of {lean}`α : D →+* P`. -/
abbrev prodValuationRing (α : D →+* P) : CommRingCat.{u} :=
  CommRingCat.of (∀ j : ResiduePlace α, j.valuationSubring)

/-- The projection from {lean}`prodValuationRing α` to the valuation subring at a single place
{lean}`j`. -/
abbrev projHom {α : D →+* P} (j : ResiduePlace α) :
    prodValuationRing α ⟶ CommRingCat.of j.valuationSubring :=
  CommRingCat.ofHom (Pi.evalRingHom (fun k : ResiduePlace α ↦ k.valuationSubring) j)

/-- The componentwise inclusion from {lean}`prodValuationRing α` into the product of residue fields
$`\prod_j \kappa(q_j)`, where $`q_j` is the prime of $`j`. -/
def toFieldProd (α : D →+* P) :
    prodValuationRing α ⟶ CommRingCat.of (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) :=
  CommRingCat.ofHom (algebraMap (∀ j : ResiduePlace α, j.valuationSubring)
    (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField))

/-- The underlying ring homomorphism of {lean}`toFieldProd α` is the product {name}`algebraMap`. -/
theorem hom_toFieldProd (α : D →+* P) :
    (toFieldProd α).hom =
      algebraMap (∀ j : ResiduePlace α, j.valuationSubring)
        (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) :=
  CommRingCat.hom_ofHom _

@[simp]
theorem toFieldProd_apply (α : D →+* P) (r : prodValuationRing α) (j : ResiduePlace α) :
    (toFieldProd α).hom r j = (r j : j.prime.asIdeal.ResidueField) := by
  rw [toFieldProd, CommRingCat.hom_ofHom]
  exact ValuationSubring.algebraMap_apply j.valuationSubring (r j)

/-- The canonical denominator of $`t : P` in {lean}`prodValuationRing α`. -/
abbrev denominator (α : D →+* P) (t : P) : prodValuationRing α :=
  fun j ↦ j.valuationSubring.denominator (algebraMap P j.prime.asIdeal.ResidueField t)

/-- The canonical numerator of $`t : P` in {lean}`prodValuationRing α`. -/
abbrev numerator (α : D →+* P) (t : P) : prodValuationRing α :=
  fun j ↦ j.valuationSubring.numerator (algebraMap P j.prime.asIdeal.ResidueField t)

section PlaceSpace

variable (Z : CommRingCat.{u} ⥤ Type v) (α : D →+* P) (z : Z.obj (prodValuationRing α))

/-- Equivalence relation on {lean}`prodValuationRing α ⟶ C` identifying maps with the same image of
{lean}`z` in $`Z(C)` and the same canonical ratios
$`\operatorname{numerator}(\alpha, t) : \operatorname{denominator}(\alpha, t)` for all $`t : P`. -/
def placeSpaceSetoid (C : CommRingCat.{u}) : Setoid (prodValuationRing α ⟶ C) where
  r f g := Z.map f z = Z.map g z ∧
    ∀ t : P, f.hom (numerator α t) * g.hom (denominator α t) =
      g.hom (numerator α t) * f.hom (denominator α t)
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩,
     fun ⟨hz, hr⟩ ↦ ⟨hz.symm, fun t ↦ (hr t).symm⟩,
     fun {f g h} ⟨hz₁, hr₁⟩ ⟨hz₂, hr₂⟩ ↦ ⟨hz₁.trans hz₂, fun t ↦ by
       obtain ⟨a, b, hab⟩ := (TauCeti.ValuationSubring.isCoprime_pi_denominator_numerator
         (fun j : ResiduePlace α ↦ j.valuationSubring)
         (fun j ↦ algebraMap P j.prime.asIdeal.ResidueField t)).map g.hom
       linear_combination
         (f.hom (numerator α t) * h.hom (denominator α t) -
           h.hom (numerator α t) * f.hom (denominator α t)) * (-hab) +
         (a * h.hom (denominator α t) + b * h.hom (numerator α t)) * hr₁ t +
         (a * f.hom (denominator α t) + b * f.hom (numerator α t)) * hr₂ t⟩⟩

@[simp]
theorem placeSpaceSetoid_r {C : CommRingCat.{u}} (f g : prodValuationRing α ⟶ C) :
    (placeSpaceSetoid Z α z C).r f g ↔
      Z.map f z = Z.map g z ∧
      ∀ t : P, f.hom (numerator α t) * g.hom (denominator α t) =
        g.hom (numerator α t) * f.hom (denominator α t) :=
  Iff.rfl

/-- The space of places of {lean}`z : Z.obj (prodValuationRing α)`: on $`C`, the quotient of
the morphisms from {lean}`prodValuationRing α` to $`C` by {lean}`placeSpaceSetoid Z α z` at $`C`. -/
@[expose] def placeSpace : CommRingCat.{u} ⥤ Type u where
  obj C := Quotient (placeSpaceSetoid Z α z C)
  map {C C'} k := TypeCat.ofHom <| Quotient.map (· ≫ k) fun f g h ↦ by
    obtain ⟨hz, hr⟩ := (placeSpaceSetoid_r Z α z f g).mp h
    refine (placeSpaceSetoid_r Z α z (f ≫ k) (g ≫ k)).mpr
      ⟨by simpa [Functor.map_comp] using congrArg (Z.map k) hz, fun t ↦ ?_⟩
    simpa [map_mul] using congrArg k.hom (hr t)
  map_id _ := by
    ext x
    induction x using Quotient.inductionOn with
    | h f => exact congrArg (Quotient.mk _) (Category.comp_id f)
  map_comp _ _ := by
    ext x
    induction x using Quotient.inductionOn with
    | h f => exact congrArg (Quotient.mk _) (Category.assoc f _ _)

@[simp]
theorem placeSpace_map_mk {C C' : CommRingCat.{u}} (k : C ⟶ C') (f : prodValuationRing α ⟶ C) :
    (placeSpace Z α z).map k (Quotient.mk (placeSpaceSetoid Z α z C) f) =
      Quotient.mk (placeSpaceSetoid Z α z C') (f ≫ k) :=
  rfl

/-- The subring of $`P \times C` of pairs $`(t, c)` where {lean}`x` assigns $`t` the finite value
$`c`. -/
def placeGraph {C : CommRingCat.{u}} (x : (placeSpace Z α z).obj C) : Subring (P × C) :=
  Quotient.lift
    (fun f : prodValuationRing α ⟶ C ↦
      (TauCeti.ValuationSubring.fractionGraph
        (fun j : ResiduePlace α ↦ j.valuationSubring) f.hom).comap
        ((RingHom.pi fun j : ResiduePlace α ↦
          algebraMap P j.prime.asIdeal.ResidueField).prodMap (RingHom.id C)))
    (fun f g h ↦ by
      ext ⟨t, c⟩
      exact TauCeti.ValuationSubring.mem_fractionGraph_iff_of_mul_eq
        (fun j : ResiduePlace α ↦ j.valuationSubring)
        (((placeSpaceSetoid_r Z α z f g).mp h).right t))
    x

/-- A pair $`(t, c)` lies in {lean}`placeGraph Z α z ⟦f⟧` iff
{lean}`f (numerator α t) = f (denominator α t) * c`. -/
@[simp]
theorem mem_placeGraph_mk_iff {C : CommRingCat.{u}} (f : prodValuationRing α ⟶ C) {t : P} {c : C} :
    (t, c) ∈ placeGraph Z α z (Quotient.mk (placeSpaceSetoid Z α z C) f) ↔
      f.hom (numerator α t) = f.hom (denominator α t) * c :=
  TauCeti.ValuationSubring.mem_fractionGraph_iff
    (fun j : ResiduePlace α ↦ j.valuationSubring) f.hom

/-- A point of {name}`placeSpace` assigns each $`t : P` at most one finite value. -/
theorem placeGraph_unique {C : CommRingCat.{u}} {x : (placeSpace Z α z).obj C} {t : P} {c d : C}
    (hc : (t, c) ∈ placeGraph Z α z x) (hd : (t, d) ∈ placeGraph Z α z x) : c = d := by
  induction x using Quotient.inductionOn with
  | h f =>
    exact TauCeti.ValuationSubring.eq_of_mem_fractionGraph
      (fun j : ResiduePlace α ↦ j.valuationSubring) hc hd

/-- Functoriality of {name}`placeGraph`: pushing {lean}`x` along $`k : C \longrightarrow C'` sends
{lean}`c` to {lean}`k c`. -/
theorem placeGraph_map {C C' : CommRingCat.{u}} (k : C ⟶ C') {x : (placeSpace Z α z).obj C}
    {t : P} {c : C} (h : (t, c) ∈ placeGraph Z α z x) :
    (t, k c) ∈ placeGraph Z α z ((placeSpace Z α z).map k x) := by
  induction x using Quotient.inductionOn with
  | h f =>
    exact TauCeti.ValuationSubring.mem_fractionGraph_comp
      (fun j : ResiduePlace α ↦ j.valuationSubring) k.hom h

/-- The subfunctor of {lean}`placeSpace Z α z` of points assigning $`0` to every element of
{lean}`I`. -/
def killingPlaces (I : Ideal P) : Subfunctor (placeSpace Z α z) where
  obj _ := {x | ∀ t ∈ I, (t, 0) ∈ placeGraph Z α z x}
  map k _ hx t ht := by simpa using placeGraph_map Z α z k (hx t ht)

/-- A point {lean}`x` lies in {lean}`(killingPlaces Z α z I).obj C` iff {lean}`x` assigns $`0` to
every element of {lean}`I`. -/
@[simp]
theorem mem_killingPlaces_obj_iff {I : Ideal P} {C : CommRingCat.{u}}
    {x : (placeSpace Z α z).obj C} :
    x ∈ (killingPlaces Z α z I).obj C ↔ ∀ t ∈ I, (t, 0) ∈ placeGraph Z α z x :=
  Iff.rfl

/-- A point factoring through a single residue place {lean}`j` kills {lean}`j.prime.asIdeal`. -/
theorem projHom_mem_killingPlaces (j : ResiduePlace α) {C : CommRingCat.{u}}
    (φ : CommRingCat.of j.valuationSubring ⟶ C) :
    Quotient.mk (placeSpaceSetoid Z α z C) (projHom j ≫ φ) ∈
      (killingPlaces Z α z j.prime.asIdeal).obj C := by
  refine (mem_killingPlaces_obj_iff Z α z).mpr fun t ht ↦ ?_
  rw [mem_placeGraph_mk_iff]
  have ht0 : algebraMap P j.prime.asIdeal.ResidueField t = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr ht
  have hnum : numerator α t j = 0 := Subtype.ext (by simp [numerator, ht0])
  simp [projHom, hnum]

/-- For a prime ideal {lean}`q` of {lean}`P` and a point {lean}`y` killing {lean}`q`, the subring of
$`\kappa(q)` formed by residues of elements $`t : P` that have a finite value at {lean}`y`. -/
def finiteValueSubring (q : Ideal P) [q.IsPrime] {C : CommRingCat.{u}}
    (y : (killingPlaces Z α z q).toFunctor.obj C) : Subring q.ResidueField :=
  (((algebraMap P q.ResidueField).comp (RingHom.fst P C)).domRestrict
    (placeGraph Z α z y.val)).range

/-- An element $`x : \kappa(q)` lies in {lean}`finiteValueSubring Z α z q y` iff it is the residue
of some $`t : P` that has a finite value at {lean}`y`. -/
@[simp]
theorem mem_finiteValueSubring {q : Ideal P} [q.IsPrime] {C : CommRingCat.{u}}
    {y : (killingPlaces Z α z q).toFunctor.obj C} {x : q.ResidueField} :
    x ∈ finiteValueSubring Z α z q y ↔
      ∃ t c, (t, c) ∈ placeGraph Z α z y.val ∧ algebraMap P q.ResidueField t = x := by
  simp only [finiteValueSubring, RingHom.mem_range, Subtype.exists, Prod.exists,
    RingHom.domRestrict_apply, RingHom.coe_comp, Function.comp_apply, RingHom.coe_fst,
    exists_prop]

/-- For a prime ideal {lean}`q` of {lean}`P` and {lean}`⟦f⟧` killing {lean}`q`, the residue of
$`t : P` in $`\kappa(q)` lies in {name}`finiteValueSubring` iff {lean}`f (denominator α t)` is a
unit. -/
@[simp high]
theorem mem_finiteValueSubring_iff (q : Ideal P) [q.IsPrime] {C : CommRingCat.{u}}
    (f : prodValuationRing α ⟶ C)
    (hf : Quotient.mk (placeSpaceSetoid Z α z C) f ∈ (killingPlaces Z α z q).obj C) (t : P) :
    algebraMap P q.ResidueField t ∈
      finiteValueSubring Z α z q ⟨Quotient.mk (placeSpaceSetoid Z α z C) f, hf⟩ ↔
      IsUnit (f.hom (denominator α t)) := by
  rw [mem_finiteValueSubring]
  constructor
  · rintro ⟨u, c, huc, hu⟩
    have hdiff : t - u ∈ q :=
      Ideal.algebraMap_residueField_eq_zero.mp (by rw [map_sub, hu, sub_self])
    have htc : (t, c) ∈ placeGraph Z α z (Quotient.mk (placeSpaceSetoid Z α z C) f) := by
      simpa using add_mem huc ((mem_killingPlaces_obj_iff Z α z).mp hf (t - u) hdiff)
    exact TauCeti.ValuationSubring.isUnit_map_denominator_of_mem_fractionGraph
      (fun j : ResiduePlace α ↦ j.valuationSubring) htc
  · intro hunit
    obtain ⟨c, hc⟩ := (TauCeti.ValuationSubring.isUnit_map_denominator_iff_dvd_numerator
      (fun j : ResiduePlace α ↦ j.valuationSubring) f.hom
      (fun j ↦ algebraMap P j.prime.asIdeal.ResidueField t)).mp hunit
    exact ⟨t, c, (mem_placeGraph_mk_iff Z α z f).mpr hc, rfl⟩

end PlaceSpace

/-- The natural transformation {lean}`placeSpace Z α z ⟶ Z` sending the class of $`f` to
$`Z(f)(z)`. -/
def placeSpaceMap (Z : CommRingCat.{u} ⥤ Type u) (α : D →+* P)
    (z : Z.obj (prodValuationRing α)) : placeSpace Z α z ⟶ Z where
  app C := TypeCat.ofHom <| Quotient.lift (fun f ↦ Z.map f z) fun f g h ↦
    ((placeSpaceSetoid_r Z α z f g).mp h).left
  naturality _ _ k := by
    ext x
    induction x using Quotient.inductionOn with
    | h f => exact Functor.map_comp_apply Z f k z

@[simp]
theorem placeSpaceMap_app_mk (Z : CommRingCat.{u} ⥤ Type u) (α : D →+* P)
    (z : Z.obj (prodValuationRing α)) {C : CommRingCat.{u}} (f : prodValuationRing α ⟶ C) :
    (placeSpaceMap Z α z).app C (Quotient.mk (placeSpaceSetoid Z α z C) f) = Z.map f z := by
  rfl

end ResiduePlace

end TauCeti
