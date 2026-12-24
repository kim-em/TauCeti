/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient sheaf of a product of equivalence relations

Let $`J` be a subcanonical Grothendieck topology on a category $`C` with binary products, and let
$`(t, s)` and $`(t', s')` be equivalence relations on $`U` and on $`U'`. This file shows that the
natural map $`(U \times U')/(R \times R') \longrightarrow U/R \times U'/R'` from the quotient sheaf
of the product pair $`(t \times t', s \times s')` to the product of the two quotient sheaves is an
isomorphism. This is the binary product formula for quotients by equivalence relations, used to form
products of quotients from products of their presentations (Scholze, _Étale cohomology of diamonds_,
proof of Proposition 11.4).

The proof applies {name}`TauCeti.CategoryTheory.quotientSheaf.isIso_desc_of_isKernelPair` to the
product $`\pi \times \pi'` of the two quotient projections. It uses two general facts: a product of
epimorphisms is an epimorphism when epimorphisms are stable under base change, and a product of
pullback squares is a pullback square ({name}`CategoryTheory.IsPullback.prodMap`).

## Main definitions

* {forward}`TauCeti.CategoryTheory.quotientSheaf.prodπ`: the map
  $`h_{U \times U'} \longrightarrow U/R \times U'/R'` sending a point of $`U \times U'` to the pair
  of the classes of its components.
* {forward}`TauCeti.CategoryTheory.quotientSheaf.toProd`: the comparison map
  $`(U \times U')/(R \times R') \longrightarrow U/R \times U'/R'`, the factorisation of
  {forward (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ` through the quotient sheaf.
* {forward}`TauCeti.CategoryTheory.quotientSheaf.prodIso`: the comparison map as an isomorphism, for
  equivalence relations.

## Main results

* {forward}`TauCeti.CategoryTheory.quotientSheaf.π_toProd`:
  {forward (full := TauCeti.CategoryTheory.quotientSheaf.toProd)}`toProd` commutes with the quotient
  projection and {forward (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ`;
  {forward (full := TauCeti.CategoryTheory.quotientSheaf.π_toProd_fst)}`π_toProd_fst` and
  {forward (full := TauCeti.CategoryTheory.quotientSheaf.π_toProd_snd)}`π_toProd_snd` give the two
  components.
* {forward}`TauCeti.CategoryTheory.quotientSheaf.isKernelPair_prodπ`: for equivalence relations, the
  product relation is the kernel pair of
  {forward (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ`.
* {forward}`TauCeti.CategoryTheory.quotientSheaf.isIso_toProd`: for equivalence relations,
  {forward (full := TauCeti.CategoryTheory.quotientSheaf.toProd)}`toProd` is an isomorphism.

## References

* P. Scholze, _Étale cohomology of diamonds_, arXiv:1709.07343 (2017), §11, proof of
  Proposition 11.4.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] (J : GrothendieckTopology C)
  [J.Subcanonical] [HasSheafify J (Type (max v w))] {R R' U U' : C} (s t : R ⟶ U)
  (s' t' : R' ⟶ U')

/-- The map $`h_{U \times U'} \longrightarrow U/R \times U'/R'` sending a point of $`U \times U'` to
the pair of the classes of its two components: the product of the two quotient projections, after
the identification of $`h_{U \times U'}` with $`h_U \times h_{U'}`. -/
noncomputable def quotientSheaf.prodπ :
    J.uliftYoneda.{w}.obj (U ⨯ U') ⟶ quotientSheaf.{w} J s t ⨯ quotientSheaf.{w} J s' t' :=
  prodComparison J.uliftYoneda.{w} U U' ≫
    prod.map (quotientSheaf.π.{w} J s t) (quotientSheaf.π.{w} J s' t')

/-- The definition of {name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ`: the
product of the two quotient projections, after the identification of $`h_{U \times U'}` with
$`h_U \times h_{U'}`. -/
theorem quotientSheaf.prodπ_def :
    quotientSheaf.prodπ.{w} J s t s' t' =
      prodComparison J.uliftYoneda.{w} U U' ≫
        prod.map (quotientSheaf.π.{w} J s t) (quotientSheaf.π.{w} J s' t') :=
  (rfl)

/-- The first component of {name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ` is the
projection onto {lean}`U`, followed by the quotient projection. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.prodπ_fst :
    quotientSheaf.prodπ.{w} J s t s' t' ≫ prod.fst =
      J.uliftYoneda.{w}.map (prod.fst : U ⨯ U' ⟶ U) ≫ quotientSheaf.π.{w} J s t := by
  simp [quotientSheaf.prodπ_def]

/-- The second component of {name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ` is
the projection onto {lean}`U'`, followed by the quotient projection. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.prodπ_snd :
    quotientSheaf.prodπ.{w} J s t s' t' ≫ prod.snd =
      J.uliftYoneda.{w}.map (prod.snd : U ⨯ U' ⟶ U') ≫ quotientSheaf.π.{w} J s' t' := by
  simp [quotientSheaf.prodπ_def]

/-- The map {name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ` is invariant under
the product pair $`(t \times t', s \times s')`. -/
@[reassoc]
theorem quotientSheaf.prodπ_condition :
    J.uliftYoneda.{w}.map (prod.map t t') ≫ quotientSheaf.prodπ.{w} J s t s' t' =
      J.uliftYoneda.{w}.map (prod.map s s') ≫ quotientSheaf.prodπ.{w} J s t s' t' := by
  refine prod.hom_ext ?_ ?_
  · simp only [Category.assoc, quotientSheaf.prodπ_fst, ← Functor.map_comp_assoc, prod.map_fst]
    simp only [Functor.map_comp, Category.assoc, quotientSheaf.condition]
  · simp only [Category.assoc, quotientSheaf.prodπ_snd, ← Functor.map_comp_assoc, prod.map_snd]
    simp only [Functor.map_comp, Category.assoc, quotientSheaf.condition]

/-- The comparison map $`(U \times U')/(R \times R') \longrightarrow U/R \times U'/R'` from the
quotient sheaf of the product pair $`(t \times t', s \times s')` to the product of the quotient
sheaves: the factorisation of {name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ`
through the quotient sheaf. -/
noncomputable def quotientSheaf.toProd :
    quotientSheaf.{w} J (prod.map s s') (prod.map t t') ⟶
      quotientSheaf.{w} J s t ⨯ quotientSheaf.{w} J s' t' :=
  quotientSheaf.desc (quotientSheaf.prodπ.{w} J s t s' t')
    (quotientSheaf.prodπ_condition.{w} J s t s' t')

/-- The comparison map {name (full := TauCeti.CategoryTheory.quotientSheaf.toProd)}`toProd` commutes
with the projections: its composite with the projection onto $`(U \times U')/(R \times R')` is
{name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.π_toProd :
    quotientSheaf.π.{w} J (prod.map s s') (prod.map t t') ≫ quotientSheaf.toProd.{w} J s t s' t' =
      quotientSheaf.prodπ.{w} J s t s' t' :=
  quotientSheaf.π_desc _ _

/-- Along the projection onto $`(U \times U')/(R \times R')`, the first component of
{name (full := TauCeti.CategoryTheory.quotientSheaf.toProd)}`toProd` is the projection onto
{lean}`U`, followed by the quotient projection. -/
@[reassoc]
theorem quotientSheaf.π_toProd_fst :
    quotientSheaf.π.{w} J (prod.map s s') (prod.map t t') ≫
        quotientSheaf.toProd.{w} J s t s' t' ≫ prod.fst =
      J.uliftYoneda.{w}.map (prod.fst : U ⨯ U' ⟶ U) ≫ quotientSheaf.π.{w} J s t := by
  rw [quotientSheaf.π_toProd_assoc, quotientSheaf.prodπ_fst]

/-- Along the projection onto $`(U \times U')/(R \times R')`, the second component of
{name (full := TauCeti.CategoryTheory.quotientSheaf.toProd)}`toProd` is the projection onto
{lean}`U'`, followed by the quotient projection. -/
@[reassoc]
theorem quotientSheaf.π_toProd_snd :
    quotientSheaf.π.{w} J (prod.map s s') (prod.map t t') ≫
        quotientSheaf.toProd.{w} J s t s' t' ≫ prod.snd =
      J.uliftYoneda.{w}.map (prod.snd : U ⨯ U' ⟶ U') ≫ quotientSheaf.π.{w} J s' t' := by
  rw [quotientSheaf.π_toProd_assoc, quotientSheaf.prodπ_snd]

/-- The map {name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ` is an epimorphism of
{lean}`J`-sheaves. -/
instance quotientSheaf.epi_prodπ : Epi (quotientSheaf.prodπ.{w} J s t s' t') := by
  rw [quotientSheaf.prodπ_def]
  infer_instance

/-- For equivalence relations $`(t, s)` on {lean}`U` and $`(t', s')` on {lean}`U'`, the product pair
$`(t \times t', s \times s')` gives the kernel pair
$`h_{R \times R'} \rightrightarrows h_{U \times U'}` of
{name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ`. -/
theorem quotientSheaf.isKernelPair_prodπ [IsEquivalenceRelation t s]
    [IsEquivalenceRelation t' s'] :
    IsKernelPair (quotientSheaf.prodπ.{w} J s t s' t')
      (J.uliftYoneda.{w}.map (prod.map t t')) (J.uliftYoneda.{w}.map (prod.map s s')) := by
  have hk : IsKernelPair (quotientSheaf.π.{w} J s t)
      (J.uliftYoneda.{w}.map t) (J.uliftYoneda.{w}.map s) :=
      quotientSheaf.kernelPair ‹IsEquivalenceRelation t s›
  have hk' : IsKernelPair (quotientSheaf.π.{w} J s' t')
      (J.uliftYoneda.{w}.map t') (J.uliftYoneda.{w}.map s') :=
      quotientSheaf.kernelPair ‹IsEquivalenceRelation t' s'›
  exact IsPullback.of_iso' (IsPullback.prodMap hk hk')
    (asIso (prodComparison J.uliftYoneda.{w} R R')) (asIso (prodComparison J.uliftYoneda.{w} U U'))
    (asIso (prodComparison J.uliftYoneda.{w} U U')) (Iso.refl _)
    (prodComparison_natural J.uliftYoneda.{w} t t').symm
    (prodComparison_natural J.uliftYoneda.{w} s s').symm
    (by simp [quotientSheaf.prodπ_def]) (by simp [quotientSheaf.prodπ_def])

/-- *Binary products of quotient sheaves.* For equivalence relations $`(t, s)` on {lean}`U` and
$`(t', s')` on {lean}`U'`, the natural map
$`(U \times U')/(R \times R') \longrightarrow U/R \times U'/R'` is an isomorphism. -/
instance quotientSheaf.isIso_toProd [IsEquivalenceRelation t s] [IsEquivalenceRelation t' s'] :
    IsIso (quotientSheaf.toProd.{w} J s t s' t') :=
  quotientSheaf.isIso_desc_of_isKernelPair _ (quotientSheaf.isKernelPair_prodπ J s t s' t')

/-- *Binary products of quotient sheaves*, as an isomorphism: for equivalence relations $`(t, s)` on
{lean}`U` and $`(t', s')` on {lean}`U'`, the quotient sheaf $`(U \times U')/(R \times R')` is
$`U/R \times U'/R'`. -/
noncomputable def quotientSheaf.prodIso [IsEquivalenceRelation t s] [IsEquivalenceRelation t' s'] :
    quotientSheaf.{w} J (prod.map s s') (prod.map t t') ≅
      quotientSheaf.{w} J s t ⨯ quotientSheaf.{w} J s' t' :=
  asIso (quotientSheaf.toProd.{w} J s t s' t')

/-- The isomorphism {name}`quotientSheaf.prodIso` is the comparison map
{name}`quotientSheaf.toProd`. -/
@[simp]
theorem quotientSheaf.prodIso_hom [IsEquivalenceRelation t s] [IsEquivalenceRelation t' s'] :
    (quotientSheaf.prodIso.{w} J s t s' t').hom = quotientSheaf.toProd.{w} J s t s' t' :=
  (rfl)

/-- The projection onto $`(U \times U')/(R \times R')`, followed by {name}`quotientSheaf.prodIso`,
is {name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ`. -/
@[reassoc]
theorem quotientSheaf.π_prodIso_hom [IsEquivalenceRelation t s] [IsEquivalenceRelation t' s'] :
    quotientSheaf.π.{w} J (prod.map s s') (prod.map t t') ≫
        (quotientSheaf.prodIso.{w} J s t s' t').hom =
      quotientSheaf.prodπ.{w} J s t s' t' :=
  quotientSheaf.π_toProd J s t s' t'

/-- The map {name (full := TauCeti.CategoryTheory.quotientSheaf.prodπ)}`prodπ`, followed by the
inverse of {name}`quotientSheaf.prodIso`, is the projection onto $`(U \times U')/(R \times R')`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.prodπ_prodIso_inv [IsEquivalenceRelation t s] [IsEquivalenceRelation t' s'] :
    quotientSheaf.prodπ.{w} J s t s' t' ≫ (quotientSheaf.prodIso.{w} J s t s' t').inv =
      quotientSheaf.π.{w} J (prod.map s s') (prod.map t t') :=
  (Iso.comp_inv_eq _).2 (quotientSheaf.π_prodIso_hom J s t s' t').symm

end TauCeti.CategoryTheory
