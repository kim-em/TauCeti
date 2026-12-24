/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.HomComplex
public import TauCeti.CategoryTheory.DG.HomComplexData
import scripts.DocRoles

set_option doc.verso true

/-!
# The differential graded category of a unital $`A_\infty` category with $`m_3 = 0`

An $`A_\infty` category $`\mathcal{C}` on a graded linear quiver $`C` over a commutative ring $`R`
has Hom complexes {name}`TauCeti.AInfinityCategory.homComplex` of 𝒞, $`X` and $`Y`, whose
differential is $`m_1`. The composition $`m_2(g, f) = g \circ f` satisfies the Leibniz rule
$`d(g \circ f) = d(g) \circ f + (-1)^{|g|} g \circ d(f)`, and when the ternary operation vanishes
the arity-three Stasheff identity says that it is associative
({name}`TauCeti.AInfinityCategory.comp_assoc_of_m_three_eq_zero`). A family $`e` of degree-zero
two-sided identities for $`m_2` makes it unital. These are exactly the axioms of a differential
graded category in Keller's factor order, so such an $`A_\infty` category with $`m_3 = 0` determines
a differential graded category on a copy {forward}`TauCeti.AInfinityCategory.AsDGCategory` of its
objects. A strict unit
({name (scope := "TauCeti.CategoryTheory.AInfinity.Unit")}`TauCeti.AInfinityCategory.StrictUnit`)
supplies such a family; its conditions on the operations of arity other than two are not needed.

Composition in a {name}`TauCeti.DGCategory` is in Mathlib's enriched factor order,
$`\operatorname{dgComp}(f, g)` being $`f` followed by $`g`. The two orders differ by the Koszul
sign: for $`f` of degree $`p` and $`g` of degree $`q`,
$`\operatorname{dgComp}(f, g) = (-1)^{p q} \cdot (g \circ f)`.

This is the converse construction to
{name (scope := "TauCeti.CategoryTheory.AInfinity.DG.Basic")}`TauCeti.DGCategory.toAInfinityCategory`,
which views a differential graded category as a strictly unital $`A_\infty` category whose
operations of arity at least three vanish
({name (scope := "TauCeti.CategoryTheory.AInfinity.DG.Basic")}`TauCeti.DGCategory.strictUnit_toAInfinityCategory`).
The hypothesis used here is only $`m_3 = 0`: the operations of arity at least four play no role in a
differential graded category.

The objects are wrapped in the structure {forward}`TauCeti.AInfinityCategory.AsDGCategory` rather
than the differential graded category being put on $`C` itself, so that it is not a second structure
on the type of objects of $`\mathcal{C}`: it can then be compared with the differential graded
categories and the $`A_\infty` categories on $`C`.

## Main definitions

* {forward}`TauCeti.AInfinityCategory.toDGCategoryData`: the explicit Hom-complex data of an
  $`A_\infty` category with $`m_3 = 0` and degree-zero identities for $`m_2`.
* {forward}`TauCeti.AInfinityCategory.AsDGCategory`: the objects of the differential graded category
  it determines, which is the instance
  {forward}`TauCeti.AInfinityCategory.instDGCategoryAsDGCategory`.
* {forward}`TauCeti.AInfinityCategory.dgHomEquiv`: its morphisms of degree $`n` are the morphisms of
  degree $`n` of the $`A_\infty` category.

## Main results

* {forward}`TauCeti.AInfinityCategory.dgHomEquiv_dgDifferential`: the differential is $`m_1`.
* {forward}`TauCeti.AInfinityCategory.dgHomEquiv_dgComp`: composition is $`m_2` in the reversed
  order, with the Koszul sign $`(-1)^{p \cdot q}`.
* {forward}`TauCeti.AInfinityCategory.dgHomEquiv_dgId`: the identities are the given identities
  $`e`.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Sections 3.1 and 7.1.
* B. Keller, _Deriving DG categories_, Section 1.
-/

public section

namespace TauCeti

universe u v w

open GradedLinearQuiver

namespace AInfinityCategory

/-! ### Hom complexes -/

section HomComplex

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  (𝒞 : AInfinityCategory R C)

/-- The inclusion of the degree-{lean}`n` term of the Hom complex into the hom module. -/
private noncomputable abbrev homComplexι (X Y : C) (n : ℤ) :
    (𝒞.homComplex X Y).X n →ₗ[R] homModule (R := R) X Y :=
  ((grading (R := R) X Y).piece n).subtype ∘ₗ (𝒞.homComplexXEquiv X Y n).toLinearMap

private theorem homComplexι_mem (X Y : C) (n : ℤ) (f : (𝒞.homComplex X Y).X n) :
    𝒞.homComplexι X Y n f ∈ (grading (R := R) X Y).piece n :=
  (𝒞.homComplexXEquiv X Y n f).property

private theorem homComplexι_injective (X Y : C) (n : ℤ) :
    Function.Injective (𝒞.homComplexι X Y n) :=
  Subtype.val_injective.comp (𝒞.homComplexXEquiv X Y n).injective

/-- Keller-ordered composition $`g \circ f` of homogeneous morphisms, between the terms of the Hom
complexes. -/
private noncomputable def kellerComp {X Y Z : C} (q p n : ℤ) (hn : q + p = n) :
    (𝒞.homComplex Y Z).X q →ₗ[R] (𝒞.homComplex X Y).X p →ₗ[R] (𝒞.homComplex X Z).X n :=
  LinearMap.codRestrict₂ ((𝒞.comp X Y Z).compl₁₂ (𝒞.homComplexι Y Z q) (𝒞.homComplexι X Y p))
    (𝒞.homComplexι X Z n) (𝒞.homComplexι_injective X Z n) fun g f ↦
      ⟨(𝒞.homComplexXEquiv X Z n).symm ⟨_, hn ▸ 𝒞.comp_mem_piece
        (𝒞.homComplexXEquiv Y Z q g).property (𝒞.homComplexXEquiv X Y p f).property⟩, by simp⟩

private theorem homComplexι_kellerComp {X Y Z : C} (q p n : ℤ) (hn : q + p = n)
    (g : (𝒞.homComplex Y Z).X q) (f : (𝒞.homComplex X Y).X p) :
    𝒞.homComplexι X Z n (𝒞.kellerComp q p n hn g f) =
      𝒞.comp X Y Z (𝒞.homComplexι Y Z q g) (𝒞.homComplexι X Y p f) :=
  LinearMap.codRestrict₂_apply _ _ _ _ g f

private theorem homComplexι_d (X Y : C) (n : ℤ) (f : (𝒞.homComplex X Y).X n) :
    𝒞.homComplexι X Y (n + 1) (((𝒞.homComplex X Y).d n (n + 1)).hom f) =
      𝒞.homDifferential X Y (𝒞.homComplexι X Y n f) :=
  𝒞.homComplexXEquiv_d X Y n f

end HomComplex

/-! ### The differential graded category -/

variable {R : Type v} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, v} R C]

/-- The objects of the *differential graded category of an $`A_\infty` category* {lean}`𝒞` with
$`m_3 = 0` and a family {lean}`e` of degree-zero two-sided identities for $`m_2`: a copy of the
objects of {lean}`𝒞`. The differential graded category itself is the instance
{forward}`TauCeti.AInfinityCategory.instDGCategoryAsDGCategory`. For a strict unit
{name (scope := "TauCeti.CategoryTheory.AInfinity.Unit")}`TauCeti.AInfinityCategory.StrictUnit`
for {lean}`e`, this is the structure applied to {lean}`h₃` and the strict unit's fields
{name (scope := "TauCeti.CategoryTheory.AInfinity.Unit")}`StrictUnit.degree_zero`,
{name (scope := "TauCeti.CategoryTheory.AInfinity.Unit")}`StrictUnit.binary_left` and
{name (scope := "TauCeti.CategoryTheory.AInfinity.Unit")}`StrictUnit.binary_right`. The
objects are wrapped, as for {name}`CategoryTheory.Discrete`, so that the differential graded
category is not a second structure on {lean}`C` itself. -/
@[ext]
structure AsDGCategory (𝒞 : AInfinityCategory R C) {e : ∀ X : C, homModule (R := R) X X}
    (h₃ : 𝒞.m 3 = 0) (he₀ : ∀ X, e X ∈ (grading (R := R) X X).piece 0)
    (hel : ∀ X Y (f : homModule (R := R) X Y), 𝒞.comp X Y Y (e Y) f = f)
    (her : ∀ X Y (f : homModule (R := R) X Y), 𝒞.comp X X Y f (e X) = f) where
  /-- The object of {lean}`𝒞` underlying an object of its differential graded category. -/
  as : C

variable {𝒞 : AInfinityCategory R C} {e : ∀ X : C, homModule (R := R) X X}

/-- The *explicit Hom-complex data* of an $`A_\infty` category with $`m_3 = 0` and a family
{lean}`e` of degree-zero two-sided identities for $`m_2`: the Hom complexes
{name}`TauCeti.AInfinityCategory.homComplex`, Keller-ordered composition $`m_2`, and the identities
{lean}`e`. -/
noncomputable def toDGCategoryData (h₃ : 𝒞.m 3 = 0)
    (he₀ : ∀ X, e X ∈ (grading (R := R) X X).piece 0)
    (hel : ∀ X Y (f : homModule (R := R) X Y), 𝒞.comp X Y Y (e Y) f = f)
    (her : ∀ X Y (f : homModule (R := R) X Y), 𝒞.comp X X Y f (e X) = f) :
    DGCategoryData R (𝒞.AsDGCategory h₃ he₀ hel her) :=
  DGCategoryData.ofKeller (fun X Y ↦ 𝒞.homComplex X.as Y.as)
    (fun q p n hn ↦ 𝒞.kellerComp q p n hn)
    (fun X ↦ (𝒞.homComplexXEquiv X.as X.as 0).symm ⟨e X.as, he₀ X.as⟩)
    (fun {X Y Z q p n} hn g f ↦ 𝒞.homComplexι_injective X.as Z.as (n + 1) <| by
      rw [map_add, map_zsmul_unit, homComplexι_d, homComplexι_kellerComp, homComplexι_kellerComp,
        homComplexι_kellerComp, homComplexι_d, homComplexι_d,
        𝒞.homDifferential_comp (𝒞.homComplexι_mem Y.as Z.as q g),
        negOnePow_smul_eq_negOnePowCast_smul (R := R)])
    (fun {W X Y Z r q p rq qp n} hrq hqp hn k g f ↦ 𝒞.homComplexι_injective W.as Z.as n <| by
      simp only [homComplexι_kellerComp]
      exact 𝒞.comp_assoc_of_m_three_eq_zero h₃ _ _ _)
    (fun {X Y q} g ↦ 𝒞.homComplexι_injective X.as Y.as q <| by
      simp only [homComplexι_kellerComp, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, Submodule.coe_subtype, her])
    (fun {X Y p} f ↦ 𝒞.homComplexι_injective X.as Y.as p <| by
      simp only [homComplexι_kellerComp, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, Submodule.coe_subtype, hel])

variable (h₃ : 𝒞.m 3 = 0) (he₀ : ∀ X, e X ∈ (grading (R := R) X X).piece 0)
  (hel : ∀ X Y (f : homModule (R := R) X Y), 𝒞.comp X Y Y (e Y) f = f)
  (her : ∀ X Y (f : homModule (R := R) X Y), 𝒞.comp X X Y f (e X) = f)

/-- The *differential graded category of an $`A_\infty` category with $`m_3 = 0`* and a family
{lean}`e` of degree-zero two-sided identities for $`m_2`: its Hom complexes are
{name}`TauCeti.AInfinityCategory.homComplex`, with differential $`m_1`, its composition is $`m_2`
converted to Mathlib's enriched factor order with the Koszul sign, and its identities are {lean}`e`.
-/
noncomputable instance : DGCategory R (𝒞.AsDGCategory h₃ he₀ hel her) :=
  (toDGCategoryData h₃ he₀ hel her).toDGCategory

/-- The Hom complexes of the differential graded category are the Hom complexes of the $`A_\infty`
category. -/
@[simp↓]
theorem dgHomComplex_asDGCategory (X Y : 𝒞.AsDGCategory h₃ he₀ hel her) :
    dgHomComplex R X Y = 𝒞.homComplex X.as Y.as :=
  (rfl)

/-- The morphisms of degree {lean}`n` of the differential graded category are the morphisms of
degree {lean}`n` of the $`A_\infty` category. -/
noncomputable def dgHomEquiv (X Y : 𝒞.AsDGCategory h₃ he₀ hel her) (n : ℤ) :
    DGHom R n X Y ≃ₗ[R] grHom R X.as Y.as n :=
  𝒞.homComplexXEquiv X.as Y.as n

/-- *The differential of the differential graded category* is $`m_1`. -/
@[simp↓]
theorem dgHomEquiv_dgDifferential {X Y : 𝒞.AsDGCategory h₃ he₀ hel her} (n : ℤ)
    (f : DGHom R n X Y) :
    (dgHomEquiv h₃ he₀ hel her X Y (n + 1) (dgDifferential R n f) : homModule (R := R) X.as Y.as) =
      𝒞.homDifferential X.as Y.as (dgHomEquiv h₃ he₀ hel her X Y n f) := by
  rw [(toDGCategoryData h₃ he₀ hel her).dgDifferential_toDGCategory n f]
  exact 𝒞.homComplexXEquiv_d X.as Y.as n f

/-- *The composition of the differential graded category* is $`m_2` in the reversed order: for
$`f : X \longrightarrow Y` of degree {lean}`p` and $`g : Y \longrightarrow Z` of degree {lean}`q`,
the enriched composite $`\operatorname{dgComp}(f, g)` is $`g \circ f` up to the Koszul sign
$`(-1)^{p \cdot q}`. -/
@[simp↓]
theorem dgHomEquiv_dgComp {X Y Z : 𝒞.AsDGCategory h₃ he₀ hel her} {p q n : ℤ}
    (f : DGHom R p X Y) (g : DGHom R q Y Z) (h : p + q = n) :
    (dgHomEquiv h₃ he₀ hel her X Z n (dgComp R f g h) : homModule (R := R) X.as Z.as) =
      (p * q).negOnePow • 𝒞.comp X.as Y.as Z.as (dgHomEquiv h₃ he₀ hel her Y Z q g)
        (dgHomEquiv h₃ he₀ hel her X Y p f) := by
  -- `toDGCategoryData` is built by `DGCategoryData.ofKeller`, whose enriched-order composition
  -- is the signed reversed Keller composition by definition (`DGCategoryData.ofKeller_comp`).
  have hcomp : dgComp R f g h = (p * q).negOnePow • 𝒞.kellerComp q p n (by omega) g f :=
    DGCategoryData.dgComp_toDGCategory _ f g h
  rw [hcomp]
  exact (map_zsmul_unit (𝒞.homComplexι X.as Z.as n) _ _).trans
    (congrArg _ (𝒞.homComplexι_kellerComp q p n _ g f))

/-- *The identities of the differential graded category* are the given identities {lean}`e`. -/
@[simp↓]
theorem dgHomEquiv_dgId (X : 𝒞.AsDGCategory h₃ he₀ hel her) :
    (dgHomEquiv h₃ he₀ hel her X X 0 (dgId R X) : homModule (R := R) X.as X.as) = e X.as := by
  -- As for composition, the identity of `ofKeller` data is the given one by definition
  -- (`DGCategoryData.ofKeller_id`).
  have hid : dgId R X = (𝒞.homComplexXEquiv X.as X.as 0).symm ⟨e X.as, he₀ X.as⟩ :=
    DGCategoryData.dgId_toDGCategory _ X
  rw [hid]
  exact congrArg Subtype.val ((𝒞.homComplexXEquiv X.as X.as 0).apply_symm_apply _)

end AInfinityCategory

end TauCeti
