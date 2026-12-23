/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Gluing.Pushout
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.Localization.Away.AdjoinInv
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalization of the projective line in an algebra, glued from two charts

Let $`R` be a commutative ring, $`B` a commutative $`R`-algebra and $`u` a unit of $`B`. The ring
map $`R[t] \to B`, $`t \mapsto u`, gives a morphism
$`\operatorname{Spec} B \longrightarrow \mathbb{P}^1_R`, and since $`u` is a unit, the preimage of
each of the two standard affine charts $`\operatorname{Spec} R[t]` and
$`\operatorname{Spec} R[t^{-1}]` is all of $`\operatorname{Spec} B`. So over these charts the
normalization of $`\mathbb{P}^1_R` in $`\operatorname{Spec} B` is the spectrum of the integral
closure in $`B` of $`R[u]`, respectively $`R[u^{-1}]` (Stacks, Definition 29.54.3 and Lemma
29.54.4). This file builds that scheme directly from its charts. Write

* $`A_0` =
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`projectiveLineNormalization.finiteChart R u`, the
  integral closure of $`R[u]` in $`B`;
* $`A_\infty` =
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`projectiveLineNormalization.infinityChart R u`,
  the integral closure of $`R[u^{-1}]` in $`B`;
* $`A_0\infty` =
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`projectiveLineNormalization.overlapChart R u`,
  the integral closure of $`R[u, u^{-1}]`.

Both $`A_0` and $`A_\infty` lie in $`A_0\infty`, and $`A_0\infty` is the localization of $`A_0` away
from $`u` and of $`A_\infty` away from $`u^{-1}`
({name}`Units.isLocalization_away_integralClosure_adjoin_insert_inv`,
{name}`Units.isLocalization_away_inv_integralClosure_adjoin_insert_inv`). So
$`\operatorname{Spec} A_0\infty` is an open subscheme of $`\operatorname{Spec} A_0` and of
$`\operatorname{Spec} A_\infty`, and
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`projectiveLineNormalization R u` is the pushout of
these two open immersions. It is a quasi-compact scheme over $`\operatorname{Spec} R`, covered by
its two affine charts, which meet exactly in $`\operatorname{Spec} A_0\infty`. When $`B` is a
domain it is an integral scheme, and when moreover $`B` is the fraction field of $`A_0` its
function field is $`B`.

For a one-variable function field $`F` over the fraction field of a Dedekind domain $`R` and a
transcendental $`t \in F`, this is the model $`X_{F,t}` of $`F` over $`\operatorname{Spec} R`
obtained by normalizing $`\mathbb{P}^1_R` in $`F`. The comparison with Mathlib's relative
normalization
{name (scope := "Mathlib.AlgebraicGeometry.Normalization")}`AlgebraicGeometry.Scheme.Hom.normalization`
and the morphism to $`\mathbb{P}^1_R` are not part of this file. Over a field $`k`, with $`B = F` a
function field and $`u = x`, the charts are the affine models of
{name (scope := "TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Basic")}`TauCeti.AlgebraicGeometry.twoChartModel`,
which describes them through holomorphy rings of places; those are not available over a general
base.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization`: the scheme glued from
  $`\operatorname{Spec} A_0` and $`\operatorname{Spec} A_\infty` along
  $`\operatorname{Spec} A_0\infty`.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.ιFinite` and
  {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.ιInfinity`: the two chart open
  immersions.
* the instance making {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization` of $`R` and
  $`u` a scheme over $`\operatorname{Spec} R`, given on each chart by the structure map of the
  integral closure.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.finiteChartSectionsEquiv`,
  {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.infinityChartSectionsEquiv` and
  {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.overlapChartSectionsEquiv`: the
  functions on the two charts and on their intersection are the elements of $`A_0`, $`A_\infty` and
  $`A_0\infty`, compatibly with the inclusions of $`A_0` and $`A_\infty` into $`A_0\infty` and with
  the functions pulled back from $`\operatorname{Spec} R`.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.functionFieldEquiv`: when $`B` is
  a domain and the fraction field of $`A_0`, the $`R`-algebra isomorphism of the function field with
  $`B`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.isPushout`: the charts glue along
  $`\operatorname{Spec} A_0\infty`.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.isPullback`: the charts meet
  exactly in $`\operatorname{Spec} A_0\infty`.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.range_ιFinite_union_range_ιInfinity`:
  the charts cover the scheme.
* the instances
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`CompactSpace (projectiveLineNormalization R u)`
  and, for a domain $`B`,
  {name}`AlgebraicGeometry.IsIntegral` for
  {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization` of $`R` and $`u`.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.functionFieldEquiv_germToFunctionField`:
  the function field isomorphism sends the germ of a function on the finite chart to that element of
  $`A_0 \subseteq B`; its variants
  {forward (full := TauCeti.AlgebraicGeometry.projectiveLineNormalization.functionFieldEquiv_germToFunctionField_infinity)}`functionFieldEquiv_germToFunctionField_infinity`
  and
  {forward (full := TauCeti.AlgebraicGeometry.projectiveLineNormalization.functionFieldEquiv_germToFunctionField_overlap)}`functionFieldEquiv_germToFunctionField_overlap`
  do the same for the chart at infinity and $`A_\infty`, and for the intersection of the charts and
  $`A_0\infty`.

## References

* The Stacks Project, Definition 29.54.3 (035H) and Lemma 29.54.4 (035I): relative normalization
  and its description over affine opens.
* The Stacks Project, Section 10.36 (finite and integral ring extensions): integral closure
  commutes with localization.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry Algebra

namespace TauCeti.AlgebraicGeometry

universe u

variable (R : Type u) {B : Type u} [CommRing R] [CommRing B] [Algebra R B] (u : Bˣ)

namespace projectiveLineNormalization

/-- The finite chart ring $`A_0`: the integral closure of $`R[u]` in {lean}`B`. -/
abbrev finiteChart : Type u := integralClosure (adjoin R {(u : B)}) B

/-- The chart ring at infinity $`A_\infty`: the integral closure of $`R[u^{-1}]` in {lean}`B`. -/
abbrev infinityChart : Type u := integralClosure (adjoin R {((u⁻¹ : Bˣ) : B)}) B

/-- The overlap ring $`A_0\infty`: the integral closure of $`R[u, u^{-1}]` in {lean}`B`. -/
abbrev overlapChart : Type u := integralClosure (adjoin R {(u : B), ((u⁻¹ : Bˣ) : B)}) B

/-- The inclusion $`A_0 \subseteq A_0\infty`: an element integral over $`R[u]` is integral over
$`R[u, u^{-1}]`. -/
def finiteChartRestriction : finiteChart R u →ₐ[R] overlapChart R u where
  toFun x :=
    ⟨x, (u.isIntegral_adjoin_insert_inv_iff).2 ⟨0, by rw [pow_zero, one_mul]; exact x.property⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The inclusion $`A_\infty \subseteq A_0\infty`: an element integral over $`R[u^{-1}]` is integral
over $`R[u, u^{-1}]`. -/
def infinityChartRestriction : infinityChart R u →ₐ[R] overlapChart R u where
  toFun x :=
    ⟨x, (u.isIntegral_adjoin_insert_inv_iff_inv).2 ⟨0, by rw [pow_zero, one_mul]; exact x.property⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem coe_finiteChartRestriction (x : finiteChart R u) :
    (finiteChartRestriction R u x : B) = x :=
  (rfl)

@[simp]
theorem coe_infinityChartRestriction (x : infinityChart R u) :
    (infinityChartRestriction R u x : B) = x :=
  (rfl)

/-- $`A_0\infty` is the localization of $`A_0` away from {lean}`u`, as an $`A_0`-algebra through
{name}`finiteChartRestriction`. -/
theorem isLocalization_away_finiteChartRestriction :
    letI := (finiteChartRestriction R u).toRingHom.toAlgebra
    IsLocalization.Away (u.integralClosureAdjoinGen R) (overlapChart R u) := by
  let := (finiteChartRestriction R u).toRingHom.toAlgebra
  have : IsScalarTower (finiteChart R u) (overlapChart R u) B := .of_algebraMap_eq fun _ ↦ rfl
  exact u.isLocalization_away_integralClosure_adjoin_insert_inv

/-- $`A_0\infty` is the localization of $`A_\infty` away from $`u^{-1}`, as an $`A_\infty`-algebra
through {name}`infinityChartRestriction`. -/
theorem isLocalization_away_infinityChartRestriction :
    letI := (infinityChartRestriction R u).toRingHom.toAlgebra
    IsLocalization.Away (u⁻¹.integralClosureAdjoinGen R) (overlapChart R u) := by
  let := (infinityChartRestriction R u).toRingHom.toAlgebra
  have : IsScalarTower (infinityChart R u) (overlapChart R u) B := .of_algebraMap_eq fun _ ↦ rfl
  exact u.isLocalization_away_inv_integralClosure_adjoin_insert_inv

/-- $`\operatorname{Spec} A_0\infty \to \operatorname{Spec} A_0` is an open immersion: $`A_0\infty`
is the localization of $`A_0` away from {lean}`u`. -/
theorem isOpenImmersion_specMap_finiteChartRestriction :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (finiteChartRestriction R u).toRingHom)) := by
  let := (finiteChartRestriction R u).toRingHom.toAlgebra
  have := isLocalization_away_finiteChartRestriction R u
  exact IsOpenImmersion.of_isLocalization (S := overlapChart R u) (u.integralClosureAdjoinGen R)

/-- $`\operatorname{Spec} A_0\infty \to \operatorname{Spec} A_\infty` is an open immersion:
$`A_0\infty` is the localization of $`A_\infty` away from $`u^{-1}`. -/
theorem isOpenImmersion_specMap_infinityChartRestriction :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom)) := by
  let := (infinityChartRestriction R u).toRingHom.toAlgebra
  have := isLocalization_away_infinityChartRestriction R u
  exact IsOpenImmersion.of_isLocalization (S := overlapChart R u)
    (u⁻¹.integralClosureAdjoinGen R)

end projectiveLineNormalization

open projectiveLineNormalization

/-- *The normalization of the projective line $`\mathbb{P}^1_R` in {lean}`B` along the coordinate
{lean}`u`*: the pushout of the open immersions
$`\operatorname{Spec} A_0 \leftarrow \operatorname{Spec} A_0\infty \to \operatorname{Spec} A_\infty`,
where $`A_0`, $`A_\infty` and $`A_0\infty` are the integral closures in {lean}`B` of $`R[u]`,
$`R[u^{-1}]` and $`R[u, u^{-1}]`. -/
noncomputable def projectiveLineNormalization : Scheme.{u} :=
  haveI := isOpenImmersion_specMap_finiteChartRestriction R u
  haveI := isOpenImmersion_specMap_infinityChartRestriction R u
  pushout (Spec.map (CommRingCat.ofHom (finiteChartRestriction R u).toRingHom))
    (Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom))

namespace projectiveLineNormalization

/-- The finite chart $`\operatorname{Spec} A_0` of {name}`projectiveLineNormalization`, where
{lean}`u` is regular. -/
noncomputable def ιFinite : Spec (.of (finiteChart R u)) ⟶ projectiveLineNormalization R u :=
  haveI := isOpenImmersion_specMap_finiteChartRestriction R u
  haveI := isOpenImmersion_specMap_infinityChartRestriction R u
  pushout.inl _ _

/-- The chart at infinity $`\operatorname{Spec} A_\infty` of {name}`projectiveLineNormalization`,
where $`u^{-1}` is regular. -/
noncomputable def ιInfinity : Spec (.of (infinityChart R u)) ⟶ projectiveLineNormalization R u :=
  haveI := isOpenImmersion_specMap_finiteChartRestriction R u
  haveI := isOpenImmersion_specMap_infinityChartRestriction R u
  pushout.inr _ _

instance : IsOpenImmersion (ιFinite R u) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  exact inferInstanceAs (IsOpenImmersion (pushout.inl _ _))

instance : IsOpenImmersion (ιInfinity R u) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  exact inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

/-- *The two charts glue along their overlap*: {name}`projectiveLineNormalization` is the pushout of
$`\operatorname{Spec} A_0 \leftarrow \operatorname{Spec} A_0\infty \to \operatorname{Spec} A_\infty`
along the two chart inclusions. -/
theorem isPushout :
    IsPushout (Spec.map (CommRingCat.ofHom (finiteChartRestriction R u).toRingHom))
      (Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom))
      (ιFinite R u) (ιInfinity R u) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  exact IsPushout.of_hasPushout _ _

/-- The two charts agree on their overlap. -/
@[reassoc]
theorem condition :
    Spec.map (CommRingCat.ofHom (finiteChartRestriction R u).toRingHom) ≫ ιFinite R u =
      Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom) ≫ ιInfinity R u :=
  (isPushout R u).w

/-- *The two charts cover {name}`projectiveLineNormalization`.* -/
theorem range_ιFinite_union_range_ιInfinity :
    Set.range (ιFinite R u) ∪ Set.range (ιInfinity R u) = Set.univ := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  exact Scheme.range_pushout_inl_union_range_pushout_inr _ _

/-- The two chart opens cover {name}`projectiveLineNormalization`. -/
theorem image_ιFinite_top_sup_image_ιInfinity_top :
    ιFinite R u ''ᵁ ⊤ ⊔ ιInfinity R u ''ᵁ ⊤ = ⊤ := by
  ext1
  simpa [Scheme.Hom.image_top_eq_opensRange] using range_ιFinite_union_range_ιInfinity R u

/-- *The two charts meet exactly in their overlap*: the square of the gluing is also a pullback, so
$`\operatorname{Spec} A_0\infty` is the intersection of $`\operatorname{Spec} A_0` and
$`\operatorname{Spec} A_\infty` in {name}`projectiveLineNormalization`. -/
theorem isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (finiteChartRestriction R u).toRingHom))
      (Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom))
      (ιFinite R u) (ιInfinity R u) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  exact Scheme.isPullback_pushout_of_isOpenImmersion _ _

/-- *{name}`projectiveLineNormalization` is quasi-compact*, as the union of its two affine charts.
-/
instance : CompactSpace (projectiveLineNormalization R u) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  exact inferInstanceAs (CompactSpace ↑(pushout
    (Spec.map (CommRingCat.ofHom (finiteChartRestriction R u).toRingHom))
    (Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom))))

/-- *For a domain {lean}`B`, {name}`projectiveLineNormalization` is an integral scheme*: its charts
are spectra of subrings of {lean}`B`, glued along the nonempty spectrum of $`A_0\infty`. -/
instance [IsDomain B] : IsIntegral (projectiveLineNormalization R u) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  have : Nonempty (Spec (.of (overlapChart R u))) := inferInstance
  exact inferInstanceAs (IsIntegral (pushout _ _))

/-! ### The structure morphism to $`\operatorname{Spec} R` -/

/-- The structure morphism of {name}`projectiveLineNormalization` to $`\operatorname{Spec} R`, given
on each chart by {name}`Spec` of the structure map of the chart ring. -/
noncomputable instance : (projectiveLineNormalization R u).Over (Spec (.of R)) where
  hom := (isPushout R u).desc
    (Spec.map (CommRingCat.ofHom (algebraMap R (finiteChart R u))))
    (Spec.map (CommRingCat.ofHom (algebraMap R (infinityChart R u))))
    (by
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
        AlgHom.comp_algebraMap])

/-- On the finite chart, the structure morphism is {name}`Spec` of the structure map of $`A_0`. -/
@[reassoc (attr := simp)]
theorem ιFinite_over : ιFinite R u ≫ (projectiveLineNormalization R u ↘ Spec (.of R)) =
    Spec.map (CommRingCat.ofHom (algebraMap R (finiteChart R u))) :=
  (isPushout R u).inl_desc _ _ _

/-- On the chart at infinity, the structure morphism is {name}`Spec` of the structure map of
$`A_\infty`.
-/
@[reassoc (attr := simp)]
theorem ιInfinity_over : ιInfinity R u ≫ (projectiveLineNormalization R u ↘ Spec (.of R)) =
    Spec.map (CommRingCat.ofHom (algebraMap R (infinityChart R u))) :=
  (isPushout R u).inr_desc _ _ _

/-! ### The function field -/

/-- The finite chart is an affine open subscheme. -/
theorem isAffineOpen_image_ιFinite_top : IsAffineOpen (ιFinite R u ''ᵁ ⊤) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

instance [Nontrivial B] : Nonempty (ιFinite R u ''ᵁ ⊤) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of (finiteChart R u))) := inferInstance
  exact ⟨⟨ιFinite R u p, p, trivial, rfl⟩⟩

/-- The functions on the finite chart are the elements of $`A_0`. -/
noncomputable def finiteChartSectionsEquiv :
    Γ(projectiveLineNormalization R u, ιFinite R u ''ᵁ ⊤) ≃+* finiteChart R u :=
  ((ιFinite R u).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

/-- {name}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.finiteChartSectionsEquiv` restricts
a function on the finite chart along the chart and reads it as an element of $`A_0`. -/
theorem finiteChartSectionsEquiv_apply
    (a : Γ(projectiveLineNormalization R u, ιFinite R u ''ᵁ ⊤)) :
    finiteChartSectionsEquiv R u a = (Scheme.ΓSpecIso _).hom (((ιFinite R u).appIso ⊤).hom a) :=
  (rfl)

/-- On the finite chart, the functions on $`\operatorname{Spec} R` pulled back along the structure
morphism are the elements of {lean}`R` in $`A_0`. -/
@[simp]
theorem finiteChartSectionsEquiv_appLE (a : Γ(Spec (.of R), ⊤)) :
    finiteChartSectionsEquiv R u
        ((projectiveLineNormalization R u ↘ Spec (.of R)).appLE ⊤ _ le_top a) =
      algebraMap R _ ((Scheme.ΓSpecIso (.of R)).hom a) :=
  Scheme.ΓSpecIso_appIso_hom_appLE _ _ _ (ιFinite_over R u) a

/-- The chart at infinity is an affine open subscheme. -/
theorem isAffineOpen_image_ιInfinity_top : IsAffineOpen (ιInfinity R u ''ᵁ ⊤) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

instance [Nontrivial B] : Nonempty (ιInfinity R u ''ᵁ ⊤) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of (infinityChart R u))) := inferInstance
  exact ⟨⟨ιInfinity R u p, p, trivial, rfl⟩⟩

/-- The functions on the chart at infinity are the elements of $`A_\infty`. -/
noncomputable def infinityChartSectionsEquiv :
    Γ(projectiveLineNormalization R u, ιInfinity R u ''ᵁ ⊤) ≃+* infinityChart R u :=
  ((ιInfinity R u).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

/-- {name}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.infinityChartSectionsEquiv`
restricts a function on the chart at infinity along the chart and reads it as an element of
$`A_\infty`. -/
theorem infinityChartSectionsEquiv_apply
    (a : Γ(projectiveLineNormalization R u, ιInfinity R u ''ᵁ ⊤)) :
    infinityChartSectionsEquiv R u a =
      (Scheme.ΓSpecIso _).hom (((ιInfinity R u).appIso ⊤).hom a) :=
  (rfl)

/-- On the chart at infinity, the functions on $`\operatorname{Spec} R` pulled back along the
structure morphism are the elements of {lean}`R` in $`A_\infty`. -/
@[simp]
theorem infinityChartSectionsEquiv_appLE (a : Γ(Spec (.of R), ⊤)) :
    infinityChartSectionsEquiv R u
        ((projectiveLineNormalization R u ↘ Spec (.of R)).appLE ⊤ _ le_top a) =
      algebraMap R _ ((Scheme.ΓSpecIso (.of R)).hom a) :=
  Scheme.ΓSpecIso_appIso_hom_appLE _ _ _ (ιInfinity_over R u) a

/-- The intersection of the two charts is the image of $`\operatorname{Spec} A_0\infty`. -/
theorem image_specMap_infinityChartRestriction_comp_ιInfinity_top :
    haveI := isOpenImmersion_specMap_infinityChartRestriction R u
    (Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom) ≫ ιInfinity R u) ''ᵁ
      ⊤ = ιFinite R u ''ᵁ ⊤ ⊓ ιInfinity R u ''ᵁ ⊤ := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  have hpre : ιInfinity R u ⁻¹ᵁ (ιFinite R u).opensRange =
      (Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom)).opensRange :=
    Scheme.preimage_opensRange_pushout_inl _ _
  simp only [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_comp, ← hpre,
    Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm]

instance [Nontrivial B] : Nonempty (ιFinite R u ''ᵁ ⊤ ⊓ ιInfinity R u ''ᵁ ⊤ :) := by
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  rw [← image_specMap_infinityChartRestriction_comp_ιInfinity_top]
  obtain ⟨p⟩ : Nonempty (Spec (.of (overlapChart R u))) := inferInstance
  exact ⟨⟨_, p, trivial, rfl⟩⟩

/-- The functions on the intersection of the two charts are the elements of $`A_0\infty`. It is
compatible with the chart restriction maps
({forward}`finiteChartRestriction_finiteChartSectionsEquiv` and
{forward}`infinityChartRestriction_infinityChartSectionsEquiv`). -/
noncomputable def overlapChartSectionsEquiv :
    Γ(projectiveLineNormalization R u, ιFinite R u ''ᵁ ⊤ ⊓ ιInfinity R u ''ᵁ ⊤) ≃+*
      overlapChart R u :=
  haveI := isOpenImmersion_specMap_infinityChartRestriction R u
  ((projectiveLineNormalization R u).presheaf.mapIso
      (eqToIso (image_specMap_infinityChartRestriction_comp_ιInfinity_top R u)).op ≪≫
    (Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom) ≫
      ιInfinity R u).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

/-- {name}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.overlapChartSectionsEquiv`
restricts a function on the intersection of the two charts along $`\operatorname{Spec} A_0\infty`
and reads it as an element of $`A_0\infty`. -/
theorem overlapChartSectionsEquiv_apply
    (a : Γ(projectiveLineNormalization R u, ιFinite R u ''ᵁ ⊤ ⊓ ιInfinity R u ''ᵁ ⊤)) :
    haveI := isOpenImmersion_specMap_infinityChartRestriction R u
    overlapChartSectionsEquiv R u a = (Scheme.ΓSpecIso _).hom
      (((Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom) ≫
        ιInfinity R u).appIso ⊤).hom ((projectiveLineNormalization R u).presheaf.map
          (eqToHom (image_specMap_infinityChartRestriction_comp_ιInfinity_top R u)).op a)) :=
  (rfl)

/-- On the intersection of the two charts, restricting a function on the finite chart and reading
it in $`A_0\infty` agrees with reading it in $`A_0` and including $`A_0` into $`A_0\infty`. -/
theorem finiteChartRestriction_finiteChartSectionsEquiv
    (a : Γ(projectiveLineNormalization R u, ιFinite R u ''ᵁ ⊤)) :
    finiteChartRestriction R u (finiteChartSectionsEquiv R u a) =
      overlapChartSectionsEquiv R u
        ((projectiveLineNormalization R u).presheaf.map (homOfLE inf_le_left).op a) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  exact Scheme.ΓSpecIso_appIso_hom_map_eq_restrict _ (ιFinite R u) _ (condition R u) inf_le_left
    (image_specMap_infinityChartRestriction_comp_ιInfinity_top R u) a

/-- On the intersection of the two charts, restricting a function on the chart at infinity and
reading it in $`A_0\infty` agrees with reading it in $`A_\infty` and including $`A_\infty` into
$`A_0\infty`. -/
theorem infinityChartRestriction_infinityChartSectionsEquiv
    (a : Γ(projectiveLineNormalization R u, ιInfinity R u ''ᵁ ⊤)) :
    infinityChartRestriction R u (infinityChartSectionsEquiv R u a) =
      overlapChartSectionsEquiv R u
        ((projectiveLineNormalization R u).presheaf.map (homOfLE inf_le_right).op a) := by
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  exact Scheme.ΓSpecIso_appIso_hom_map_eq_restrict _ (ιInfinity R u) _ rfl inf_le_right
    (image_specMap_infinityChartRestriction_comp_ιInfinity_top R u) a

/-- On the intersection of the two charts, the functions on $`\operatorname{Spec} R` pulled back
along the structure morphism are the elements of {lean}`R` in $`A_0\infty`. -/
@[simp]
theorem overlapChartSectionsEquiv_appLE (a : Γ(Spec (.of R), ⊤)) :
    overlapChartSectionsEquiv R u
        ((projectiveLineNormalization R u ↘ Spec (.of R)).appLE ⊤ _ le_top a) =
      algebraMap R _ ((Scheme.ΓSpecIso (.of R)).hom a) := by
  have h := finiteChartRestriction_finiteChartSectionsEquiv R u
    ((projectiveLineNormalization R u ↘ Spec (.of R)).appLE ⊤ _ le_top a)
  rw [finiteChartSectionsEquiv_appLE, AlgHom.commutes, ← CommRingCat.comp_apply] at h
  refine Eq.trans ?_ h.symm
  exact congr(overlapChartSectionsEquiv R u ($((Scheme.Hom.appLE_map _ _ _).symm) a))

variable [IsDomain B] [IsFractionRing (finiteChart R u) B]

/-- *The function field of {name}`projectiveLineNormalization` is {lean}`B`*, when {lean}`B` is a
domain and the fraction field of $`A_0`, as an {lean}`R`-algebra; for instance when {lean}`B` is a
field algebraic over $`R[u]`. It identifies the germ of a function on the finite chart with the
corresponding element of $`A_0 \subseteq B`
({forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.functionFieldEquiv_germToFunctionField`).
-/
noncomputable def functionFieldEquiv :
    (projectiveLineNormalization R u).functionField ≃ₐ[R] B :=
  (ιFinite R u).functionFieldAlgEquivOfIsOpenImmersion (ιFinite_over R u) B

/-- {name}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.functionFieldEquiv` sends the germ
of a function on the finite chart to the corresponding element of $`A_0 \subseteq B`. -/
@[simp]
theorem functionFieldEquiv_germToFunctionField
    (a : Γ(projectiveLineNormalization R u, ιFinite R u ''ᵁ ⊤)) :
    functionFieldEquiv R u ((projectiveLineNormalization R u).germToFunctionField _ a) =
      finiteChartSectionsEquiv R u a :=
  Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion_germToFunctionField _ (ιFinite_over R u) B a

/-- {name}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.functionFieldEquiv` sends the germ
of a function on the intersection of the two charts to the corresponding element of
$`A_0\infty \subseteq B`. -/
@[simp]
theorem functionFieldEquiv_germToFunctionField_overlap
    (a : Γ(projectiveLineNormalization R u, ιFinite R u ''ᵁ ⊤ ⊓ ιInfinity R u ''ᵁ ⊤)) :
    functionFieldEquiv R u ((projectiveLineNormalization R u).germToFunctionField _ a) =
      overlapChartSectionsEquiv R u a := by
  let := (finiteChartRestriction R u).toRingHom.toAlgebra
  have := isLocalization_away_finiteChartRestriction R u
  -- Both sides are ring maps out of `A₀∞`, the localization of `A₀` away from `u`, and they agree
  -- on `A₀` by `functionFieldEquiv_germToFunctionField`.
  have key := IsLocalization.ringHom_ext (Submonoid.powers (u.integralClosureAdjoinGen R))
    (S := overlapChart R u)
    (j := (functionFieldEquiv R u).toRingHom.comp
      (((projectiveLineNormalization R u).germToFunctionField _).hom.comp
        (overlapChartSectionsEquiv R u).symm.toRingHom))
    (k := algebraMap (overlapChart R u) B) (RingHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := (finiteChartSectionsEquiv R u).surjective x
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
        Subalgebra.algebraMap_apply, coe_finiteChartRestriction]
      rw [finiteChartRestriction_finiteChartSectionsEquiv, RingEquiv.symm_apply_apply,
        TopCat.Presheaf.germ_res_apply, functionFieldEquiv_germToFunctionField])
  simpa using congr($key (overlapChartSectionsEquiv R u a))

/-- {name}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.functionFieldEquiv` sends the germ
of a function on the chart at infinity to the corresponding element of $`A_\infty \subseteq B`. -/
@[simp]
theorem functionFieldEquiv_germToFunctionField_infinity
    (a : Γ(projectiveLineNormalization R u, ιInfinity R u ''ᵁ ⊤)) :
    functionFieldEquiv R u ((projectiveLineNormalization R u).germToFunctionField _ a) =
      infinityChartSectionsEquiv R u a := by
  rw [← coe_infinityChartRestriction, infinityChartRestriction_infinityChartSectionsEquiv,
    ← functionFieldEquiv_germToFunctionField_overlap, TopCat.Presheaf.germ_res_apply]

end projectiveLineNormalization

end TauCeti.AlgebraicGeometry
