/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import TauCeti.Algebra.Category.Ring.TestRing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent

import TauCeti.CategoryTheory.Types.Basic
import TauCeti.RingTheory.Idempotents.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology of functors on rings, computed on test rings

Let $`\Lambda` be an abelian group. Write $`\operatorname{LC}_{\Lambda}` for the functor on test
rings ({name}`TauCeti.TestRingCat`) sending a test ring $`A` to the group of locally constant
functions $`\operatorname{Spec} A \to \Lambda`. The _cohomology_ of a functor on rings
$`Y : \operatorname{CommRingCat} \to \operatorname{Type}` with coefficients in $`\Lambda` is

$`H^n_{\Lambda}(Y) = \operatorname{Ext}^n(\mathbb{Z}[Y|_{\operatorname{Test}}], \operatorname{LC}_{\Lambda})`,

the Ext group, in functors from test rings to abelian groups, from the free abelian functor on the
restriction of $`Y` to test rings to $`\operatorname{LC}_{\Lambda}`. A map
$`u : X \longrightarrow Y` gives the pull-back
$`u^* : H^n_{\Lambda}(Y) \longrightarrow H^n_{\Lambda}(X)`; $`u` is a $`\Lambda`-equivalence if
$`u^*` is bijective in every degree, and $`u` has dense image if the image of its restriction to
test rings is dense for $`\operatorname{LC}_{\Lambda}`
({name}`CategoryTheory.Subfunctor.IsDenseFor`).

On test rings the coefficient functor $`\operatorname{LC}_{\Lambda}` splits along idempotents
({name}`CategoryTheory.HasPartitions`): an idempotent $`e` of a test ring $`A` is killed universally
by the quotient map $`A \longrightarrow A / (e)`, whose target is again a test ring, and two maps
that identify $`A` with a product $`B_1 \times B_2` identify $`\operatorname{LC}_{\Lambda}(A)` with
$`\operatorname{LC}_{\Lambda}(B_1) \times \operatorname{LC}_{\Lambda}(B_2)`.

The functor $`\operatorname{Hom}(B, -)` represented by a test ring $`B`, restricted to test rings,
is corepresented by $`B` itself, and so is every functor on test rings with a map to it that is
bijective at every test ring. The free abelian functor of such a functor is projective: such
functors have no higher cohomology, and in degree $`0` the additive Yoneda lemma gives
$`H^0_{\Lambda}(\operatorname{Hom}(B, -)) = \operatorname{LC}_{\Lambda}(B)`. When $`B` and $`B'`
have connected spectra, for instance when they are domains, both groups are $`\Lambda` and every map
$`\operatorname{Hom}(B', -) \longrightarrow \operatorname{Hom}(B, -)` is a $`\Lambda`-equivalence.

## Main definitions

* {forward}`TauCeti.TestRingCat.locallyConstant`: the coefficient functor
  $`\operatorname{LC}_{\Lambda}` on test rings.
* {forward}`TauCeti.TestRingCat.corepresentableByOfBijective`: a functor on test rings with a map to
  $`\operatorname{Hom}(B, -)|_{\operatorname{Test}}` bijective at every test ring is corepresented
  by $`B`.
* {forward}`TauCeti.TestRingCat.cohomology`: the cohomology $`H^n_{\Lambda}(Y)` of a functor $`Y` on
  rings, and {forward}`TauCeti.TestRingCat.cohomologyMap` the pull-back
  $`H^n_{\Lambda}(Y) \longrightarrow H^n_{\Lambda}(X)` along $`u : X \longrightarrow Y`.
* {forward}`TauCeti.TestRingCat.IsCohomologyEquiv`: $`u` is a $`\Lambda`-equivalence.
* {forward}`TauCeti.TestRingCat.HasDenseImage`: $`u` has dense image for $`\Lambda`.

## Main results

* {forward}`TauCeti.TestRingCat.hasPartitions_locallyConstant`: $`\operatorname{LC}_{\Lambda}` has
  partitions for the inclusion of test rings into rings.
* {forward}`TauCeti.TestRingCat.isCohomologyEquiv_of_bijective`: a map bijective at every test ring
  is a $`\Lambda`-equivalence.
* {forward}`TauCeti.TestRingCat.subsingleton_ext_of_bijective` and
  {forward}`TauCeti.TestRingCat.bijective_ext_mk₀_of_bijective`: if a functor $`T` on test rings
  maps to $`\operatorname{Hom}(B, -)|_{\operatorname{Test}}` for a test ring $`B` by a map bijective
  at every test ring, then for every
  $`F : \operatorname{TestRingCat} \longrightarrow \operatorname{AddCommGrpCat}`,
  $`\operatorname{Ext}^n(\mathbb{Z}[T], F) = 0` for $`n > 0`, and pull-back identifies $`F(B)` with
  $`\operatorname{Ext}^0(\mathbb{Z}[T], F)`; for $`F = \operatorname{LC}_{\Lambda}` and a functor
  $`Y` on rings over $`\operatorname{Hom}(B, -)` these are
  {forward}`TauCeti.TestRingCat.subsingleton_cohomology_of_bijective` and
  {forward}`TauCeti.TestRingCat.bijective_cohomologyMap_mk₀_of_bijective`.
* {forward}`TauCeti.TestRingCat.isExtEquivFor_locallyConstant_of_connectedSpace` and
  {forward}`TauCeti.TestRingCat.isCohomologyEquiv_of_connectedSpace`: maps between such functors
  over test rings with connected spectra are equivalences for $`\operatorname{LC}_{\Lambda}`.

## References

* grh-lean, https://github.com/lsernau/grh-lean, files
  src/Lib/Cohomology/Etale/Basic.lean (declarations New.Variety.locConstCoeff,
  New.Variety.TestCohomology.map, New.Variety.IsTestCohomEquiv,
  New.Variety.HasCohomDenseImage), src/Lib/Cohomology/Etale/DenseSubfunctors.lean
  (New.Variety.hasPartitions_locConstCoeff) and src/Lib/Cohomology/Etale/FilteredLimits.lean
  (New.Variety.IsAcyclicOver.of_bijective, the lemma that over a domain every locally constant
  function on the spectrum is constant, New.Variety.IsAcyclicOver.isCohomEquiv); Apache 2.0,
  Copyright 2026 Anthropic, PBC. The definitions and statements are adapted from these
  declarations.
-/

public section

open CategoryTheory Abelian Opposite

universe t w u

namespace TauCeti.TestRingCat

variable (Λ : Type w) [AddCommGroup Λ]

/-- The coefficient functor $`\operatorname{LC}_{\Lambda}` on test rings: a test ring $`A` goes to
the group of locally constant functions $`\operatorname{Spec} A \to \Lambda`, and a map of test
rings acts by pulling back along the induced map of spectra. -/
abbrev locallyConstant : TestRingCat.{u} ⥤ AddCommGrpCat.{max u w} :=
  CommRingCat.isTestRing.ι ⋙ CommRingCat.locallyConstantSpec Λ

/-- $`\operatorname{LC}_{\Lambda}` has _partitions_ for the inclusion of test rings into rings: an
idempotent $`e` of a test ring $`A` is killed universally by the quotient map
$`A \longrightarrow A / (e)`, whose target is again a test ring because the ideal $`(e)` is radical;
and two maps that identify $`A` with a product $`B_1 \times B_2` identify
$`\operatorname{LC}_{\Lambda}(A)` with
$`\operatorname{LC}_{\Lambda}(B_1) \times \operatorname{LC}_{\Lambda}(B_2)`, the spectrum of $`A`
being the disjoint union of those of $`B_1` and $`B_2`. -/
theorem hasPartitions_locallyConstant :
    HasPartitions CommRingCat.isTestRing.ι (locallyConstant.{w, u} Λ) where
  exists_quotient {A e} he _ := by
    have : IsTestRing (CommRingCat.isTestRing.ι.obj A) :=
      (CommRingCat.isTestRing_iff _).1 A.property
    let I : Ideal A.obj := Ideal.span {e}
    let B : TestRingCat.{u} := ⟨CommRingCat.of (A.obj ⧸ I),
      (CommRingCat.isTestRing_iff _).2 (IsTestRing.quotient he.isRadical_span_singleton)⟩
    let π : A ⟶ B := ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.mk I))
    refine ⟨B, π, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e),
      Ideal.Quotient.mk_surjective, (Ideal.mk_ker (I := I)).le, fun B' f hf ↦ ?_⟩
    have hI (a : A.obj) (ha : a ∈ I) : f.hom a = 0 :=
      (Ideal.span_singleton_le_iff_mem (RingHom.ker f.hom.hom)).2 hf ha
    refine ⟨ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.lift I f.hom.hom hI)),
      ObjectProperty.hom_ext _ (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)), fun g hg ↦ ?_⟩
    -- A map out of `A ⧸ (e)` is determined by its composite with the quotient map, which for `g`
    -- and for the lift of `f` is `f`.
    refine ObjectProperty.hom_ext _ (CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
      (RingHom.ext fun x ↦ ?_)))
    exact (congrArg (fun φ : A ⟶ B' ↦ φ.hom x) hg).trans (Ideal.Quotient.lift_mk I _ hI).symm
  bijective_prod π₁ π₂ h := CommRingCat.locallyConstantSpec_map_prod_bijective π₁.hom π₂.hom h

/-- For a test ring {lean}`B`, the functor $`\operatorname{Hom}(B, -)` on rings, restricted to test
rings, is corepresented by {lean}`B`: maps of test rings are the ring maps between them. -/
noncomputable def corepresentableByUliftCoyoneda (B : TestRingCat.{u}) :
    (CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj)).CorepresentableBy B :=
  ((Functor.CorepresentableBy.equivUliftCoyonedaIso _ _).symm (Iso.refl _)).whiskerLeft
    CommRingCat.isTestRing.fullyFaithfulι

/-- The corepresentation of $`\operatorname{Hom}(B, -)|_{\operatorname{Test}}` by {lean}`B` sends a
map of test rings to the underlying ring map. The coercion is taken with values in
{lean}`ULift (B.obj ⟶ C.obj)`, the {tactic}`simp`-normal form of the value of
$`\operatorname{Hom}(B, -)|_{\operatorname{Test}}` at {lean}`C`, so that the left-hand side is in
{tactic}`simp`-normal form. -/
@[simp]
lemma corepresentableByUliftCoyoneda_homEquiv (B : TestRingCat.{u}) {C : TestRingCat.{u}}
    (f : B ⟶ C) :
    DFunLike.coe (F := (B ⟶ C) ≃ ULift.{w} (B.obj ⟶ C.obj))
      (corepresentableByUliftCoyoneda.{w} B).homEquiv f = ULift.up f.hom := by
  rw [corepresentableByUliftCoyoneda, Functor.CorepresentableBy.whiskerLeft_homEquiv]
  -- The corepresentation of `Hom(B, -)` by `B` itself classifies a ring map by itself.
  rfl

/-- The functor $`\operatorname{Hom}(B, -)` on rings represented by a test ring {lean}`B`,
restricted to test rings, is corepresentable. -/
instance (B : TestRingCat.{u}) :
    (CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj)).IsCorepresentable :=
  (corepresentableByUliftCoyoneda B).isCorepresentable

/-- A functor {lean}`T` on test rings with a map
$`q : T \longrightarrow \operatorname{Hom}(B, -)|_{\operatorname{Test}}` that is bijective at every
test ring is corepresented by the test ring {lean}`B`: {lean}`q` is an isomorphism onto a functor
corepresented by {lean}`B`. -/
noncomputable def corepresentableByOfBijective {T : TestRingCat.{u} ⥤ Type (max w u)}
    {B : TestRingCat.{u}} (q : T ⟶ CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A)) : T.CorepresentableBy B :=
  have := (FunctorToTypes.isIso_iff_bijective q).2 hq
  (corepresentableByUliftCoyoneda B).ofIso (asIso q).symm

section Cohomology

variable [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})]

/-- The cohomology
$`H^n_{\Lambda}(Y) = \operatorname{Ext}^n(\mathbb{Z}[Y|_{\operatorname{Test}}], \operatorname{LC}_{\Lambda})`
of a functor on rings {lean}`Y` with coefficients in {lean}`Λ`: the Ext group, in functors from test
rings to abelian groups, from the free abelian functor on the restriction of {lean}`Y` to test rings
to the locally constant functions with values in {lean}`Λ`. -/
abbrev cohomology (Y : CommRingCat.{u} ⥤ Type (max w u)) (n : ℕ) : Type t :=
  Ext.{t} ((CommRingCat.isTestRing.ι ⋙ Y) ⋙ AddCommGrpCat.free) (locallyConstant Λ) n

variable {X Y Z : CommRingCat.{u} ⥤ Type (max w u)}

/-- The pull-back $`u^* : H^n_{\Lambda}(Y) \longrightarrow H^n_{\Lambda}(X)` along a map
$`u : X \longrightarrow Y` of functors on rings: precomposition with the map
$`\mathbb{Z}[X|_{\operatorname{Test}}] \longrightarrow \mathbb{Z}[Y|_{\operatorname{Test}}]` induced
by {lean}`u`. -/
noncomputable def cohomologyMap (u : X ⟶ Y) (n : ℕ) : cohomology Λ Y n →+ cohomology Λ X n :=
  (Ext.mk₀ (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft u)
    AddCommGrpCat.free)).precomp _ (zero_add n)

/-- The pull-back along {lean}`u` composes a class with the class of degree $`0` of the map
$`\mathbb{Z}[X|_{\operatorname{Test}}] \longrightarrow \mathbb{Z}[Y|_{\operatorname{Test}}]` induced
by {lean}`u`. -/
lemma cohomologyMap_apply (u : X ⟶ Y) {n : ℕ} (x : cohomology Λ Y n) :
    cohomologyMap Λ u n x = (Ext.mk₀ (Functor.whiskerRight
      (CommRingCat.isTestRing.ι.whiskerLeft u) AddCommGrpCat.free)).comp x (zero_add n) :=
  (rfl)

/-- Pull-back along the identity is the identity. -/
@[simp]
lemma cohomologyMap_id (Y : CommRingCat.{u} ⥤ Type (max w u)) (n : ℕ) :
    cohomologyMap Λ (𝟙 Y) n = AddMonoidHom.id _ := by
  ext x
  rw [cohomologyMap_apply, Functor.whiskerLeft_id', Functor.whiskerRight_id', Ext.mk₀_id_comp,
    AddMonoidHom.id_apply]

/-- Pull-back is contravariantly functorial: pulling back along $`u \gg v` is pulling back along
{lean}`v` and then along {lean}`u`. -/
lemma cohomologyMap_comp (u : X ⟶ Y) (v : Y ⟶ Z) (n : ℕ) :
    cohomologyMap Λ (u ≫ v) n = (cohomologyMap Λ u n).comp (cohomologyMap Λ v n) := by
  ext x
  rw [AddMonoidHom.comp_apply, cohomologyMap_apply, cohomologyMap_apply, cohomologyMap_apply,
    Functor.whiskerLeft_comp, Functor.whiskerRight_comp, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_first_deg_zero]

/-- A map $`u : X \longrightarrow Y` of functors on rings is a _{lean}`Λ`-equivalence_ if the
pull-back $`u^* : H^n_{\Lambda}(Y) \longrightarrow H^n_{\Lambda}(X)` is bijective in every degree
$`n`. -/
def IsCohomologyEquiv (u : X ⟶ Y) : Prop :=
  ∀ n, Function.Bijective (cohomologyMap.{t} Λ u n)

/-- {lean}`u` is a {lean}`Λ`-equivalence exactly when the map
$`\mathbb{Z}[X|_{\operatorname{Test}}] \longrightarrow \mathbb{Z}[Y|_{\operatorname{Test}}]` it
induces is an equivalence for $`\operatorname{LC}_{\Lambda}`. -/
lemma isCohomologyEquiv_iff_isExtEquivFor (u : X ⟶ Y) :
    IsCohomologyEquiv.{t} Λ u ↔ IsExtEquivFor.{t} (locallyConstant Λ)
      (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft u) AddCommGrpCat.free) :=
  (isExtEquivFor_iff _).symm

/-- {lean}`Λ`-equivalences compose. -/
lemma IsCohomologyEquiv.comp {u : X ⟶ Y} {v : Y ⟶ Z} (hu : IsCohomologyEquiv.{t} Λ u)
    (hv : IsCohomologyEquiv.{t} Λ v) : IsCohomologyEquiv.{t} Λ (u ≫ v) := fun n ↦ by
  rw [cohomologyMap_comp]
  exact (hu n).comp (hv n)

/-- A map of functors on rings that is bijective at every test ring is a {lean}`Λ`-equivalence: its
restriction to test rings is an isomorphism. -/
lemma isCohomologyEquiv_of_bijective (u : X ⟶ Y)
    (hu : ∀ A : TestRingCat.{u}, Function.Bijective (u.app A.obj)) :
    IsCohomologyEquiv.{t} Λ u := by
  have := (FunctorToTypes.isIso_iff_bijective (CommRingCat.isTestRing.ι.whiskerLeft u)).2 hu
  rw [isCohomologyEquiv_iff_isExtEquivFor]
  exact isExtEquivFor_of_isIso _

/-- *Functors on test rings isomorphic to $`\operatorname{Hom}(B, -)|_{\operatorname{Test}}` have no
higher Ext.* If a functor on test rings {lean}`T` maps to the functor
$`\operatorname{Hom}(B, -)|_{\operatorname{Test}}` represented by a test ring {lean}`B` by a map
{lean}`q` that is bijective at every test ring, then $`\operatorname{Ext}^n(\mathbb{Z}[T], F) = 0`
for $`n > 0`: {lean}`T` is corepresented by {lean}`B`, so its free abelian functor is projective. -/
theorem subsingleton_ext_of_bijective (F : TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})
    {T : TestRingCat.{u} ⥤ Type (max w u)} {B : TestRingCat.{u}}
    (q : T ⟶ CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A)) (n : ℕ) :
    Subsingleton (Ext.{t} (T ⋙ AddCommGrpCat.free) F (n + 1)) := by
  have := (corepresentableByOfBijective q hq).isCorepresentable
  exact Ext.subsingleton_of_projective _ _ n

/-- *$`\operatorname{Ext}^0` out of functors on test rings isomorphic to
$`\operatorname{Hom}(B, -)|_{\operatorname{Test}}`.* If a functor on test rings {lean}`T` maps to
the functor $`\operatorname{Hom}(B, -)|_{\operatorname{Test}}` represented by a test ring {lean}`B`
by a map {lean}`q` that is bijective at every test ring, pull-back along {lean}`q` identifies
$`F(B)` with $`\operatorname{Ext}^0(\mathbb{Z}[T], F)`: an element $`g \in F(B)` goes to the
pull-back of the class of the morphism
$`\mathbb{Z}[\operatorname{Hom}(B, -)|_{\operatorname{Test}}] \longrightarrow F` corresponding to
$`g` under the additive Yoneda lemma. -/
theorem bijective_ext_mk₀_of_bijective (F : TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})
    {T : TestRingCat.{u} ⥤ Type (max w u)} {B : TestRingCat.{u}}
    (q : T ⟶ CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A)) :
    Function.Bijective fun g : F.obj B ↦
      (Ext.mk₀ (Functor.whiskerRight q AddCommGrpCat.free)).comp (Ext.mk₀.{t}
        (((corepresentableByUliftCoyoneda B).freeHomAddEquiv F).symm g)) (zero_add 0) := by
  have := (FunctorToTypes.isIso_iff_bijective q).2 hq
  exact ((isExtEquivFor_of_isIso.{t} (F := F) (Functor.whiskerRight q _)).bijective 0).comp
    ((Ext.mk₀_bijective _ _).comp (AddEquiv.bijective _))

/-- *Functors on rings isomorphic to $`\operatorname{Hom}(B, -)` on test rings have no higher
cohomology.* If a functor on rings {lean}`Y` maps to the functor $`\operatorname{Hom}(B, -)`
represented by a test ring {lean}`B` by a map {lean}`q` that is bijective at every test ring, then
$`H^n_{\Lambda}(Y) = 0` for $`n > 0`. This is {name}`subsingleton_ext_of_bijective` for
$`\operatorname{LC}_{\Lambda}` and the restriction of {lean}`q` to test rings. -/
theorem subsingleton_cohomology_of_bijective {B : TestRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj)) (n : ℕ) :
    Subsingleton (cohomology.{t} Λ Y (n + 1)) :=
  subsingleton_ext_of_bijective (locallyConstant Λ) (CommRingCat.isTestRing.ι.whiskerLeft q) hq n

/-- *$`H^0_{\Lambda}` of functors on rings isomorphic to $`\operatorname{Hom}(B, -)` on test rings.*
If a functor on rings {lean}`Y` maps to the functor $`\operatorname{Hom}(B, -)` represented by a
test ring {lean}`B` by a map {lean}`q` that is bijective at every test ring, pull-back along
{lean}`q` identifies $`\operatorname{LC}_{\Lambda}(B)` with $`H^0_{\Lambda}(Y)`. This is
{name}`bijective_ext_mk₀_of_bijective` for $`\operatorname{LC}_{\Lambda}` and the restriction of
{lean}`q` to test rings. -/
theorem bijective_cohomologyMap_mk₀_of_bijective {B : TestRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj)) :
    Function.Bijective fun g : LocallyConstant (PrimeSpectrum B.obj) Λ ↦
      cohomologyMap.{t} Λ q 0 (Ext.mk₀
        (((corepresentableByUliftCoyoneda B).freeHomAddEquiv (locallyConstant Λ)).symm g)) :=
  bijective_ext_mk₀_of_bijective (locallyConstant Λ) (CommRingCat.isTestRing.ι.whiskerLeft q) hq

/-- *Maps between functors corepresented by test rings with connected spectra are equivalences.* Let
{lean}`T` and {lean}`T'` be functors on test rings corepresented by test rings {lean}`B` and
{lean}`B'` whose spectra are connected, for instance domains. Then every map
$`u : T' \longrightarrow T` is an equivalence for $`\operatorname{LC}_{\Lambda}`: both cohomologies
are {lean}`Λ` in degree $`0` and vanish above. This applies to a functor {lean}`T` with a map
$`T \longrightarrow \operatorname{Hom}(B, -)` bijective at every test ring, which
{name}`TauCeti.TestRingCat.corepresentableByOfBijective` turns into a corepresentation. -/
theorem isExtEquivFor_locallyConstant_of_connectedSpace
    {T T' : TestRingCat.{u} ⥤ Type (max w u)} {B B' : TestRingCat.{u}}
    [ConnectedSpace (PrimeSpectrum B.obj)] [ConnectedSpace (PrimeSpectrum B'.obj)]
    (e : T.CorepresentableBy B) (e' : T'.CorepresentableBy B') (u : T' ⟶ T) :
    IsExtEquivFor.{t} (locallyConstant Λ) (Functor.whiskerRight u AddCommGrpCat.free) := by
  have : ConnectedSpace (PrimeSpectrum (CommRingCat.isTestRing.ι.obj B)) :=
    ‹ConnectedSpace (PrimeSpectrum B.obj)›
  have : ConnectedSpace (PrimeSpectrum (CommRingCat.isTestRing.ι.obj B')) :=
    ‹ConnectedSpace (PrimeSpectrum B'.obj)›
  rw [e.isExtEquivFor_whiskerRight_free_iff e']
  exact CommRingCat.locallyConstantSpec_map_bijective _

/-- *Maps between functors isomorphic on test rings to $`\operatorname{Hom}(B, -)` and
$`\operatorname{Hom}(B', -)`, for test rings {lean}`B` and {lean}`B'` with connected spectra, are
{lean}`Λ`-equivalences.* Let {lean}`X` and {lean}`X'` map to the functors
$`\operatorname{Hom}(B, -)` and $`\operatorname{Hom}(B', -)` represented by test rings {lean}`B` and
{lean}`B'` with connected spectra, for instance domains, by maps bijective at every test ring. Then
every map $`u : X' \longrightarrow X` is a {lean}`Λ`-equivalence. For example, for a valuation ring
$`O` of an algebraically closed field $`K`, the map
$`\operatorname{Hom}(K, -) \longrightarrow \operatorname{Hom}(O, -)` induced by $`O \subseteq K` is
a {lean}`Λ`-equivalence. -/
theorem isCohomologyEquiv_of_connectedSpace {X X' : CommRingCat.{u} ⥤ Type (max w u)}
    {B B' : TestRingCat.{u}} [ConnectedSpace (PrimeSpectrum B.obj)]
    [ConnectedSpace (PrimeSpectrum B'.obj)] (q : X ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj))
    (q' : X' ⟶ uliftCoyoneda.{w}.obj (op B'.obj))
    (hq' : ∀ A : TestRingCat.{u}, Function.Bijective (q'.app A.obj)) (u : X' ⟶ X) :
    IsCohomologyEquiv.{t} Λ u := by
  rw [isCohomologyEquiv_iff_isExtEquivFor]
  exact isExtEquivFor_locallyConstant_of_connectedSpace Λ
    (corepresentableByOfBijective (CommRingCat.isTestRing.ι.whiskerLeft q) hq)
    (corepresentableByOfBijective (CommRingCat.isTestRing.ι.whiskerLeft q') hq') _

/-- A map $`u : X \longrightarrow Y` of functors on rings has _dense image_ for {lean}`Λ` if the
image of its restriction to test rings is dense for $`\operatorname{LC}_{\Lambda}`
({name}`CategoryTheory.Subfunctor.IsDenseFor`). -/
def HasDenseImage (u : X ⟶ Y) : Prop :=
  (Subfunctor.range (CommRingCat.isTestRing.ι.whiskerLeft u)).IsDenseFor.{t} (locallyConstant Λ)

/-- Unfolds {name}`TauCeti.TestRingCat.HasDenseImage`. -/
lemma hasDenseImage_iff (u : X ⟶ Y) :
    HasDenseImage.{t} Λ u ↔
      (Subfunctor.range (CommRingCat.isTestRing.ι.whiskerLeft u)).IsDenseFor.{t}
        (locallyConstant Λ) :=
  Iff.rfl

/-- A map of functors on rings that is onto at every test ring has dense image: its image on test
rings is everything. -/
lemma HasDenseImage.of_surjective (u : X ⟶ Y)
    (hu : ∀ A : TestRingCat.{u}, Function.Surjective (u.app A.obj)) :
    HasDenseImage.{t} Λ u := by
  have : Epi (CommRingCat.isTestRing.ι.whiskerLeft u) :=
    (NatTrans.epi_iff_epi_app _).2 fun A ↦ (epi_iff_surjective _).2 (hu A)
  rw [hasDenseImage_iff, Subfunctor.range_eq_top]
  exact Subfunctor.isDenseFor_top _

end Cohomology

end TauCeti.TestRingCat
