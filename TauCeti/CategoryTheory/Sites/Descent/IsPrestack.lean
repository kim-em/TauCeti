/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Hypercover.One
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

import Mathlib.CategoryTheory.Sites.Coverage
import Mathlib.CategoryTheory.Sites.Hypercover.SheafOfTypes
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Prestack restriction, gluing, and closure properties

Let $`F : \operatorname{LocallyDiscrete}(C^{\mathrm{op}}) \to \mathrm{Cat}` be a pseudofunctor and
$`M`, $`N` objects of $`F` over $`S`. Mathlib's presheaf of morphisms
{name (full := CategoryTheory.Pseudofunctor.presheafHom)}`Pseudofunctor.presheafHom` of $`M` and
$`N` on {name (full := CategoryTheory.Over)}`Over` $`S` has value $`f^* M \longrightarrow f^* N` at
$`(Y, f)`, and its value at the terminal object $`(S, \mathrm{id}_S)` is identified with
$`M \longrightarrow N` by
{name (full := CategoryTheory.Pseudofunctor.presheafHomObjHomEquiv)}`Pseudofunctor.presheafHomObjHomEquiv`.
This file shows that restricting the element given by $`\varphi : M \longrightarrow N` to $`(Y, f)`
gives $`f^* \varphi`
({forward}`CategoryTheory.Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv`). So a morphism
$`\varphi` is an amalgamation of a family of local morphisms exactly when its pullbacks are the
members of the family, which is how the sheaf condition of $`\operatorname{presheafHom}(M, N)` (the
prestack condition) is checked.

The restriction maps of {name (full := CategoryTheory.Pseudofunctor.presheafHom)}`presheafHom` are
Mathlib's
{name (full := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom)}`Pseudofunctor.LocallyDiscreteOpToCat.pullHom`.
This file also shows that
{name (full := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom)}`pullHom` is compatible
with composition and identities ({forward}`CategoryTheory.Pseudofunctor.pullHom_comp`,
{forward}`CategoryTheory.Pseudofunctor.pullHom_id_self`), hence sends isomorphisms to isomorphisms
({forward}`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.inv_pullHom`), and that it sends the
pullback $`f^* \varphi` of a morphism $`\varphi` to its pullback along the composite
({forward}`CategoryTheory.Pseudofunctor.pullHom_map`). Composition and identities of local morphisms
are therefore morphisms of presheaves on {name (full := CategoryTheory.Over)}`Over` $`S`
({forward}`CategoryTheory.Pseudofunctor.presheafHomComp`,
{forward}`CategoryTheory.Pseudofunctor.presheafHomId`), and so are pre- and postcomposition with the
pullbacks of a morphism
({name (scope := "TauCeti.CategoryTheory.Sites.Descent.PresheafHomMap")}`CategoryTheory.Pseudofunctor.presheafHomPrecomp`,
{forward}`CategoryTheory.Pseudofunctor.presheafHomPostcomp`), which are composition with the global
section of pullbacks of that morphism
({forward}`CategoryTheory.Pseudofunctor.presheafHomGlobalSection`). Mathlib's identification
{name (full := CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso)}`Pseudofunctor.overMapCompPresheafHomIso`
of the restriction of a presheaf of morphisms with the presheaf of morphisms between pullbacks
conjugates by the comparison isomorphisms of $`F`
({forward}`CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso_hom_app`), and its inverse
conjugates by their inverses
({forward}`CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso_inv_app`), so it is compatible
with composition and identities. Conjugating a local morphism by composites of comparison
isomorphisms of $`F` is conjugating its pullback along an identity by a single comparison
isomorphism ({forward}`CategoryTheory.Pseudofunctor.mapComp'_conj_eq_pullHom`,
{forward}`CategoryTheory.Pseudofunctor.mapComp'_conj_eq_mapId'_conj_pullHom`). Postcomposition also
makes $`\operatorname{presheafHom}(M, N)` and, for a prestack, $`\operatorname{sheafHom}(J, M, N)`
functors of $`N` ({forward}`CategoryTheory.Pseudofunctor.presheafHomFunctor`,
{forward}`CategoryTheory.Pseudofunctor.sheafHomFunctor`).

It also shows that pulling back morphisms between pullbacks commutes with restricting $`F` along a
functor $`p : D \to C`: for the pseudofunctor
{name (full := CategoryTheory.Pseudofunctor.comp)}`comp` of
{name (full := CategoryTheory.Functor.toPseudofunctor)}`toPseudofunctor` of
{name (full := CategoryTheory.Functor.op)}`op` of $`p`, with $`F`, pulling back along $`g` is
pulling back along $`p(g)` for $`F`
({forward}`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_toPseudofunctor_comp`).

If $`M` and $`N` admit morphisms after pullback along the arrows of a covering sieve, the objects of
{name (full := CategoryTheory.Over)}`Over` $`S` over which $`\operatorname{presheafHom}(M, N)` has a
section cover the slice site ({forward}`CategoryTheory.Pseudofunctor.coversTop_presheafHom`).

For a prestack $`F` for a Grothendieck topology $`J`, this gives the descent of morphisms along a
covering sieve in the form used to build descent data by hand: a morphism is determined by its
pullbacks to the members of a covering sieve
({forward (full := CategoryTheory.Pseudofunctor.IsPrestack.hom_ext)}`IsPrestack.hom_ext`,
{forward (full := CategoryTheory.Pseudofunctor.IsPrestack.pullHom_ext)}`IsPrestack.pullHom_ext`),
and a family of local morphisms compatible under pullback glues to a morphism
({forward (full := CategoryTheory.Pseudofunctor.IsPrestack.glue)}`IsPrestack.glue`,
{forward (full := CategoryTheory.Pseudofunctor.IsPrestack.pullHom_glue)}`IsPrestack.pullHom_glue`).
The local morphisms are written with Mathlib's
{name (full := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom)}`LocallyDiscreteOpToCat.pullHom`,
whose composition is computed by
{forward (full := CategoryTheory.Pseudofunctor.pullHom_comp)}`pullHom_comp`. It also establishes
general gluing and closure properties for
{name (full := CategoryTheory.Pseudofunctor.IsPrestack)}`IsPrestack` and
{name (full := CategoryTheory.Pseudofunctor.IsPrestackFor)}`IsPrestackFor` by lifting Mathlib's
sheaf criteria
({name (full := CategoryTheory.Presieve.isSheafFor_trans)}`Presieve.isSheafFor_trans`,
{name (full := CategoryTheory.Presieve.isSheafFor_of_factorsThru)}`Presieve.isSheafFor_of_factorsThru`,
and
{name (full := CategoryTheory.GrothendieckTopology.OneHypercover.isSheafFor_sieve_of_pullback)}`GrothendieckTopology.OneHypercover.isSheafFor_sieve_of_pullback`
by Christian Merten) to {name (full := CategoryTheory.Pseudofunctor.presheafHom)}`presheafHom` of
$`F`.

## Main results

* {forward}`CategoryTheory.Pseudofunctor.presheafHom_map_presheafHomObjHomEquiv`: restricting the
  element of $`\operatorname{presheafHom}(M, N)` given by $`\varphi : M \longrightarrow N` to
  $`(Y, f)` gives $`f^* \varphi`.
* {forward}`CategoryTheory.Pseudofunctor.isSeparatedFor_presheafHom_of_hom_ext`: joint injectivity
  of restriction on morphisms in $`F` at the {name (full := CategoryTheory.Comma.left)}`left`
  component of $`Y` along a sieve $`R` implies separation of $`\operatorname{presheafHom}(M, N)` for
  the corresponding sieve on $`Y`, an object of {name (full := CategoryTheory.Over)}`Over` $`S_0`.
* {forward}`CategoryTheory.Pseudofunctor.pullHom_eq_compIso`,
  {forward}`CategoryTheory.Pseudofunctor.pullHom_comp`,
  {forward}`CategoryTheory.Pseudofunctor.pullHom_id_self`,
  {forward}`CategoryTheory.Pseudofunctor.pullHom_map`,
  {forward}`CategoryTheory.Pseudofunctor.pullHom_mapComp'_hom`,
  {forward}`CategoryTheory.Pseudofunctor.pullHom_mapComp'_inv`,
  {forward}`CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_toPseudofunctor_comp`,
  {forward}`CategoryTheory.Functor.pullHom_toPseudofunctor'_eq`: composition, identity, comparison,
  and restriction laws for
  {name (full := CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom)}`pullHom`.
* {forward}`CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso_hom_app`,
  {forward}`CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso_inv_app`: the components of
  Mathlib's comparison
  {name (full := CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso)}`overMapCompPresheafHomIso`.
* {forward}`CategoryTheory.Pseudofunctor.IsPrestack.hom_ext`,
  {forward}`CategoryTheory.Pseudofunctor.IsPrestack.pullHom_ext`,
  {forward}`CategoryTheory.Pseudofunctor.IsPrestack.glue`,
  {forward}`CategoryTheory.Pseudofunctor.IsPrestack.pullHom_glue`: separation and gluing of
  morphisms over covering sieves of a prestack.
* {forward}`CategoryTheory.Pseudofunctor.IsPrestack.isIso_of_isIso_map`: in a prestack, a morphism
  which is locally an isomorphism is an isomorphism.
* {forward}`CategoryTheory.Pseudofunctor.IsPrestack.of_le`: a prestack for a finer Grothendieck
  topology is a prestack for any coarser topology.
* {forward}`CategoryTheory.Pseudofunctor.isPrestackFor_top`: every pseudofunctor satisfies descent
  of morphisms for the maximal presieve $`\top`.
* {forward}`CategoryTheory.Pseudofunctor.IsPrestackFor.hom_ext`,
  {forward}`CategoryTheory.Pseudofunctor.IsPrestackFor.existsUnique_map_eq`: separation and gluing
  of morphisms over a presieve or sieve satisfying
  {name (full := CategoryTheory.Pseudofunctor.IsPrestackFor)}`IsPrestackFor` for $`F`.
* {forward}`CategoryTheory.Pseudofunctor.IsPrestackFor.comp`: transitivity of
  {name (full := CategoryTheory.Pseudofunctor.IsPrestackFor)}`IsPrestackFor` along $`J`-covering
  compositions when $`F` is a $`J`-prestack.
* {forward}`CategoryTheory.Pseudofunctor.IsPrestackFor.of_le`,
  {forward}`CategoryTheory.Pseudofunctor.IsPrestackFor.of_le'`: refinement for
  {name (full := CategoryTheory.Pseudofunctor.IsPrestackFor)}`IsPrestackFor` along an inclusion of
  presieves or sieves $`R_1 \le R_2` whose pullbacks along arrows of $`R_2` satisfy joint
  injectivity of restriction on morphisms.
* {forward}`CategoryTheory.Pseudofunctor.IsPrestackFor.of_pullback`,
  {forward}`CategoryTheory.Pseudofunctor.IsPrestackFor.of_pullback'`: base-change locality of
  {name (full := CategoryTheory.Pseudofunctor.IsPrestackFor)}`IsPrestackFor` along a
  $`J`-$`1`-hypercover when $`F` is a $`J`-prestack.

## References

* Jean Giraud, _Cohomologie non abélienne_, Chapter II, §1.2.
* [Stacks Project, Definition 026F](https://stacks.math.columbia.edu/tag/026F)
-/

public section

universe t t' v' v u' u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

section

open LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) {S : C}

/-- The restriction of the element of {lean}`F.presheafHom M N` over the terminal object given by
$`\varphi : M \longrightarrow N` to an object $`(Y, f)` of {lean}`Over S` is $`f^* \varphi`. -/
lemma presheafHom_map_presheafHomObjHomEquiv {M N : F.obj (.mk (op S))} (φ : M ⟶ N)
    {Y : Over S} (g : Y ⟶ Over.mk (𝟙 S)) :
    (F.presheafHom M N).map g.op (F.presheafHomObjHomEquiv φ) =
      (F.map Y.hom.op.toLoc).toFunctor.map φ := by
  obtain ⟨Y, y, rfl⟩ := Over.mk_surjective Y
  obtain rfl : g = Over.homMk y := by ext; simpa using Over.w g
  -- This is the component, for the family consisting of `y` alone, of Mathlib's identification of
  -- the compatible family given by `φ` with the morphism of descent data `toDescentData.map φ`.
  exact congr(DescentData.Hom.hom
    $(DescentData.subtypeCompatibleHomEquiv_toCompatible_presheafHomObjHomEquiv F
      (fun _ : PUnit.{1} ↦ y) φ) PUnit.unit)

/-- Joint injectivity of restriction on morphisms in $`F` at the
{name (full := CategoryTheory.Comma.left)}`left` component of $`Y` along a sieve {lean}`R` implies
that {lean}`F.presheafHom M N` is separated for the corresponding sieve on {lean}`Y : Over S₀`. -/
lemma isSeparatedFor_presheafHom_of_hom_ext {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {S₀ : C}
    (M N : F.obj (.mk (op S₀))) (Y : Over S₀) (R : Sieve Y.left)
    (hR : ∀ {φ ψ : (F.map Y.hom.op.toLoc).toFunctor.obj M ⟶
        (F.map Y.hom.op.toLoc).toFunctor.obj N},
      (∀ ⦃Z : C⦄ (r : Z ⟶ Y.left), R r →
        (F.map r.op.toLoc).toFunctor.map φ = (F.map r.op.toLoc).toFunctor.map ψ) → φ = ψ) :
    Presieve.IsSeparatedFor (F.presheafHom M N) ((Sieve.overEquiv Y).symm R).arrows := by
  intro x φ ψ hφ hψ
  refine hR fun Z r hr ↦ ?_
  have hr' : ((Sieve.overEquiv Y).symm R).arrows (Over.homMk r rfl : Over.mk (r ≫ Y.hom) ⟶ Y) :=
    (Sieve.overEquiv_symm_iff R _).2 hr
  have h' : pullHom φ r (r ≫ Y.hom) (r ≫ Y.hom) rfl rfl =
      pullHom ψ r (r ≫ Y.hom) (r ≫ Y.hom) rfl rfl := by
    simpa only [presheafHom_map, TypeCat.ofHom_apply, Quiver.Hom.unop_op, Over.homMk_left,
      Over.mk_hom] using (hφ _ hr').trans (hψ _ hr').symm
  rw [map_eq_pullHom φ r (r ≫ Y.hom) (r ≫ Y.hom) rfl rfl,
    map_eq_pullHom ψ r (r ≫ Y.hom) (r ≫ Y.hom) rfl rfl, h']

namespace LocallyDiscreteOpToCat

/-- For a category-valued presheaf, {name}`pullHom` is the restriction functor on morphisms
transported along the two equalities of iterated and composite restrictions. -/
lemma _root_.CategoryTheory.Functor.pullHom_toPseudofunctor'_eq (K : Cᵒᵖ ⥤ Cat.{v', u'})
    {U₁ U₂ V W : C} {M : K.obj (op U₁)} {N : K.obj (op U₂)}
    {p : V ⟶ U₁} {q : V ⟶ U₂}
    (a : (K.map p.op).toFunctor.obj M ⟶ (K.map q.op).toFunctor.obj N) (f : W ⟶ V) :
    pullHom (F := K.toPseudofunctor') a f (f ≫ p) (f ≫ q) =
      eqToHom (congrArg (fun k ↦ k.toFunctor.obj M) (K.map_comp p.op f.op)) ≫
        (K.map f.op).toFunctor.map a ≫
        eqToHom (congrArg (fun k ↦ k.toFunctor.obj N) (K.map_comp q.op f.op).symm) := by
  have hcomp {U : C} (r : V ⟶ U) : K.toPseudofunctor'.mapComp' r.op.toLoc f.op.toLoc
      (f ≫ r).op.toLoc = eqToIso (K.map_comp r.op f.op) := by
    rw [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso, Functor.toPseudofunctor'_mapComp]
    -- The two maps being compared are definitionally the ordinary functor maps of `K`.
    exact eqToIso_trans _ _
  simp only [pullHom, hcomp p, hcomp q, eqToIso.hom, eqToIso.inv, Cat.eqToHom_app]
  -- The remaining map of `K.toPseudofunctor'` on `f.op.toLoc` is definitionally `K.map f.op`.
  rfl

variable {D : Type*} [Category* D] (p : D ⥤ C)

/-- Pulling back a morphism between pullbacks along a morphism {lean}`g` of {lean}`D`, for the
restriction {lean}`p.op.toPseudofunctor.comp F` of {lean}`F` along {lean}`p : D ⥤ C`, is pulling it
back along {lean}`p.map g` for {lean}`F`. -/
lemma pullHom_toPseudofunctor_comp ⦃X₁ X₂ : D⦄
    ⦃M₁ : (p.op.toPseudofunctor.comp F).obj (.mk (op X₁))⦄
    ⦃M₂ : (p.op.toPseudofunctor.comp F).obj (.mk (op X₂))⦄ ⦃Y : D⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : ((p.op.toPseudofunctor.comp F).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((p.op.toPseudofunctor.comp F).map f₂.op.toLoc).toFunctor.obj M₂)
    ⦃Y' : D⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom φ g gf₁ gf₂ hgf₁ hgf₂ =
      pullHom (F := F) (X₁ := p.obj X₁) (X₂ := p.obj X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := p.map f₁)
        (f₂ := p.map f₂) φ (p.map g) (p.map gf₁) (p.map gf₂) (by rw [← hgf₁, p.map_comp])
        (by rw [← hgf₂, p.map_comp]) := by
  unfold pullHom
  rw [comp_mapComp'_eq_mapComp' _ _ f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by rw [← hgf₁]; rfl),
    comp_mapComp'_eq_mapComp' _ _ f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (by rw [← hgf₂]; rfl)]
  -- Both sides now use the comparisons of `F`; the pullback functors along `g.op.toLoc` for the
  -- restriction and along `(p.map g).op.toLoc` for `F` agree by unfolding `Pseudofunctor.comp`.
  rfl

end LocallyDiscreteOpToCat

/-- The element of {lean}`F.presheafHom M N` over the terminal object given by
$`\varphi : M \longrightarrow N` is $`(𝟙_S)^* \varphi`. -/
lemma presheafHomObjHomEquiv_eq_map {M N : F.obj (.mk (op S))} (φ : M ⟶ N) :
    F.presheafHomObjHomEquiv φ = (F.map (𝟙 S).op.toLoc).toFunctor.map φ := by
  have := presheafHom_map_presheafHomObjHomEquiv F φ (𝟙 (Over.mk (𝟙 S)))
  rw [op_id, CategoryTheory.Functor.map_id] at this
  exact this

/-- The pullback along {lean}`a` of the morphism $`M \longrightarrow N` corresponding to a local
morphism $`x : (𝟙_S)^* M \longrightarrow (𝟙_S)^* N` is the pullback of {lean}`x` along {lean}`a`. -/
lemma map_presheafHomObjHomEquiv_symm {M N : F.obj (.mk (op S))}
    (x : (F.map (𝟙 S).op.toLoc).toFunctor.obj M ⟶ (F.map (𝟙 S).op.toLoc).toFunctor.obj N)
    {Y : C} (a : Y ⟶ S) :
    (F.map a.op.toLoc).toFunctor.map (F.presheafHomObjHomEquiv.symm x) =
      pullHom (F := F) (M₁ := M) (M₂ := N) (f₁ := 𝟙 S) (f₂ := 𝟙 S) x a a a (Category.comp_id a)
        (Category.comp_id a) := by
  have := presheafHom_map_presheafHomObjHomEquiv F (F.presheafHomObjHomEquiv.symm x)
    (Over.homMk a : Over.mk a ⟶ Over.mk (𝟙 S))
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- The identification of morphisms of {lean}`F` over {lean}`S` with sections of
{lean}`F.presheafHom` over the terminal object sends identities to identities. -/
lemma presheafHomObjHomEquiv_id (M : F.obj (.mk (op S))) :
    F.presheafHomObjHomEquiv (𝟙 M) = 𝟙 _ :=
  (Iso.homCongr_apply _ _ _).trans (by simp)

/-- The identification of morphisms of {lean}`F` over {lean}`S` with sections of
{lean}`F.presheafHom` over the terminal object is compatible with composition. -/
lemma presheafHomObjHomEquiv_comp {M N P : F.obj (.mk (op S))} (φ : M ⟶ N) (ψ : N ⟶ P) :
    F.presheafHomObjHomEquiv (φ ≫ ψ) =
      F.presheafHomObjHomEquiv φ ≫ F.presheafHomObjHomEquiv ψ :=
  Iso.homCongr_comp _ _ _ φ ψ

variable {F}

/-- Express {name}`LocallyDiscreteOpToCat.pullHom` in terms of {name}`Pseudofunctor.compIso`. -/
lemma pullHom_eq_compIso ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (hgf₁ : g ≫ f₁ = gf₁ := by cat_disch) (hgf₂ : g ≫ f₂ = gf₂ := by cat_disch) :
    pullHom φ g gf₁ gf₂ hgf₁ hgf₂ =
      (F.compIso f₁.op g.op gf₁.op (by rw [← op_comp, hgf₁]) M₁).hom ≫
        (F.map g.op.toLoc).toFunctor.map φ ≫
        (F.compIso f₂.op g.op gf₂.op (by rw [← op_comp, hgf₂]) M₂).inv := by
  rw [pullHom, compIso_hom, compIso_inv]

/-- The pullback of a composite of local morphisms is the composite of their pullbacks. -/
@[reassoc]
lemma pullHom_comp ⦃X₁ X₂ X₃ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃M₃ : F.obj (.mk (op X₃))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄ ⦃f₃ : Y ⟶ X₃⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj M₃) ⦃Y' : C⦄
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (hgf₁ : g ≫ f₁ = gf₁ := by cat_disch) (hgf₂ : g ≫ f₂ = gf₂ := by cat_disch)
    (hgf₃ : g ≫ f₃ = gf₃ := by cat_disch) :
    pullHom (φ ≫ ψ) g gf₁ gf₃ hgf₁ hgf₃ =
      pullHom φ g gf₁ gf₂ hgf₁ hgf₂ ≫ pullHom ψ g gf₂ gf₃ hgf₂ hgf₃ := by
  simp [pullHom]

/-- The pullback of an identity local morphism is an identity. -/
@[simp]
lemma pullHom_id_self ⦃X : C⦄ ⦃M : F.obj (.mk (op X))⦄ ⦃Y : C⦄ (f : Y ⟶ X) ⦃Y' : C⦄
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (hgf : g ≫ f = gf) :
    pullHom (𝟙 ((F.map f.op.toLoc).toFunctor.obj M)) g gf gf hgf hgf = 𝟙 _ := by
  simp [pullHom]

open MonoidalCategory in
/-- Composition of local morphisms, as a morphism of presheaves on {lean}`Over S`. -/
def presheafHomComp (M N P : F.obj (.mk (op S))) :
    F.presheafHom M N ⊗ F.presheafHom N P ⟶ F.presheafHom M P where
  app T := TypeCat.ofHom fun p ↦ p.1 ≫ p.2
  naturality T T' g := by
    ext ⟨f, g⟩
    exact (pullHom_comp _ _ _ _ _ _).symm

open MonoidalCategory in
/-- Identities of local morphisms, as a morphism of presheaves on {lean}`Over S`. -/
def presheafHomId (M : F.obj (.mk (op S))) :
    𝟙_ ((Over S)ᵒᵖ ⥤ Type _) ⟶ F.presheafHom M M where
  app T := TypeCat.ofHom fun _ ↦ 𝟙 _
  naturality T T' g := by
    ext p
    simp

open MonoidalCategory in
lemma presheafHomComp_app_apply (M N P : F.obj (.mk (op S))) (T : (Over S)ᵒᵖ)
    (p : (F.presheafHom M N ⊗ F.presheafHom N P).obj T) :
    (presheafHomComp M N P).app T p = p.1 ≫ p.2 := (rfl)

open MonoidalCategory in
lemma presheafHomId_app_apply (M : F.obj (.mk (op S))) (T : (Over S)ᵒᵖ)
    (p : (𝟙_ ((Over S)ᵒᵖ ⥤ Type _)).obj T) :
    (presheafHomId M).app T p = 𝟙 _ := (rfl)

/-- The component of Mathlib's comparison $`\operatorname{overMapCompPresheafHomIso}(M, N, q)` at
{lean}`T` over {lean}`S'`, for $`q : S' \longrightarrow S`: a local morphism {lean}`p` over
$`t \gg q` goes to $`k(M)^{-1} \gg p \gg k(N)`, where $`k` is the composition isomorphism
$`F(t \gg q) \cong F(t) \circ F(q)`. -/
lemma overMapCompPresheafHomIso_hom_app (M N : F.obj (.mk (op S))) {S' : C} (q : S' ⟶ S)
    (T : (Over S')ᵒᵖ) (p : (F.presheafHom M N).obj (op ((Over.map q).obj T.unop))) :
    (F.overMapCompPresheafHomIso M N q).hom.app T p =
      (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).inv.toNatTrans.app M ≫ p ≫
        (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).hom.toNatTrans.app N := by
  -- Mathlib's definition has no component lemmas; its component is `(k(M)⁻¹ ≫ p) ≫ k(N)`.
  dsimp [overMapCompPresheafHomIso]
  exact Category.assoc _ _ _

/-- The components of {name}`Pseudofunctor.overMapCompPresheafHomIso` are compatible with
composition of local morphisms. -/
lemma overMapCompPresheafHomIso_hom_app_comp {M N P : F.obj (.mk (op S))} {S' : C} (q : S' ⟶ S)
    (T : (Over S')ᵒᵖ) (a : (F.presheafHom M N).obj (op ((Over.map q).obj T.unop)))
    (b : (F.presheafHom N P).obj (op ((Over.map q).obj T.unop))) :
    (F.overMapCompPresheafHomIso M P q).hom.app T (a ≫ b) =
      (F.overMapCompPresheafHomIso M N q).hom.app T a ≫
        (F.overMapCompPresheafHomIso N P q).hom.app T b := by
  simp only [overMapCompPresheafHomIso_hom_app, Category.assoc,
    Cat.Hom.hom_inv_id_toNatTrans_app_assoc]

/-- The components of {name}`Pseudofunctor.overMapCompPresheafHomIso` send identities to identities.
-/
lemma overMapCompPresheafHomIso_hom_app_id (M : F.obj (.mk (op S))) {S' : C} (q : S' ⟶ S)
    (T : (Over S')ᵒᵖ) :
    (F.overMapCompPresheafHomIso M M q).hom.app T (𝟙 _) = 𝟙 _ := by
  rw [overMapCompPresheafHomIso_hom_app]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Cat.Hom.inv_hom_id_toNatTrans_app _ _)

/-- The pullback of $`f^* \varphi` is $`(g \gg f)^* \varphi`. -/
@[simp]
lemma pullHom_map ⦃X : C⦄ ⦃M N : F.obj (.mk (op X))⦄ (φ : M ⟶ N) ⦃Y : C⦄ (f : Y ⟶ X) ⦃Y' : C⦄
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (hgf : g ≫ f = gf) :
    pullHom ((F.map f.op.toLoc).toFunctor.map φ) g gf gf hgf hgf =
      (F.map gf.op.toLoc).toFunctor.map φ := by
  simp [pullHom]

variable (F) in
/-- *Postcomposition with a morphism $`\varphi : N \longrightarrow N'`* as a morphism of presheaves
of morphisms {lean}`F.presheafHom M N ⟶ F.presheafHom M N'`: at $`(Y, f)` a local morphism
$`p : f^* M \longrightarrow f^* N` goes to $`p \gg f^* \varphi`. -/
def presheafHomPostcomp (M : F.obj (.mk (op S))) {N N' : F.obj (.mk (op S))} (φ : N ⟶ N') :
    F.presheafHom M N ⟶ F.presheafHom M N' where
  app T := TypeCat.ofHom fun p ↦ p ≫ (F.map T.unop.hom.op.toLoc).toFunctor.map φ
  naturality T T' g := by
    ext p
    dsimp
    rw [pullHom_comp _ _ g.unop.left T'.unop.hom T'.unop.hom T'.unop.hom (Over.w g.unop)
      (Over.w g.unop) (Over.w g.unop), pullHom_map]

lemma presheafHomPostcomp_app_apply (M : F.obj (.mk (op S))) {N N' : F.obj (.mk (op S))}
    (φ : N ⟶ N') (T : (Over S)ᵒᵖ) (p : (F.presheafHom M N).obj T) :
    (F.presheafHomPostcomp M φ).app T p = p ≫ (F.map T.unop.hom.op.toLoc).toFunctor.map φ :=
  (rfl)

open MonoidalCategory in
/-- The global section $`T \mapsto \operatorname{hom}(T)^* \psi` of the presheaf of morphisms from
{lean}`N` to {lean}`P` given by a morphism $`\psi : N \longrightarrow P`. -/
def presheafHomGlobalSection {N P : F.obj (.mk (op S))} (ψ : N ⟶ P) :
    𝟙_ ((Over S)ᵒᵖ ⥤ Type _) ⟶ F.presheafHom N P where
  app T := TypeCat.ofHom fun _ ↦ (F.map T.unop.hom.op.toLoc).toFunctor.map ψ
  naturality T T' g := by
    ext
    exact (pullHom_map ψ _ _ _ (Over.w g.unop)).symm

open MonoidalCategory in
lemma presheafHomGlobalSection_app_apply {N P : F.obj (.mk (op S))} (ψ : N ⟶ P)
    (T : (Over S)ᵒᵖ) (p : (𝟙_ ((Over S)ᵒᵖ ⥤ Type _)).obj T) :
    (presheafHomGlobalSection ψ).app T p = (F.map T.unop.hom.op.toLoc).toFunctor.map ψ := (rfl)

/-- Postcomposition with the pullbacks of {lean}`ψ` is composition of local morphisms with the
global section {lean}`presheafHomGlobalSection ψ`. -/
lemma presheafHomPostcomp_eq_lift_comp_presheafHomComp {M N P : F.obj (.mk (op S))}
    (ψ : N ⟶ P) :
    F.presheafHomPostcomp M ψ = CartesianMonoidalCategory.lift (𝟙 _)
      (CartesianMonoidalCategory.toUnit _ ≫ presheafHomGlobalSection ψ) ≫
        presheafHomComp M N P := by
  ext T a
  exact (F.presheafHomPostcomp_app_apply M ψ T a).trans
    (presheafHomComp_app_apply M N P T ((CartesianMonoidalCategory.lift (𝟙 _)
      (CartesianMonoidalCategory.toUnit _ ≫ presheafHomGlobalSection ψ)).app T a)).symm

/-- The pullback of the comparison isomorphism $`f^* (p^* N) \longrightarrow k^* N` (for
$`f \gg p = k`) is the comparison isomorphism. -/
@[simp]
lemma pullHom_mapComp'_inv ⦃Z X : C⦄ (p : X ⟶ Z) (N : F.obj (.mk (op Z))) ⦃Y : C⦄ (f : Y ⟶ X)
    (k : Y ⟶ Z) (hk : f ≫ p = k) ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf : Y' ⟶ X) (gk : Y' ⟶ Z)
    (hgf : g ≫ f = gf) (hgk : g ≫ k = gk) :
    pullHom (M₁ := (F.map p.op.toLoc).toFunctor.obj N) (M₂ := N)
      ((F.mapComp' p.op.toLoc f.op.toLoc k.op.toLoc (by rw [← hk]; rfl)).inv.toNatTrans.app N)
        g gf gk hgf hgk =
      (F.mapComp' p.op.toLoc gf.op.toLoc gk.op.toLoc
        (by rw [← hgk, ← hgf, ← hk]; simp [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app
          N := by
  subst hk hgf hgk
  rw [F.mapComp'₀₁₃_inv_app (f₀₁ := p.op.toLoc) (f₁₂ := f.op.toLoc) (f₂₃ := g.op.toLoc)
    (f₀₂ := (f ≫ p).op.toLoc) (f₁₃ := (g ≫ f).op.toLoc) (h₀₂ := rfl) (h₁₃ := rfl)
    (hf := by simp [← Quiver.Hom.comp_toLoc, ← op_comp])]
  simp [pullHom]

/-- The pullback of the comparison isomorphism $`k^* N \longrightarrow f^* (p^* N)` (for
$`f \gg p = k`) is the comparison isomorphism. -/
@[simp]
lemma pullHom_mapComp'_hom ⦃Z X : C⦄ (p : X ⟶ Z) (N : F.obj (.mk (op Z))) ⦃Y : C⦄ (f : Y ⟶ X)
    (k : Y ⟶ Z) (hk : f ≫ p = k) ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf : Y' ⟶ X) (gk : Y' ⟶ Z)
    (hgf : g ≫ f = gf) (hgk : g ≫ k = gk) :
    pullHom (M₁ := N) (M₂ := (F.map p.op.toLoc).toFunctor.obj N)
      ((F.mapComp' p.op.toLoc f.op.toLoc k.op.toLoc (by rw [← hk]; rfl)).hom.toNatTrans.app N)
        g gk gf hgk hgf =
      (F.mapComp' p.op.toLoc gf.op.toLoc gk.op.toLoc
        (by rw [← hgk, ← hgf, ← hk]; simp [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app
          N := by
  subst hk hgf hgk
  rw [F.mapComp'₀₁₃_hom_app (f₀₁ := p.op.toLoc) (f₁₂ := f.op.toLoc) (f₂₃ := g.op.toLoc)
    (f₀₂ := (f ≫ p).op.toLoc) (f₁₃ := (g ≫ f).op.toLoc) (h₀₂ := rfl) (h₁₃ := rfl)
    (hf := by simp [← Quiver.Hom.comp_toLoc, ← op_comp])]
  simp [pullHom]

/-- Conjugating a local morphism $`w : y_1^* M \longrightarrow y_1^* N`, for
$`y_1 = (z \gg q) \gg x`, by the comparison isomorphisms of {lean}`F` along {lean}`x` and
$`z \gg q`, then along {lean}`q` and {lean}`z`, and then by the pullback along {lean}`z` of the
comparison isomorphism along {lean}`x` and {lean}`q` (with $`q \gg x = x'`), is conjugating its
pullback $`\operatorname{pullHom}(w, g)` along $`g = 𝟙` by the comparison isomorphism along
{lean}`x'` and {lean}`z`. -/
lemma mapComp'_conj_eq_pullHom {X₀ X₁ X₂ Y : C} (x : X₁ ⟶ X₀) (q : X₂ ⟶ X₁) (x' : X₂ ⟶ X₀)
    (hx' : q ≫ x = x') (z : Y ⟶ X₂) (y₁ y₂ : Y ⟶ X₀) (h₁ : (z ≫ q) ≫ x = y₁)
    (h₂ : z ≫ x' = y₂) (g : Y ⟶ Y) (hg : g = 𝟙 Y) (M N : F.obj (.mk (op X₀)))
    (w : (F.map y₁.op.toLoc).toFunctor.obj M ⟶ (F.map y₁.op.toLoc).toFunctor.obj N) :
    (F.map z.op.toLoc).toFunctor.map ((F.mapComp' x.op.toLoc q.op.toLoc x'.op.toLoc
        (by rw [← hx']; rfl)).hom.toNatTrans.app M) ≫
      ((F.mapComp' q.op.toLoc z.op.toLoc (z ≫ q).op.toLoc).inv.toNatTrans.app _ ≫
        ((F.mapComp' x.op.toLoc (z ≫ q).op.toLoc y₁.op.toLoc
          (by rw [← h₁]; rfl)).inv.toNatTrans.app M ≫ w ≫
            (F.mapComp' x.op.toLoc (z ≫ q).op.toLoc y₁.op.toLoc
              (by rw [← h₁]; rfl)).hom.toNatTrans.app N) ≫
        (F.mapComp' q.op.toLoc z.op.toLoc (z ≫ q).op.toLoc).hom.toNatTrans.app _) ≫
      (F.map z.op.toLoc).toFunctor.map ((F.mapComp' x.op.toLoc q.op.toLoc x'.op.toLoc
        (by rw [← hx']; rfl)).inv.toNatTrans.app N) =
    (F.mapComp' x'.op.toLoc z.op.toLoc y₂.op.toLoc (by rw [← h₂]; rfl)).inv.toNatTrans.app M ≫
      pullHom w g y₂ y₂ (by rw [hg, Category.id_comp, ← h₁, ← h₂, ← hx', Category.assoc])
          (by rw [hg, Category.id_comp, ← h₁, ← h₂, ← hx', Category.assoc]) ≫
        (F.mapComp' x'.op.toLoc z.op.toLoc y₂.op.toLoc
          (by rw [← h₂]; rfl)).hom.toNatTrans.app N := by
  subst hg hx'
  obtain rfl : y₂ = y₁ := by rw [← h₁, ← h₂, Category.assoc]
  rw [pullHom_id]
  have hM' : (F.map z.op.toLoc).toFunctor.map
      ((F.mapComp' x.op.toLoc q.op.toLoc (q ≫ x).op.toLoc).hom.toNatTrans.app M) ≫
      (F.mapComp' q.op.toLoc z.op.toLoc (z ≫ q).op.toLoc).inv.toNatTrans.app _ ≫
        (F.mapComp' x.op.toLoc (z ≫ q).op.toLoc y₂.op.toLoc
          (by rw [← h₁]; rfl)).inv.toNatTrans.app M =
      (F.mapComp' (q ≫ x).op.toLoc z.op.toLoc y₂.op.toLoc
        (by rw [← h₂]; rfl)).inv.toNatTrans.app M := by
    exact (F.mapComp'₀₂₃_inv_app x.op.toLoc q.op.toLoc z.op.toLoc
      (q ≫ x).op.toLoc (z ≫ q).op.toLoc y₂.op.toLoc rfl rfl (by rw [← h₂]; rfl) M).symm
  have hN' : (F.mapComp' x.op.toLoc (z ≫ q).op.toLoc y₂.op.toLoc
        (by rw [← h₁]; rfl)).hom.toNatTrans.app N ≫
      (F.mapComp' q.op.toLoc z.op.toLoc (z ≫ q).op.toLoc).hom.toNatTrans.app _ ≫
        (F.map z.op.toLoc).toFunctor.map
          ((F.mapComp' x.op.toLoc q.op.toLoc (q ≫ x).op.toLoc).inv.toNatTrans.app N) =
      (F.mapComp' (q ≫ x).op.toLoc z.op.toLoc y₂.op.toLoc
        (by rw [← h₂]; rfl)).hom.toNatTrans.app N := by
    exact (F.mapComp'₀₂₃_hom_app x.op.toLoc q.op.toLoc z.op.toLoc
      (q ≫ x).op.toLoc (z ≫ q).op.toLoc y₂.op.toLoc rfl rfl (by rw [← h₂]; rfl) N).symm
  simp only [Category.assoc]
  rw [reassoc_of% hM', hN']

/-- Conjugating a local morphism $`w : y_1^* M \longrightarrow y_1^* N`, for $`y_1 = z \gg 𝟙`, by
the comparison isomorphism of {lean}`F` along $`𝟙` and {lean}`z` is conjugating its pullback
$`\operatorname{pullHom}(w, g)` along $`g = 𝟙` by the pullback along {lean}`z` of the unit
isomorphism of {lean}`F`. -/
lemma mapComp'_conj_eq_mapId'_conj_pullHom {X₀ Y : C} (z : Y ⟶ X₀) (y₁ : Y ⟶ X₀)
    (h₁ : z ≫ 𝟙 X₀ = y₁) (g : Y ⟶ Y) (hg : g = 𝟙 Y) (M N : F.obj (.mk (op X₀)))
    (w : (F.map y₁.op.toLoc).toFunctor.obj M ⟶ (F.map y₁.op.toLoc).toFunctor.obj N) :
    (F.mapComp' (𝟙 X₀).op.toLoc z.op.toLoc y₁.op.toLoc (by rw [← h₁]; rfl)).inv.toNatTrans.app M ≫
        w ≫ (F.mapComp' (𝟙 X₀).op.toLoc z.op.toLoc y₁.op.toLoc
          (by rw [← h₁]; rfl)).hom.toNatTrans.app N =
      (F.map z.op.toLoc).toFunctor.map
          ((F.mapId' (𝟙 X₀).op.toLoc (by simp)).hom.toNatTrans.app M) ≫
        pullHom w g z z (by rw [hg, Category.id_comp, ← h₁, Category.comp_id])
          (by rw [hg, Category.id_comp, ← h₁, Category.comp_id]) ≫ (F.map z.op.toLoc).toFunctor.map
          ((F.mapId' (𝟙 X₀).op.toLoc (by simp)).inv.toNatTrans.app N) := by
  subst hg
  obtain rfl : y₁ = z := by rw [← h₁, Category.comp_id]
  rw [pullHom_id]
  have hM' : (F.mapComp' (𝟙 X₀).op.toLoc y₁.op.toLoc y₁.op.toLoc
      (by simp)).inv.toNatTrans.app M = (F.map y₁.op.toLoc).toFunctor.map
        ((F.mapId' (𝟙 X₀).op.toLoc (by simp)).hom.toNatTrans.app M) := by
    simpa only [op_id, Quiver.Hom.id_toLoc, mapId'_eq_mapId] using
      F.mapComp'_id_comp_inv_app y₁.op.toLoc M
  have hN' : (F.mapComp' (𝟙 X₀).op.toLoc y₁.op.toLoc y₁.op.toLoc
      (by simp)).hom.toNatTrans.app N = (F.map y₁.op.toLoc).toFunctor.map
        ((F.mapId' (𝟙 X₀).op.toLoc (by simp)).inv.toNatTrans.app N) := by
    simpa only [op_id, Quiver.Hom.id_toLoc, mapId'_eq_mapId] using
      F.mapComp'_id_comp_hom_app y₁.op.toLoc N
  rw [hM', hN']
variable (F) in
/-- The presheaves of morphisms out of {lean}`M`, as a functor of the target:
{lean}`fun N ↦ F.presheafHom M N`, with $`\varphi : N \longrightarrow N'` acting by postcomposition
({name}`Pseudofunctor.presheafHomPostcomp`). -/
@[expose, simps]
def presheafHomFunctor (M : F.obj (.mk (op S))) :
    F.obj (.mk (op S)) ⥤ (Over S)ᵒᵖ ⥤ Type _ where
  obj N := F.presheafHom M N
  map φ := F.presheafHomPostcomp M φ
  map_id N := by
    ext T p
    simp [presheafHomPostcomp]
  map_comp φ ψ := by
    ext T p
    simp [presheafHomPostcomp]

variable (F) in
/-- For a prestack, the sheaves of morphisms out of {lean}`M`, as a functor of the target:
{lean}`fun N ↦ F.sheafHom J M N`, with morphisms acting by postcomposition. -/
@[expose]
def sheafHomFunctor (J : GrothendieckTopology C) [F.IsPrestack J] (M : F.obj (.mk (op S))) :
    F.obj (.mk (op S)) ⥤ Sheaf (J.over S) (Type _) :=
  ObjectProperty.lift _ (F.presheafHomFunctor M) fun N ↦ IsPrestack.isSheaf J M N

@[simp]
lemma sheafHomFunctor_obj (J : GrothendieckTopology C) [F.IsPrestack J] (M N : F.obj (.mk (op S))) :
    (F.sheafHomFunctor J M).obj N = F.sheafHom J M N :=
  (rfl)

@[simp]
lemma sheafHomFunctor_map_hom (J : GrothendieckTopology C) [F.IsPrestack J]
    (M : F.obj (.mk (op S))) {N N' : F.obj (.mk (op S))} (φ : N ⟶ N') :
    ((F.sheafHomFunctor J M).map φ).hom = F.presheafHomPostcomp M φ :=
  (rfl)

/-- The inverse of Mathlib's comparison $`\operatorname{overMapCompPresheafHomIso}(M, N, q)` at
{lean}`T` over {lean}`S'`: a local morphism {lean}`p` from $`t^* (q^* M)` to $`t^* (q^* N)` goes to
$`k(M) \gg p \gg k(N)^{-1}`, where $`k` is the composition isomorphism
$`F(t \gg q) \cong F(t) \circ F(q)`. -/
lemma overMapCompPresheafHomIso_inv_app (M N : F.obj (.mk (op S))) {S' : C} (q : S' ⟶ S)
    (T : (Over S')ᵒᵖ)
    (p : (F.presheafHom ((F.map q.op.toLoc).toFunctor.obj M)
      ((F.map q.op.toLoc).toFunctor.obj N)).obj T) :
    (F.overMapCompPresheafHomIso M N q).inv.app T p =
      (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).hom.toNatTrans.app M ≫ p ≫
        (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).inv.toNatTrans.app N := by
  -- Mathlib's definition has no component lemmas; its inverse component is this composite.
  dsimp [overMapCompPresheafHomIso]
  rfl

namespace LocallyDiscreteOpToCat

/-- {name}`pullHom` sends an isomorphism to an isomorphism. -/
instance isIso_pullHom ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂) [IsIso φ]
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) : IsIso (pullHom φ g gf₁ gf₂ hgf₁ hgf₂) :=
  ⟨pullHom (inv φ) g gf₂ gf₁ hgf₂ hgf₁, by simp [← pullHom_comp], by simp [← pullHom_comp]⟩

/-- $`\operatorname{pullHom}(\varphi, g)` is an isomorphism exactly when the pullback $`g^* \varphi`
is. -/
lemma isIso_pullHom_iff ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) :
    IsIso (pullHom φ g gf₁ gf₂ hgf₁ hgf₂) ↔ IsIso ((F.map g.op.toLoc).toFunctor.map φ) := by
  rw [map_eq_pullHom φ g gf₁ gf₂ hgf₁ hgf₂]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]

/-- {name}`pullHom` commutes with taking inverses. -/
@[simp]
lemma inv_pullHom ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂) [IsIso φ]
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) :
    inv (pullHom φ g gf₁ gf₂ hgf₁ hgf₂) = pullHom (inv φ) g gf₂ gf₁ hgf₂ hgf₁ :=
  IsIso.inv_eq_of_hom_inv_id (by simp [← pullHom_comp])

end LocallyDiscreteOpToCat

/-- If there are morphisms from {lean}`M` to {lean}`N` after pullback along every arrow of a
covering sieve of {lean}`S`, the objects of {lean}`Over S` over which the presheaf of morphisms from
{lean}`M` to {lean}`N` has a section cover the slice site {lean}`(Over S, J.over S)`. -/
lemma coversTop_presheafHom {J : GrothendieckTopology C} {M N : F.obj (.mk (op S))}
    (h : ∃ R ∈ J S, ∀ ⦃V : C⦄ (f : V ⟶ S), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj M ⟶ (F.map f.op.toLoc).toFunctor.obj N)) :
    (J.over S).CoversTop
      fun T : {T : Over S // Nonempty ((F.presheafHom M N).obj (op T))} ↦ T.val := by
  obtain ⟨R, hR, hMN⟩ := h
  intro T
  rw [GrothendieckTopology.mem_over_iff]
  refine J.superset_covering (fun V g hg ↦ ?_) (J.pullback_stable T.hom hR)
  rw [Sieve.overEquiv_iff]
  exact ⟨⟨Over.mk (g ≫ T.hom), (hMN _ hg)⟩, ⟨𝟙 _⟩⟩

/-- If {lean}`F` satisfies descent of morphisms for a presieve {lean}`R`, two morphisms
$`M_1 \longrightarrow M_2` in {lean}`F.obj (.mk (op W))` are equal if their pullbacks along every
morphism in {lean}`R` agree. -/
lemma IsPrestackFor.hom_ext {W : C} {M₁ M₂ : F.obj (.mk (op W))} {R : Presieve W}
    (hR : F.IsPrestackFor R) {φ ψ : M₁ ⟶ M₂}
    (h : ∀ ⦃Z : C⦄ (r : Z ⟶ W), R r →
      (F.map r.op.toLoc).toFunctor.map φ = (F.map r.op.toLoc).toFunctor.map ψ) :
    φ = ψ :=
  hR.fullyFaithful.map_injective (DescentData.hom_ext fun r ↦ h r.obj.hom r.property)

/-- If {lean}`F` satisfies descent of morphisms for a sieve {lean}`R`, a family of morphisms
$`r^* M_1 \longrightarrow r^* M_2` over {lean}`R` that is compatible with {name}`pullHom` descends
to a unique morphism $`M_1 \longrightarrow M_2`. -/
lemma IsPrestackFor.existsUnique_map_eq {W : C} {M₁ M₂ : F.obj (.mk (op W))} {R : Sieve W}
    (hR : F.IsPrestackFor R.arrows)
    (m : ∀ ⦃Z : C⦄ (r : Z ⟶ W), R r →
      ((F.map r.op.toLoc).toFunctor.obj M₁ ⟶ (F.map r.op.toLoc).toFunctor.obj M₂))
    (hm : ∀ ⦃Z' Z : C⦄ (g : Z' ⟶ Z) (r : Z ⟶ W) (hr : R r),
      m (g ≫ r) (R.downward_closed hr g) = pullHom (m r hr) g (g ≫ r) (g ≫ r) rfl rfl) :
    ∃! φ : M₁ ⟶ M₂, ∀ ⦃Z : C⦄ (r : Z ⟶ W) (hr : R r),
      (F.map r.op.toLoc).toFunctor.map φ = m r hr := by
  have hsh := (F.isPrestackFor_iff_isSheafFor R).1 hR M₁ M₂
  have mem_hom {Z : Over W} {g : Z ⟶ Over.mk (𝟙 W)}
      (hg : ((Sieve.overEquiv (Over.mk (𝟙 W))).symm R).arrows g) : R Z.hom := by
    have hg' : R g.left := (Sieve.overEquiv_symm_iff R g).1 hg
    rw [← Over.w g]
    simpa using hg'
  let x : Presieve.FamilyOfElements (F.presheafHom M₁ M₂)
      ((Sieve.overEquiv (Over.mk (𝟙 W))).symm R).arrows := fun _ _ hg ↦ m _ (mem_hom hg)
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Z Z' g f hg
    rw [presheafHom_map]
    dsimp only [TypeCat.ofHom_apply, Quiver.Hom.unop_op, x]
    have haux : ∀ {w : Z'.left ⟶ W} (hw : f.left ≫ Z.hom = w),
        m w (by rw [← hw]; exact R.downward_closed (mem_hom hg) f.left) =
          pullHom (m Z.hom (mem_hom hg)) f.left w w hw hw := by
      rintro w rfl
      exact hm f.left Z.hom (mem_hom hg)
    exact haux (Over.w f)
  obtain ⟨y, hy, _⟩ := hsh x hx
  let φ : M₁ ⟶ M₂ := F.presheafHomObjHomEquiv.symm y
  have hφ : ∀ ⦃Z : C⦄ (r : Z ⟶ W) (hr : R r), (F.map r.op.toLoc).toFunctor.map φ = m r hr := by
    intro Z r hr
    let g : Over.mk r ⟶ Over.mk (𝟙 W) := Over.homMk r (Category.comp_id r)
    have hmem : ((Sieve.overEquiv (Over.mk (𝟙 W))).symm R).arrows g :=
      (Sieve.overEquiv_symm_iff R g).2 hr
    have h1 := hy g hmem
    rw [← Equiv.apply_symm_apply F.presheafHomObjHomEquiv y,
      presheafHom_map_presheafHomObjHomEquiv] at h1
    simpa only [x, Over.mk_hom] using h1
  exact ⟨φ, hφ, fun ψ hψ ↦ hR.hom_ext fun Z r hr ↦ (hψ r hr).trans (hφ r hr).symm⟩

namespace IsPrestack

variable {J : GrothendieckTopology C} [F.IsPrestack J]

/-- In a prestack, a morphism is determined by its pullbacks to the members of a covering
sieve. -/
lemma hom_ext {Y : C} {M N : F.obj (.mk (op Y))} {R : Sieve Y} (hR : R ∈ J Y) {φ φ' : M ⟶ N}
    (h : ∀ ⦃T : C⦄ (g : T ⟶ Y), R g →
      (F.map g.op.toLoc).toFunctor.map φ = (F.map g.op.toLoc).toFunctor.map φ') :
    φ = φ' :=
  (F.isPrestackFor' R hR).hom_ext h

/-- In a prestack, an automorphism is determined by its pullbacks to a covering sieve. -/
lemma aut_ext {Y : C} {M : F.obj (.mk (op Y))} {R : Sieve Y} (hR : R ∈ J Y)
    {a a' : Aut M}
    (h : ∀ ⦃T : C⦄ (g : T ⟶ Y), R g →
      (F.map g.op.toLoc).toFunctor.mapAut M a =
        (F.map g.op.toLoc).toFunctor.mapAut M a') : a = a' := by
  apply Aut.ext
  apply Iso.ext
  exact hom_ext hR fun _ g hg ↦ congrArg (fun t ↦ t.asIso.hom) (h g hg)

/-- In a prestack, a family of morphisms over the members of a covering sieve which is compatible
under pullback is the family of pullbacks of a morphism. -/
lemma exists_map_eq {Y : C} {M N : F.obj (.mk (op Y))} {R : Sieve Y} (hR : R ∈ J Y)
    (s : ∀ ⦃T : C⦄ (g : T ⟶ Y), R g →
      ((F.map g.op.toLoc).toFunctor.obj M ⟶ (F.map g.op.toLoc).toFunctor.obj N))
    (hs : ∀ ⦃T : C⦄ (g : T ⟶ Y) (hg : R g) ⦃T' : C⦄ (h : T' ⟶ T) (g' : T' ⟶ Y) (hg' : R g')
      (e : h ≫ g = g'), pullHom (s g hg) h g' g' e e = s g' hg') :
    ∃ φ : M ⟶ N, ∀ ⦃T : C⦄ (g : T ⟶ Y) (hg : R g),
      (F.map g.op.toLoc).toFunctor.map φ = s g hg := by
  obtain ⟨φ, hφ, _⟩ := (F.isPrestackFor' R hR).existsUnique_map_eq s
    fun Z' Z g r hr ↦ (hs r hr g (g ≫ r) (R.downward_closed hr g) rfl).symm
  exact ⟨φ, hφ⟩

/-- In a prestack, a morphism whose pullbacks along the arrows of a covering sieve are isomorphisms
is an isomorphism. -/
lemma isIso_of_isIso_map {Y : C} {M N : F.obj (.mk (op Y))} {R : Sieve Y} (hR : R ∈ J Y)
    (φ : M ⟶ N)
    (h : ∀ ⦃Z : C⦄ (f : Z ⟶ Y), R f → IsIso ((F.map f.op.toLoc).toFunctor.map φ)) : IsIso φ := by
  obtain ⟨ψ, hψ⟩ := exists_map_eq hR
    (fun Z f hf ↦ have := h f hf; inv ((F.map f.op.toLoc).toFunctor.map φ))
    fun Z f hf Z' g f' hf' e ↦ by
      have := h f hf
      have := h f' hf'
      rw [← inv_pullHom]
      exact IsIso.inv_eq_inv.2 (pullHom_map φ f g f' e)
  refine ⟨ψ, hom_ext hR fun Z f hf ↦ ?_, hom_ext hR fun Z f hf ↦ ?_⟩ <;>
  · have := h f hf
    simp [hψ f hf]

variable ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄
  ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄

/-- In a prestack, a local morphism $`f_1^* M_1 \longrightarrow f_2^* M_2` is determined by its
pullbacks to the members of a covering sieve. -/
lemma pullHom_ext {R : Sieve Y} (hR : R ∈ J Y)
    {φ φ' : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂}
    (h : ∀ ⦃T : C⦄ (g : T ⟶ Y), R g →
      pullHom φ g (g ≫ f₁) (g ≫ f₂) = pullHom φ' g (g ≫ f₁) (g ≫ f₂)) :
    φ = φ' :=
  hom_ext hR fun T g hg ↦ by simpa [pullHom, cancel_epi, cancel_mono] using h g hg

/-- In a prestack, a family of local morphisms $`gf_1^* M_1 \longrightarrow gf_2^* M_2` indexed by
the members $`g` of a covering sieve of {lean}`Y` (with $`gf_1 = g \gg f_1` and $`gf_2 = g \gg f_2`)
which is compatible under pullback is the family of pullbacks of a local morphism
$`f_1^* M_1 \longrightarrow f_2^* M_2`. -/
lemma exists_pullHom_eq {R : Sieve Y} (hR : R ∈ J Y)
    (s : ∀ ⦃T : C⦄ (g : T ⟶ Y) (gf₁ : T ⟶ X₁) (gf₂ : T ⟶ X₂), g ≫ f₁ = gf₁ → g ≫ f₂ = gf₂ →
      R g → ((F.map gf₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map gf₂.op.toLoc).toFunctor.obj M₂))
    (hs : ∀ ⦃T : C⦄ (g : T ⟶ Y) (gf₁ : T ⟶ X₁) (gf₂ : T ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
      (hgf₂ : g ≫ f₂ = gf₂) (hg : R g) ⦃T' : C⦄ (h : T' ⟶ T) (g' : T' ⟶ Y) (g'f₁ : T' ⟶ X₁)
      (g'f₂ : T' ⟶ X₂) (hg'f₁ : g' ≫ f₁ = g'f₁) (hg'f₂ : g' ≫ f₂ = g'f₂) (hg' : R g')
      (e : h ≫ g = g'),
      pullHom (s g gf₁ gf₂ hgf₁ hgf₂ hg) h g'f₁ g'f₂ (by rw [← hgf₁, ← hg'f₁, ← e, Category.assoc])
        (by rw [← hgf₂, ← hg'f₂, ← e, Category.assoc]) = s g' g'f₁ g'f₂ hg'f₁ hg'f₂ hg') :
    ∃ φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂,
      ∀ ⦃T : C⦄ (g : T ⟶ Y) (gf₁ : T ⟶ X₁) (gf₂ : T ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
        (hgf₂ : g ≫ f₂ = gf₂) (hg : R g),
        pullHom φ g gf₁ gf₂ hgf₁ hgf₂ = s g gf₁ gf₂ hgf₁ hgf₂ hg := by
  obtain ⟨φ, hφ⟩ := exists_map_eq hR
    (fun T g hg ↦ (F.mapComp' f₁.op.toLoc g.op.toLoc (g ≫ f₁).op.toLoc).inv.toNatTrans.app M₁ ≫
      s g _ _ rfl rfl hg ≫
        (F.mapComp' f₂.op.toLoc g.op.toLoc (g ≫ f₂).op.toLoc).hom.toNatTrans.app M₂)
    (fun T g hg T' h g' hg' e ↦ by
      subst e
      rw [← hs g _ _ rfl rfl hg h _ _ _ rfl rfl hg' rfl,
        pullHom_comp _ _ h (h ≫ g) ((h ≫ g) ≫ f₁) (h ≫ g) rfl (Category.assoc _ _ _).symm rfl,
        pullHom_comp _ _ h ((h ≫ g) ≫ f₁) ((h ≫ g) ≫ f₂) (h ≫ g) (Category.assoc _ _ _).symm
          (Category.assoc _ _ _).symm rfl]
      simp only [pullHom_mapComp'_inv, pullHom_mapComp'_hom])
  refine ⟨φ, fun T g gf₁ gf₂ hgf₁ hgf₂ hg ↦ ?_⟩
  subst hgf₁ hgf₂
  rw [pullHom, hφ g hg]
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id,
    Cat.Hom.hom_inv_id_toNatTrans_app_assoc]

/-- In a prestack, the local morphism $`f_1^* M_1 \longrightarrow f_2^* M_2` glued from a compatible
family of local morphisms over the members of a covering sieve, see
{name}`IsPrestack.exists_pullHom_eq`. -/
noncomputable def glue {R : Sieve Y} (hR : R ∈ J Y)
    (s : ∀ ⦃T : C⦄ (g : T ⟶ Y) (gf₁ : T ⟶ X₁) (gf₂ : T ⟶ X₂), g ≫ f₁ = gf₁ → g ≫ f₂ = gf₂ →
      R g → ((F.map gf₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map gf₂.op.toLoc).toFunctor.obj M₂))
    (hs : ∀ ⦃T : C⦄ (g : T ⟶ Y) (gf₁ : T ⟶ X₁) (gf₂ : T ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
      (hgf₂ : g ≫ f₂ = gf₂) (hg : R g) ⦃T' : C⦄ (h : T' ⟶ T) (g' : T' ⟶ Y) (g'f₁ : T' ⟶ X₁)
      (g'f₂ : T' ⟶ X₂) (hg'f₁ : g' ≫ f₁ = g'f₁) (hg'f₂ : g' ≫ f₂ = g'f₂) (hg' : R g')
      (e : h ≫ g = g'),
      pullHom (s g gf₁ gf₂ hgf₁ hgf₂ hg) h g'f₁ g'f₂ (by rw [← hgf₁, ← hg'f₁, ← e, Category.assoc])
        (by rw [← hgf₂, ← hg'f₂, ← e, Category.assoc]) = s g' g'f₁ g'f₂ hg'f₁ hg'f₂ hg') :
    (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂ :=
  (exists_pullHom_eq hR s hs).choose

/-- The pullbacks of the glued local morphism are the given local morphisms. -/
lemma pullHom_glue {R : Sieve Y} (hR : R ∈ J Y)
    (s : ∀ ⦃T : C⦄ (g : T ⟶ Y) (gf₁ : T ⟶ X₁) (gf₂ : T ⟶ X₂), g ≫ f₁ = gf₁ → g ≫ f₂ = gf₂ →
      R g → ((F.map gf₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map gf₂.op.toLoc).toFunctor.obj M₂))
    (hs : ∀ ⦃T : C⦄ (g : T ⟶ Y) (gf₁ : T ⟶ X₁) (gf₂ : T ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
      (hgf₂ : g ≫ f₂ = gf₂) (hg : R g) ⦃T' : C⦄ (h : T' ⟶ T) (g' : T' ⟶ Y) (g'f₁ : T' ⟶ X₁)
      (g'f₂ : T' ⟶ X₂) (hg'f₁ : g' ≫ f₁ = g'f₁) (hg'f₂ : g' ≫ f₂ = g'f₂) (hg' : R g')
      (e : h ≫ g = g'),
      pullHom (s g gf₁ gf₂ hgf₁ hgf₂ hg) h g'f₁ g'f₂ (by rw [← hgf₁, ← hg'f₁, ← e, Category.assoc])
        (by rw [← hgf₂, ← hg'f₂, ← e, Category.assoc]) = s g' g'f₁ g'f₂ hg'f₁ hg'f₂ hg')
    ⦃T : C⦄ (g : T ⟶ Y) (gf₁ : T ⟶ X₁) (gf₂ : T ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) (hg : R g) :
    pullHom (glue hR s hs) g gf₁ gf₂ hgf₁ hgf₂ = s g gf₁ gf₂ hgf₁ hgf₂ hg :=
  (exists_pullHom_eq hR s hs).choose_spec g gf₁ gf₂ hgf₁ hgf₂ hg

end IsPrestack

end

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- A prestack for a Grothendieck topology {lean}`J₂` is a prestack for any coarser topology
$`J_1 \le J_2`.
-/
lemma IsPrestack.of_le {J₁ J₂ : GrothendieckTopology C} (h : J₁ ≤ J₂) [F.IsPrestack J₂] :
    F.IsPrestack J₁ :=
  .of_isPrestackFor fun _ R hR ↦ F.isPrestackFor' R (h _ hR)

variable (F) in
/-- Every pseudofunctor satisfies descent of morphisms for the maximal presieve $`\top`. -/
@[simp]
lemma isPrestackFor_top (S : C) : F.IsPrestackFor (⊤ : Presieve S) := by
  rw [← IsPrestackFor_generate_iff, Sieve.generate_top, isPrestackFor_iff_isSheafFor]
  intro M N
  simpa using Presieve.isSheafFor_top (F.presheafHom M N)

/-- *Transitivity of {name}`IsPrestackFor` along {lean}`J`-covering compositions.* If {lean}`F` is a
prestack for {lean}`J`, {lean}`F` satisfies descent of morphisms for {lean}`p : ∀ j, Y j ⟶ S`, and
each {lean}`fun j ↦ (u j : ∀ k, X j k ⟶ Y j)` is a {lean}`J`-covering family, then {lean}`F`
satisfies descent of morphisms for the composite family $`u j k \gg p j`. -/
theorem IsPrestackFor.comp {J : GrothendieckTopology C} [F.IsPrestack J]
    {S : C} {κ : Type t} {Y : κ → C} {p : ∀ j, Y j ⟶ S} (hp : F.IsPrestackFor (.ofArrows Y p))
    {ι : κ → Type t'} {X : ∀ j, ι j → C} (u : ∀ j k, X j k ⟶ Y j)
    (hu : ∀ j, Sieve.ofArrows (X j) (u j) ∈ J (Y j)) :
    F.IsPrestackFor (.ofArrows (fun jk : Σ j, ι j ↦ X jk.1 jk.2)
      (fun jk ↦ u jk.1 jk.2 ≫ p jk.1)) := by
  let S₁ : Sieve S := Sieve.ofArrows Y p
  let S₂ : Sieve S := Sieve.ofArrows (fun jk : Σ j, ι j ↦ X jk.1 jk.2)
    (fun jk ↦ u jk.1 jk.2 ≫ p jk.1)
  have hle : S₂ ≤ S₁ := Sieve.ofArrows_le_iff.2 fun jk ↦
    ⟨Y jk.1, u jk.1 jk.2, p jk.1, Presieve.ofArrows.mk jk.1, rfl⟩
  rw [← IsPrestackFor_generate_iff, isPrestackFor_iff_isSheafFor]
  intro M N
  refine Presieve.isSheafFor_trans (F.presheafHom M N)
    ((Sieve.overEquiv (Over.mk (𝟙 S))).symm S₁)
    ((Sieve.overEquiv (Over.mk (𝟙 S))).symm S₂)
    ((F.isPrestackFor_iff_isSheafFor S₁).1 ((F.IsPrestackFor_generate_iff _).2 hp) M N)
    (fun Z f hf ↦ ?_) (fun Z f hf ↦ ?_)
  · rw [Sieve.pullback_eq_top_of_mem _ ((Sieve.overEquiv _).symm.monotone hle _ hf)]
    exact Presieve.isSeparatedFor_top _
  · obtain ⟨_, a, _, ⟨j⟩, ha⟩ := (Sieve.overEquiv_symm_iff S₁ f).1 hf
    have hmem : S₂.pullback f.left ∈ J Z.left := by
      refine J.superset_covering ?_ (J.pullback_stable a (hu j))
      rintro W r ⟨_, b, _, ⟨k⟩, hb⟩
      exact ⟨X j k, b, u j k ≫ p j, Presieve.ofArrows.mk (⟨j, k⟩ : Σ j, ι j),
        by rw [← Category.assoc, hb, Category.assoc, ha]⟩
    refine IsPrestackFor.isSheafFor' Z ?_ M N
    rw [Sieve.overEquiv_pullback, OrderIso.apply_symm_apply]
    exact F.isPrestackFor' _ hmem

/-- *Refinement for {name}`IsPrestackFor`.* If $`R_1 \le R_2` are presieves on {lean}`S`, {lean}`F`
satisfies descent of morphisms for {lean}`R₁`, and restriction along
{lean}`fun {Y : C} (g : Y ⟶ S) ↦ (Sieve.generate R₁).pullback g` is jointly injective on morphisms
for every arrow $`g` in {lean}`R₂`, then {lean}`F` satisfies descent of morphisms for {lean}`R₂`. -/
theorem IsPrestackFor.of_le {S : C} {R₁ R₂ : Presieve S}
    (h₁ : F.IsPrestackFor R₁) (h : R₁ ≤ R₂)
    (h₂ : ∀ ⦃Y : C⦄ (g : Y ⟶ S), R₂ g →
      ∀ ⦃M N : F.obj (.mk (op Y))⦄ {φ ψ : M ⟶ N},
        (∀ ⦃Z : C⦄ (r : Z ⟶ Y), (Sieve.generate R₁).pullback g r →
          (F.map r.op.toLoc).toFunctor.map φ = (F.map r.op.toLoc).toFunctor.map ψ) → φ = ψ) :
    F.IsPrestackFor R₂ := by
  rw [← IsPrestackFor_generate_iff, isPrestackFor_iff_isSheafFor] at h₁ ⊢
  intro M N
  rw [Sieve.overEquiv_symm_generate, ← Presieve.isSheafFor_iff_generate]
  have h₁' := h₁ M N
  rw [Sieve.overEquiv_symm_generate, ← Presieve.isSheafFor_iff_generate] at h₁'
  refine Presieve.isSheafFor_of_factorsThru (F.presheafHom M N)
    (Presieve.factorsThru_of_le _ _ fun _ _ hf ↦ h _ _ hf) h₁'
    fun Y g hg ↦ ⟨((Sieve.overEquiv Y).symm ((Sieve.generate R₁).pullback g.left)).arrows,
      isSeparatedFor_presheafHom_of_hom_ext M N Y ((Sieve.generate R₁).pullback g.left)
        fun {φ ψ} h ↦ h₂ g.left hg h, ?_⟩
  rintro Z f ⟨W, a, b, hb, hab⟩
  exact ⟨Over.mk b,
    Over.homMk a (by
      dsimp at hab ⊢
      rw [hab, ← Over.w f]
      simpa using congrArg (f.left ≫ ·) (Over.w g)),
    Over.homMk b (Category.comp_id b), hb, Over.OverMorphism.ext hab⟩

/-- *Refinement for {name}`IsPrestackFor` (sieve form).* If $`R_1 \le R_2` are sieves on {lean}`S`,
{lean}`F` satisfies descent of morphisms for {lean}`R₁`, and restriction along
{lean}`fun {Y : C} (g : Y ⟶ S) ↦ R₁.pullback g` is jointly injective on morphisms for every arrow
$`g` in {lean}`R₂`, then {lean}`F` satisfies descent of morphisms for {lean}`R₂`. -/
theorem IsPrestackFor.of_le' {S : C} {R₁ R₂ : Sieve S}
    (h₁ : F.IsPrestackFor R₁.arrows) (h : R₁ ≤ R₂)
    (h₂ : ∀ ⦃Y : C⦄ (g : Y ⟶ S), R₂ g →
      ∀ ⦃M N : F.obj (.mk (op Y))⦄ {φ ψ : M ⟶ N},
        (∀ ⦃Z : C⦄ (r : Z ⟶ Y), R₁.pullback g r →
          (F.map r.op.toLoc).toFunctor.map φ = (F.map r.op.toLoc).toFunctor.map ψ) → φ = ψ) :
    F.IsPrestackFor R₂.arrows :=
  h₁.of_le h fun Y g hg M N φ ψ hφ ↦ h₂ g hg fun Z r hr ↦ hφ r (by simpa using hr)

/-- *Base-change locality for {name}`IsPrestackFor` along a $`1`-hypercover (sieve form).* If
{lean}`F` is a prestack for {lean}`J`, {lean}`E` is a {lean}`J`-$`1`-hypercover of {lean}`S`, and a
sieve {lean}`R` on {lean}`S` satisfies {name}`IsPrestackFor` after pullback along every {lean}`E.f`
at $`i` and joint injectivity of restriction after pullback along every
{lean}`fun i j (k : E.I₁ i j) ↦ E.p₁ k ≫ E.f i`, then {lean}`F.IsPrestackFor R.arrows`. -/
theorem IsPrestackFor.of_pullback' {J : GrothendieckTopology C} [F.IsPrestack J]
    {S : C} {R : Sieve S} (E : J.OneHypercover.{t} S)
    (h₁ : ∀ i, F.IsPrestackFor (R.pullback (E.f i)).arrows)
    (h₂ : ∀ ⦃i j : E.I₀⦄ (k : E.I₁ i j),
      ∀ ⦃M N : F.obj (.mk (op (E.Y k)))⦄ {φ ψ : M ⟶ N},
        (∀ ⦃Z : C⦄ (r : Z ⟶ E.Y k), R.pullback (E.p₁ k ≫ E.f i) r →
          (F.map r.op.toLoc).toFunctor.map φ = (F.map r.op.toLoc).toFunctor.map ψ) → φ = ψ) :
    F.IsPrestackFor R.arrows := by
  rw [isPrestackFor_iff_isSheafFor]
  intro M N
  refine (E.over (Over.mk (𝟙 S))).isSheafFor_sieve_of_pullback
    ((isSheaf_iff_isSheaf_of_type _ _).1 (IsPrestack.isSheaf J M N)) (fun i ↦ ?_) (fun i j k ↦ ?_)
  · refine IsPrestackFor.isSheafFor' _ ?_ M N
    rw [Sieve.overEquiv_pullback, OrderIso.apply_symm_apply]
    exact h₁ i
  · rw [← Sieve.overEquiv_symm_pullback]
    exact isSeparatedFor_presheafHom_of_hom_ext M N _ _ fun {φ ψ} h ↦ h₂ k h

/-- *Base-change locality for {name}`IsPrestackFor` along a $`1`-hypercover.* If {lean}`F` is a
prestack for {lean}`J`, {lean}`E` is a {lean}`J`-$`1`-hypercover of {lean}`S`, and a presieve
{lean}`R` on {lean}`S` satisfies {name}`IsPrestackFor` after pullback of {lean}`Sieve.generate R`
along every {lean}`E.f` at $`i` and joint injectivity of restriction after pullback along every
{lean}`fun i j (k : E.I₁ i j) ↦ E.p₁ k ≫ E.f i`, then {lean}`F.IsPrestackFor R`. -/
theorem IsPrestackFor.of_pullback {J : GrothendieckTopology C} [F.IsPrestack J]
    {S : C} {R : Presieve S} (E : J.OneHypercover.{t} S)
    (h₁ : ∀ i, F.IsPrestackFor ((Sieve.generate R).pullback (E.f i)).arrows)
    (h₂ : ∀ ⦃i j : E.I₀⦄ (k : E.I₁ i j),
      ∀ ⦃M N : F.obj (.mk (op (E.Y k)))⦄ {φ ψ : M ⟶ N},
        (∀ ⦃Z : C⦄ (r : Z ⟶ E.Y k), (Sieve.generate R).pullback (E.p₁ k ≫ E.f i) r →
          (F.map r.op.toLoc).toFunctor.map φ = (F.map r.op.toLoc).toFunctor.map ψ) → φ = ψ) :
    F.IsPrestackFor R :=
  (F.IsPrestackFor_generate_iff R).1 (IsPrestackFor.of_pullback' E h₁ h₂)

end CategoryTheory.Pseudofunctor
