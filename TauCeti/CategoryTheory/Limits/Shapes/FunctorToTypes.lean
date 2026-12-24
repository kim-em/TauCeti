/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import scripts.DocRoles

set_option doc.verso true

/-!
# Products, coproducts, and canonical covers of type-valued functors

Complements to {module}`Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes`:

* *Binary products*: the forward map of
  {name (full := CategoryTheory.FunctorToTypes.binaryProductIso)}`FunctorToTypes.binaryProductIso`
  $`F` $`G`, an isomorphism from $`F \times G` to
  {name (full := CategoryTheory.FunctorToTypes.prod)}`FunctorToTypes.prod` $`F` $`G` evaluated at a
  point has the two categorical projections of the point as components
  ({forward}`CategoryTheory.FunctorToTypes.binaryProductIso_hom_app_fst`,
  {forward}`CategoryTheory.FunctorToTypes.binaryProductIso_hom_app_snd`), the counterparts of
  Mathlib's
  {name (full := CategoryTheory.FunctorToTypes.binaryProductIso_inv_comp_fst_apply)}`binaryProductIso_inv_comp_fst_apply`
  and
  {name (full := CategoryTheory.FunctorToTypes.binaryProductIso_inv_comp_snd_apply)}`binaryProductIso_inv_comp_snd_apply`.
* *Indexed products*: the functor of tuples of values {forward}`CategoryTheory.FunctorToTypes.pi`.
* *Indexed coproducts*: the pointwise disjoint union (sigma) functor
  {forward}`CategoryTheory.FunctorToTypes.sigma`, its canonical inclusions
  {forward}`CategoryTheory.FunctorToTypes.sigma.ι`, and
  {forward}`CategoryTheory.FunctorToTypes.isColimitCofanSigma`, showing that it is the categorical
  coproduct in the category of functors from $`C` to $`\operatorname{Type} w`.
* *Canonical cover by corepresentables*: {forward}`CategoryTheory.FunctorToTypes.elementsCover`, the
  epimorphism {forward}`CategoryTheory.FunctorToTypes.elementsCoverMap`, and its pullback along
  $`v : E' \longrightarrow \varphi \ggg E`: the fibres {forward}`CategoryTheory.Functor.fiberOver`
  (with section API under the namespace of {forward}`CategoryTheory.Functor.fiberOver` (such as
  {forward}`CategoryTheory.Functor.fiberOver.hom`), projection
  {forward (full := CategoryTheory.Functor.fiberOverProj)}`fiberOverProj`, and pullback invariance
  {forward (full := CategoryTheory.Functor.fiberOverIsoOfIsPullback)}`fiberOverIsoOfIsPullback`) and
  the fibre cover {forward}`CategoryTheory.Functor.fiberCover` /
  {forward (full := CategoryTheory.Functor.fiberCoverMap)}`fiberCoverMap` /
  {forward (full := CategoryTheory.Functor.fiberCoverComparison)}`fiberCoverComparison`.

## References

* https://github.com/TauCetiProject/TauCeti/pull/50061 (weiwensangsang): adapted from private
  helpers there.
-/

public section

open CategoryTheory Limits

universe w w' v u

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C] (F G : C ⥤ Type w)

/-- The first component of {name}`binaryProductIso` at a point is its first categorical projection.
-/
lemma binaryProductIso_hom_app_fst (c : C) (p : (F ⨯ G).obj c) :
    ((binaryProductIso F G).hom.app c p).fst = (Limits.prod.fst : F ⨯ G ⟶ F).app c p := by
  -- `FunctorToTypes.prod.fst_app` exposes `TypeCat.ofHom`, so `TypeCat.hom_ofHom`/`Fun.coe_mk`
  -- are required (`simpa` without `only` simplifies `binaryProductIso_hom_comp_fst` to `True`).
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.fst_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (binaryProductIso_hom_comp_fst F G) c) p

/-- The second component of {name}`binaryProductIso` at a point is its second categorical
projection. -/
lemma binaryProductIso_hom_app_snd (c : C) (p : (F ⨯ G).obj c) :
    ((binaryProductIso F G).hom.app c p).snd = (Limits.prod.snd : F ⨯ G ⟶ G).app c p := by
  -- Same `TypeCat.ofHom` unfolding as `binaryProductIso_hom_app_fst`.
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, prod.snd_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk] using
    ConcreteCategory.congr_hom (congr_app (binaryProductIso_hom_comp_snd F G) c) p

/-- The functor {lean}`fun A => ∀ i, (F i).obj A` of tuples of values of a family
{lean}`F : I → C ⥤ Type w`.
-/
-- Exposed so that later lemmas see the objects `∀ i, (F i).obj A` and the entrywise maps.
@[expose, simps]
def pi {I : Type w'} (F : I → C ⥤ Type w) : C ⥤ Type (max w w') where
  obj A := ∀ i, (F i).obj A
  map g := ↾fun x i => (F i).map g (x i)

/-- The pointwise disjoint union (sigma) functor {lean}`fun B => Σ j, (X j).obj B` of a family
{lean}`X : J → C ⥤ Type w`. -/
@[expose] def sigma {J : Type w} (X : J → C ⥤ Type w) : C ⥤ Type w where
  obj B := Σ j : J, (X j).obj B
  map g := TypeCat.ofHom fun p ↦ ⟨p.fst, (X p.fst).map g p.snd⟩

/-- Objects of {lean}`sigma X` are dependent pairs {lean}`Σ j, (X j).obj B`. -/
lemma sigma_obj {J : Type w} (X : J → C ⥤ Type w) (B : C) :
    (sigma X).obj B = Σ j : J, (X j).obj B :=
  rfl

/-- Applying {lean}`(sigma X).map g` maps the second component via {lean}`(X j).map g`. -/
@[simp]
lemma sigma_map_apply {J : Type w} (X : J → C ⥤ Type w) {B₁ B₂ : C} (g : B₁ ⟶ B₂)
    (j : J) (x : (X j).obj B₁) :
    (sigma X).map g ⟨j, x⟩ = ⟨j, (X j).map g x⟩ :=
  rfl

/-- The {lean}`j`-th canonical inclusion {lean}`X j ⟶ sigma X`. -/
def sigma.ι {J : Type w} (X : J → C ⥤ Type w) (j : J) :
    X j ⟶ sigma X where
  app _ := TypeCat.ofHom fun x ↦ ⟨j, x⟩

/-- Evaluating {lean}`sigma.ι X j` at {lean}`x` yields $`\langle j, x\rangle`. -/
@[simp]
lemma sigma.ι_app {J : Type w} (X : J → C ⥤ Type w) (j : J) (B : C) (x : (X j).obj B) :
    (sigma.ι X j).app B x = ⟨j, x⟩ :=
  (rfl)

/-- {lean}`sigma X` with the inclusions {lean}`sigma.ι X` is a coproduct in {lean}`C ⥤ Type w`. -/
noncomputable def isColimitCofanSigma {J : Type w} (X : J → C ⥤ Type w) :
    IsColimit (Cofan.mk (sigma X) (sigma.ι X)) := by
  refine evaluationJointlyReflectsColimits _ fun B ↦
    (isColimitMapCoconeCofanMkEquiv ((evaluation C _).obj B) _ _).symm ?_
  refine ((Cofan.isColimit_cofanTypes_iff _).mp ?_).some
  exact CofanTypes.isColimit_sigma fun j ↦ (X j).obj B

/-- The canonical cover of {lean}`E : C ⥤ Type (max u v w)` by the corepresentable functors of all
its elements, as {name}`FunctorToTypes.sigma`. -/
abbrev elementsCover (E : C ⥤ Type (max u v w)) : C ⥤ Type (max u v w) :=
  sigma fun x : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op x.obj)

/-- The canonical pointwise-surjective map {lean}`elementsCover E ⟶ E` sending $`(x, f)` to
$`E(f)(x)`. -/
def elementsCoverMap (E : C ⥤ Type (max u v w)) : elementsCover E ⟶ E where
  app _ := TypeCat.ofHom fun p ↦ E.map p.snd.down p.fst.val
  naturality _ _ g := by ext p; exact E.map_comp_apply p.snd.down g p.fst.val

/-- Evaluating {lean}`elementsCoverMap E` on $`\langle x, f\rangle` applies
{name}`CategoryTheory.Functor.map` of $`E` at the {name}`ULift.down` of $`f` to {name}`Subtype.val`
of $`x`. -/
@[simp]
lemma elementsCoverMap_app (E : C ⥤ Type (max u v w)) (B : C) (p : (elementsCover E).obj B) :
    (elementsCoverMap E).app B p = E.map p.snd.down p.fst.val :=
  (rfl)

/-- The canonical cover map {lean}`elementsCoverMap E` is surjective at every object {lean}`B`. -/
lemma elementsCoverMap_surjective (E : C ⥤ Type (max u v w)) (B : C) :
    Function.Surjective ((elementsCoverMap E).app B) := fun e ↦
  ⟨⟨Functor.elementsMk E B e, ⟨𝟙 B⟩⟩,
    (elementsCoverMap_app E B ⟨Functor.elementsMk E B e, ⟨𝟙 B⟩⟩).trans (E.map_id_apply B e)⟩

/-- The canonical cover map {lean}`elementsCoverMap E : elementsCover E ⟶ E` is an epimorphism. -/
instance epi_elementsCoverMap (E : C ⥤ Type (max u v w)) : Epi (elementsCoverMap E) :=
  have (B : C) : Epi ((elementsCoverMap E).app B) :=
    (epi_iff_surjective _).mpr (elementsCoverMap_surjective E B)
  NatTrans.epi_of_epi_app _

end CategoryTheory.FunctorToTypes

namespace CategoryTheory.Functor

universe v' u'

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The fibre of {lean}`u : Y' ⟶ φ ⋙ Y` over a point {lean}`y : Y.obj A`, as a functor
{lean}`C' ⥤ Type (max u v w)` whose sections over $`D` are pairs $`(z, f)` with $`z \in Y'(D)`,
$`f : A \longrightarrow \varphi(D)`, and $`u_D(z) = Y(f)(y)`. -/
def fiberOver (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) : C' ⥤ Type (max u v w) where
  obj D := { p : Y'.obj D × ULift.{max u w} (A ⟶ φ.obj D) // u.app D p.fst = Y.map p.snd.down y }
  map g := TypeCat.ofHom fun p ↦ ⟨(Y'.map g p.val.fst, ⟨p.val.snd.down ≫ φ.map g⟩), by
    rw [NatTrans.naturality_apply u g p.val.fst, p.property, Functor.comp_map,
      Functor.map_comp_apply]⟩

namespace fiberOver

/-- Construct a section of {lean}`fiberOver φ u y` over {lean}`D` from {lean}`z : Y'.obj D`,
{lean}`f : A ⟶ φ.obj D`, and {lean}`h : u.app D z = Y.map f y`. -/
noncomputable def mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    (fiberOver φ u y).obj D :=
  ⟨(z, ⟨f⟩), h⟩

/-- The underlying point of {lean}`Y'.obj D` of a section of {lean}`fiberOver φ u y`. -/
noncomputable def pt {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) : Y'.obj D :=
  p.val.fst

/-- The underlying morphism {lean}`A ⟶ φ.obj D` of a section of {lean}`fiberOver φ u y`. -/
noncomputable def hom {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) :
    A ⟶ φ.obj D :=
  p.val.snd.down

/-- Applying {lean}`u.app D` to {lean}`fiberOver.pt p` equals {lean}`Y.map (fiberOver.hom p) y`. -/
lemma app_pt {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} (p : (fiberOver φ u y).obj D) :
    u.app D (pt p) = Y.map (hom p) y :=
  p.property

/-- Extensionality for sections of {lean}`fiberOver φ u y`. -/
@[ext]
lemma ext {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'} {p q : (fiberOver φ u y).obj D}
    (hpt : pt p = pt q) (hhom : hom p = hom q) :
    p = q :=
  Subtype.ext (Prod.ext hpt (congrArg ULift.up hhom))

/-- {name}`fiberOver.pt` of {lean}`fiberOver.mk z f h` is {lean}`z`. -/
@[simp]
lemma pt_mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    pt (mk (φ := φ) (u := u) (y := y) z f h) = z :=
  (rfl)

/-- {name}`fiberOver.hom` of {lean}`fiberOver.mk z f h` is {lean}`f`. -/
@[simp]
lemma hom_mk {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D : C'}
    (z : Y'.obj D) (f : A ⟶ φ.obj D) (h : u.app D z = Y.map f y) :
    hom (mk (φ := φ) (u := u) (y := y) z f h) = f :=
  (rfl)

/-- Applying {lean}`(fiberOver φ u y).map g` maps the {lean}`Y'`-point via {lean}`Y'.map g`. -/
@[simp]
lemma pt_map {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D₁ D₂ : C'} (g : D₁ ⟶ D₂)
    (p : (fiberOver φ u y).obj D₁) :
    pt ((fiberOver φ u y).map g p) = Y'.map g (pt p) :=
  (rfl)

/-- Applying {lean}`(fiberOver φ u y).map g` postcomposes the morphism with {lean}`φ.map g`. -/
@[simp]
lemma hom_map {φ : C' ⥤ C} {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {A : C} {y : Y.obj A} {D₁ D₂ : C'} (g : D₁ ⟶ D₂)
    (p : (fiberOver φ u y).obj D₁) :
    hom ((fiberOver φ u y).map g p) = hom p ≫ φ.map g :=
  (rfl)

end fiberOver

/-- The projection {lean}`fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.{max u w}.obj (Opposite.op A)`
forgetting the point of {lean}`Y'`. -/
noncomputable def fiberOverProj (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) :
    fiberOver φ u y ⟶ φ ⋙ uliftCoyoneda.{max u w}.obj (Opposite.op A) where
  app _ := TypeCat.ofHom fun p ↦ ULift.up (fiberOver.hom p)

/-- Evaluating {lean}`fiberOverProj φ u y` on {lean}`p` gives {lean}`ULift.up (fiberOver.hom p)`. -/
lemma fiberOverProj_app_apply (φ : C' ⥤ C) {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}
    (u : Y' ⟶ φ ⋙ Y) {A : C} (y : Y.obj A) (D : C') (p : (fiberOver φ u y).obj D) :
    (fiberOverProj φ u y).app D p = ULift.up (fiberOver.hom p) :=
  (rfl)

/-- If {lean}`v : E' ⟶ φ ⋙ E` is the pullback of {lean}`u : Y' ⟶ φ ⋙ Y` along
$`t : E \longrightarrow Y`, then the fibre of {lean}`v` over {lean}`x : E.obj A` is isomorphic to
the fibre of {lean}`u` over {lean}`t.app A x`, compatibly with the projections to
{lean}`φ ⋙ uliftCoyoneda.{max u w}.obj (Opposite.op A)`. -/
noncomputable def fiberOverIsoOfIsPullback (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    fiberOver φ v x ≅ fiberOver φ u (t.app A x) :=
  NatIso.ofComponents (fun D ↦
    let toFun (q : (fiberOver φ v x).obj D) : (fiberOver φ u (t.app A x)).obj D :=
      fiberOver.mk (p'.app D (fiberOver.pt q)) (fiberOver.hom q) <| by
        have h1 : u.app D (p'.app D (fiberOver.pt q)) =
            t.app (φ.obj D) (v.app D (fiberOver.pt q)) :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w D)
            (fiberOver.pt q : E'.obj D)).symm
        rw [h1, fiberOver.app_pt q, NatTrans.naturality_apply]
    let lift (q : (fiberOver φ u (t.app A x)).obj D) :=
      Types.exists_of_isPullback (hpb.app D) (E.map (fiberOver.hom q) x) (fiberOver.pt q)
        ((NatTrans.naturality_apply t (fiberOver.hom q) x).trans (fiberOver.app_pt q).symm)
    Equiv.toIso
      { toFun := toFun
        invFun := fun (q : (fiberOver φ u (t.app A x)).obj D) ↦
          fiberOver.mk (lift q).choose (fiberOver.hom q) (lift q).choose_spec.left
        left_inv := fun (q : (fiberOver φ v x).obj D) ↦ by
          dsimp only
          have hex := (lift (toFun q)).choose_spec
          exact fiberOver.ext
            (Types.ext_of_isPullback (hpb.app D) (hex.left.trans (fiberOver.app_pt q).symm)
              hex.right) rfl
        right_inv := fun (q : (fiberOver φ u (t.app A x)).obj D) ↦
          fiberOver.ext (lift q).choose_spec.right rfl })
    fun {D₁ D₂} g ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
      refine fiberOver.ext ?_ rfl
      exact ConcreteCategory.congr_hom (p'.naturality g) (fiberOver.pt (u := v) q)

/-- The {lean}`Y'`-point of {lean}`(fiberOverIsoOfIsPullback φ hpb x).hom.app D q` is
{lean}`p'.app D (fiberOver.pt q)`. -/
@[simp]
lemma fiberOverIsoOfIsPullback_hom_app_pt (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) (D : C')
    (q : (fiberOver φ v x).obj D) :
    fiberOver.pt ((fiberOverIsoOfIsPullback φ hpb x).hom.app D q) = p'.app D (fiberOver.pt q) :=
  (rfl)

/-- The morphism component of {lean}`(fiberOverIsoOfIsPullback φ hpb x).hom.app D q` is
{lean}`fiberOver.hom q`. -/
@[simp]
lemma fiberOverIsoOfIsPullback_hom_app_hom (φ : C' ⥤ C) {Y E : C ⥤ Type (max u v w)}
    {Y' E' : C' ⥤ Type (max u v w)} {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) (D : C')
    (q : (fiberOver φ v x).obj D) :
    fiberOver.hom ((fiberOverIsoOfIsPullback φ hpb x).hom.app D q) = fiberOver.hom q :=
  (rfl)

/-- The isomorphism {name}`fiberOverIsoOfIsPullback` commutes with the fibre projections. -/
@[reassoc (attr := simp)]
lemma fiberOverIsoOfIsPullback_hom_comp_fiberOverProj (φ : C' ⥤ C)
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {t : E ⟶ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'}
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) {A : C} (x : E.obj A) :
    (fiberOverIsoOfIsPullback φ hpb x).hom ≫ fiberOverProj φ u (t.app A x) =
      fiberOverProj φ v x :=
  NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    simp only [NatTrans.comp_app, types_comp_apply]
    rw [fiberOverProj_app_apply, fiberOverProj_app_apply, fiberOverIsoOfIsPullback_hom_app_hom]

/-- The cover of {lean}`E'` by the fibres of {lean}`v : E' ⟶ φ ⋙ E` over all elements of {lean}`E`.
-/
abbrev fiberCover (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : C' ⥤ Type (max u v w) :=
  FunctorToTypes.sigma fun x : E.Elements ↦ fiberOver φ v x.val

/-- The projection {lean}`fiberCover φ v ⟶ E'` forgetting the element of {lean}`E` and the morphism.
-/
noncomputable def fiberCoverMap (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : fiberCover φ v ⟶ E' where
  app _ := TypeCat.ofHom fun p ↦ fiberOver.pt p.snd

/-- Evaluating {lean}`fiberCoverMap φ v` on {lean}`p` yields {lean}`fiberOver.pt p.snd`. -/
@[simp]
lemma fiberCoverMap_app (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) (D : C') (p : (fiberCover φ v).obj D) :
    (fiberCoverMap φ v).app D p = fiberOver.pt p.snd :=
  (rfl)

/-- The fibre cover map {lean}`fiberCoverMap φ v` is surjective at every object {lean}`D`. -/
lemma fiberCoverMap_surjective (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) (D : C') : Function.Surjective ((fiberCoverMap φ v).app D) := fun e' ↦
  ⟨⟨Functor.elementsMk E (φ.obj D) (v.app D e'), fiberOver.mk e' (𝟙 (φ.obj D)) (by simp)⟩, rfl⟩

/-- The fibre cover map {lean}`fiberCoverMap φ v : fiberCover φ v ⟶ E'` is an epimorphism. -/
instance epi_fiberCoverMap (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) : Epi (fiberCoverMap φ v) :=
  have (D : C') : Epi ((fiberCoverMap φ v).app D) :=
    (epi_iff_surjective _).mpr (fiberCoverMap_surjective φ v D)
  NatTrans.epi_of_epi_app _

/-- The comparison map {lean}`fiberCover φ v ⟶ φ ⋙ FunctorToTypes.elementsCover E` acting by
{name}`fiberOverProj` on each summand. -/
noncomputable def fiberCoverComparison (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) :
    fiberCover φ v ⟶ φ ⋙ FunctorToTypes.elementsCover E where
  app _ := TypeCat.ofHom fun p ↦ ⟨p.fst, ULift.up (fiberOver.hom p.snd)⟩

/-- Evaluating {lean}`fiberCoverComparison φ v` on {lean}`p` yields
the pair of {lean}`p.fst` and {lean}`ULift.up (fiberOver.hom p.snd)`. -/
lemma fiberCoverComparison_app (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) (D : C') (p : (fiberCover φ v).obj D) :
    (fiberCoverComparison φ v).app D p = ⟨p.fst, ULift.up (fiberOver.hom p.snd)⟩ :=
  (rfl)

/-- On each summand {lean}`x : E.Elements`, {lean}`fiberCoverComparison φ v` restricts to
{lean}`fiberOverProj φ v x.val`. -/
@[reassoc (attr := simp)]
lemma sigma_ι_comp_fiberCoverComparison (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)}
    {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E) (x : E.Elements) :
    FunctorToTypes.sigma.ι (fun y : E.Elements ↦ fiberOver φ v y.val) x ≫
        fiberCoverComparison φ v =
      fiberOverProj φ v x.val ≫
        φ.whiskerLeft (FunctorToTypes.sigma.ι
          (fun y : E.Elements ↦ uliftCoyoneda.{max u w}.obj (Opposite.op y.obj)) x) :=
  NatTrans.ext <| funext fun D ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, types_comp_apply,
      types_comp_apply, fiberCoverComparison_app, FunctorToTypes.sigma.ι_app,
      fiberOverProj_app_apply, FunctorToTypes.sigma.ι_app]

/-- The fibre cover {lean}`fiberCover φ v` is the pullback of {lean}`v : E' ⟶ φ ⋙ E` along
{lean}`FunctorToTypes.elementsCoverMap E`. -/
lemma isPullback_fiberCover (φ : C' ⥤ C) {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    (v : E' ⟶ φ ⋙ E) :
    IsPullback (fiberCoverComparison φ v) (fiberCoverMap φ v)
      (φ.whiskerLeft (FunctorToTypes.elementsCoverMap E)) v := by
  refine IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  refine ⟨ConcreteCategory.hom_ext _ _ fun p ↦ by
      rw [types_comp_apply, types_comp_apply, Functor.whiskerLeft_app,
        FunctorToTypes.elementsCoverMap_app, fiberCoverComparison_app, fiberCoverMap_app]
      exact (fiberOver.app_pt p.snd).symm,
    fun ⟨x₁, q₁⟩ ⟨x₂, q₂⟩ ⟨h₁, h₂⟩ ↦ ?_,
    fun l e' hle' ↦ ⟨⟨l.fst, fiberOver.mk e' l.snd.down
      (hle'.symm.trans (FunctorToTypes.elementsCoverMap_app E (φ.obj D) l))⟩, rfl, rfl⟩⟩
  have hfst : x₁ = x₂ := congrArg Sigma.fst h₁
  subst hfst
  have hhom : fiberOver.hom q₁ = fiberOver.hom q₂ :=
    congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.mp h₁).right)
  exact congrArg (Sigma.mk x₁) (fiberOver.ext h₂ hhom)

end CategoryTheory.Functor

