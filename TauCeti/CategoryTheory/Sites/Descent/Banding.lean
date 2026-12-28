/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Sites.Whiskering
import scripts.DocRoles

set_option doc.verso true

/-!
# Abelian bandings of gerbes and band-preserving transformations

Let $`F \colon \operatorname{LocallyDiscrete}(C^{\mathrm{op}}) \to \mathrm{Cat}` be a
pseudofunctor, $`J` a Grothendieck topology on $`C` and $`A` a sheaf of abelian groups on
$`(C, J)`. An $`A`-banding of $`F` identifies, for every object $`U` of $`C` and every object
$`x` of the fibre over $`U`, the group $`A(U)` with the automorphism group $`\operatorname{Aut} x`,
compatibly with pullback along every arrow $`V \longrightarrow U` and with conjugation along every
isomorphism $`x \cong y` (Olsson, Definition 31.1 and Remark 31.2). A gerbe with an $`A`-banding
is an $`A`-gerbe, the kind of gerbe classified by $`H^2(A)`. The conjugation condition forces
every automorphism group $`\operatorname{Aut} x` to be commutative.

A strong transformation $`\eta \colon F \longrightarrow G` between banded pseudofunctors is
band-preserving when its component functors carry the band automorphism of each coefficient to the
band automorphism of the same coefficient. Band-preserving transformations are closed under
identities and composition. More generally, for a morphism $`\varphi \colon A \longrightarrow B`
of sheaves of abelian groups, a strong transformation from an $`A`-banded to a $`B`-banded
pseudofunctor is compatible with $`\varphi` when its component functors carry the band
automorphism of each coefficient $`a` to the band automorphism of $`\varphi(a)`; compatibility
with the identity is band preservation, and compatibility is closed under composition and
invariant under isomorphisms of transformations.

Both notions restrict to the slice site $`(\operatorname{Over} U, J|_U)` (by
{name}`CategoryTheory.GrothendieckTopology.over`): an $`A`-banding of $`F` restricts to an
$`A|_U`-banding (by {name}`CategoryTheory.Sheaf.over`) of the restriction $`F|_U` (by
{name}`CategoryTheory.Pseudofunctor.over`), and the restriction of a band-preserving
transformation, its whiskering by the opposite of {name}`CategoryTheory.Over.forget` at $`U`,
preserves the restricted bands; likewise the restriction of a transformation compatible with
$`\varphi` is compatible with the restriction of $`\varphi`.

## Main declarations

* {forward}`CategoryTheory.Pseudofunctor.AbelianBanding`: an $`A`-banding of $`F`.
* {forward}`CategoryTheory.Pseudofunctor.AbelianBanding.mulEquiv_hom_comp`: the band automorphisms
  commute with every isomorphism of the fibre.
* {forward}`CategoryTheory.Pseudofunctor.AbelianBanding.mulEquiv_hom_naturality`: when the fibres
  are groupoids, the band automorphisms are natural in the object.
* {forward}`CategoryTheory.Pseudofunctor.AbelianBanding.aut_mul_comm`: the automorphism groups of
  a banded pseudofunctor are commutative.
* {forward}`CategoryTheory.Pseudofunctor.AbelianBanding.over`: the restriction of an $`A`-banding
  to the slice site over $`U`, an $`A|_U`-banding of $`F|_U`.
* {forward}`CategoryTheory.Pseudofunctor.BandPreserving`: the property of a strong transformation
  of preserving the bands.
* {forward}`CategoryTheory.Pseudofunctor.BandPreserving.over`: the restriction of a
  band-preserving transformation to the slice site over $`U` preserves the restricted bands.
* {forward}`CategoryTheory.Pseudofunctor.BandCompatible`: the property of a strong transformation
  of carrying the band of the source to the band of the target along a morphism
  $`\varphi \colon A \longrightarrow B` of sheaves of abelian groups, with
  {forward}`CategoryTheory.Pseudofunctor.bandCompatible_iff_map_mulEquiv_hom`,
  {forward}`CategoryTheory.Pseudofunctor.bandCompatible_id_iff`,
  {forward}`CategoryTheory.Pseudofunctor.BandCompatible.comp`,
  {forward}`CategoryTheory.Pseudofunctor.bandCompatible_iff_of_iso` and
  {forward}`CategoryTheory.Pseudofunctor.BandCompatible.over`.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Definition 31.1, Remark 31.2 and
  Theorem 31.7
* [Michael Groechenig, Dimitri Wyss and Paul Ziegler, _Mirror symmetry for moduli of Higgs
  bundles via p-adic integration_](https://doi.org/10.1007/s00222-020-00957-8),
  Definition 2.6 and Section 2.2.1
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C]

/-- An {lean}`A`-banding of a pseudofunctor {lean}`F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, for a sheaf of
abelian groups {lean}`A` on $`(C, J)`: group isomorphisms $`A(U) \simeq_{*} \operatorname{Aut} x`
for every object $`U` of {lean}`C` and every object $`x` of the fibre of {lean}`F` over $`U`,
compatible with pullback along every arrow $`V \longrightarrow U` and with conjugation along every
isomorphism $`x \cong y` (Olsson, Definition 31.1 and Remark 31.2). The additive group $`A(U)`
enters through {name}`Multiplicative`. -/
structure AbelianBanding (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (J : GrothendieckTopology C)
    (A : Sheaf J AddCommGrpCat.{w}) where
  /-- The identification of the coefficients over {lean}`U` with the automorphisms of {lean}`x`. -/
  mulEquiv (U : C) (x : F.obj (.mk (op U))) : Multiplicative (A.obj.obj (op U)) ≃* Aut x
  /-- Pullback along $`f : V \longrightarrow U` sends the band automorphism of {lean}`a` to the band
  automorphism of the restriction of {lean}`a` to {lean}`V`. -/
  mapAut_mulEquiv {U V : C} (f : V ⟶ U) (x : F.obj (.mk (op U)))
      (a : Multiplicative (A.obj.obj (op U))) :
    (F.map f.op.toLoc).toFunctor.mapAut x (mulEquiv U x a) =
      mulEquiv V ((F.map f.op.toLoc).toFunctor.obj x) (.ofAdd (A.obj.map f.op a.toAdd))
  /-- Conjugation along an isomorphism $`x \cong y` sends the band automorphism of {lean}`a` at
  {lean}`x` to the band automorphism of {lean}`a` at {lean}`y`. -/
  autMulEquivOfIso_mulEquiv {U : C} {x y : F.obj (.mk (op U))} (e : x ≅ y)
      (a : Multiplicative (A.obj.obj (op U))) :
    Aut.autMulEquivOfIso e (mulEquiv U x a) = mulEquiv U y a

attribute [simp] AbelianBanding.mapAut_mulEquiv AbelianBanding.autMulEquivOfIso_mulEquiv

namespace AbelianBanding

variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} (b : F.AbelianBanding J A)

/-- Two bandings are equal if their identifications of coefficients with automorphisms agree. -/
@[ext]
lemma ext {b b' : F.AbelianBanding J A}
    (h : ∀ (U : C) (x : F.obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))),
      b.mulEquiv U x a = b'.mulEquiv U x a) : b = b' := by
  obtain ⟨m, _, _⟩ := b
  obtain ⟨m', _, _⟩ := b'
  obtain rfl : m = m' := by
    funext U x
    exact MulEquiv.ext (h U x)
  rfl

/-- Pullback along $`f : V \longrightarrow U` sends the band automorphism of {lean}`a` to the band
automorphism of the restriction of {lean}`a`, stated on the underlying morphisms. -/
@[simp, reassoc]
lemma map_mulEquiv_hom {U V : C} (f : V ⟶ U) (x : F.obj (.mk (op U)))
    (a : Multiplicative (A.obj.obj (op U))) :
    (F.map f.op.toLoc).toFunctor.map (b.mulEquiv U x a).asIso.hom =
      (b.mulEquiv V ((F.map f.op.toLoc).toFunctor.obj x)
        (.ofAdd (A.obj.map f.op a.toAdd))).asIso.hom :=
  congr($(b.mapAut_mulEquiv f x a).asIso.hom)

/-- The band automorphisms commute with every isomorphism of the fibre: for $`e : x \cong y`, the
band automorphism of {lean}`a` at {lean}`x` followed by {lean}`e` is {lean}`e` followed by the band
automorphism of {lean}`a` at {lean}`y`. -/
@[reassoc]
lemma mulEquiv_hom_comp {U : C} {x y : F.obj (.mk (op U))} (e : x ≅ y)
    (a : Multiplicative (A.obj.obj (op U))) :
    (b.mulEquiv U x a).asIso.hom ≫ e.hom = e.hom ≫ (b.mulEquiv U y a).asIso.hom := by
  have h := congr($(b.autMulEquivOfIso_mulEquiv e a).asIso.hom)
  simp only [Aut.autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.symm_hom] at h
  rw [← h]
  simp

/-- *Band automorphisms are natural* when the fibres are groupoids: for every fibre arrow
$`f : x \longrightarrow y`, $`f \gg b(U, y)(a) = b(U, x)(a) \gg f`. -/
@[reassoc]
lemma mulEquiv_hom_naturality {U : C} [IsGroupoid (F.obj (.mk (op U)))]
    {x y : F.obj (.mk (op U))} (f : x ⟶ y) (a : Multiplicative (A.obj.obj (op U))) :
    f ≫ (b.mulEquiv U y a).asIso.hom = (b.mulEquiv U x a).asIso.hom ≫ f :=
  (b.mulEquiv_hom_comp (asIso f) a).symm

/-- Conjugation by an isomorphism $`e : x \cong y` sends the band automorphism of {lean}`a` at
{lean}`x` to the band automorphism of {lean}`a` at {lean}`y`, stated on the underlying morphisms. -/
@[reassoc (attr := simp)]
lemma inv_comp_mulEquiv_hom_comp {U : C} {x y : F.obj (.mk (op U))} (e : x ≅ y)
    (a : Multiplicative (A.obj.obj (op U))) :
    e.inv ≫ (b.mulEquiv U x a).asIso.hom ≫ e.hom = (b.mulEquiv U y a).asIso.hom := by
  simp [b.mulEquiv_hom_comp]

include b in
/-- The automorphism groups of a pseudofunctor with an abelian banding are commutative
(Olsson, Remark 31.2). -/
theorem aut_mul_comm {U : C} {x : F.obj (.mk (op U))} (g h : Aut x) : g * h = h * g := by
  obtain ⟨a, rfl⟩ := (b.mulEquiv U x).surjective g
  ext
  simp [b.mulEquiv_hom_comp h.asIso a]

include b in
/-- Automorphisms in a banded pseudofunctor are determined on a covering sieve, because their
coefficients are sections of a sheaf. No prestack hypothesis is needed. -/
theorem aut_ext {U : C} {x : F.obj (.mk (op U))} {R : Sieve U} (hR : R ∈ J U)
    {s t : Aut x} (h : ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      (F.map f.op.toLoc).toFunctor.mapAut x s = (F.map f.op.toLoc).toFunctor.mapAut x t) :
    s = t := by
  obtain ⟨a, rfl⟩ := (b.mulEquiv U x).surjective s
  obtain ⟨a', rfl⟩ := (b.mulEquiv U x).surjective t
  apply congrArg (b.mulEquiv U x)
  apply Multiplicative.toAdd.injective
  refine ((A.isSheaf_obj_comp (forget AddCommGrpCat)).isSeparated R hR).ext fun V f hf ↦ ?_
  have h' := h f hf
  rw [b.mapAut_mulEquiv, b.mapAut_mulEquiv] at h'
  exact congrArg Multiplicative.toAdd ((b.mulEquiv V _).injective h')

/-- The restriction of an {lean}`A`-banding of {lean}`F` to the slice site
{lean}`(Over U, J.over U)`: the {lean}`A.over U`-banding of the restriction {lean}`F.over U` that
identifies, for $`X` an object of {lean}`Over U` and an object $`x` of the fibre of {lean}`F` over
{name}`CategoryTheory.Comma.left` of $`X`, the coefficients of $`A` at
{name}`CategoryTheory.Comma.left` of $`X` with $`\operatorname{Aut} x` through {lean}`b`. -/
def over (U : C) : (F.over U).AbelianBanding (J.over U) (A.over U) where
  mulEquiv X x := b.mulEquiv X.left x
  mapAut_mulEquiv g x a := b.mapAut_mulEquiv g.left x a
  autMulEquivOfIso_mulEquiv e a := b.autMulEquivOfIso_mulEquiv e a

/-- The restricted banding {lean}`b.over U` at {lean}`X : Over U` is the banding {lean}`b` at
{lean}`X.left`. -/
@[simp]
lemma over_mulEquiv (U : C) (X : Over U) (x : (F.over U).obj (.mk (op X))) :
    (b.over U).mulEquiv X x = b.mulEquiv X.left x :=
  (rfl)

end AbelianBanding

/-- A strong transformation $`\eta : F \longrightarrow G` between pseudofunctors with
{lean}`A`-bandings {lean}`bF` and {lean}`bG` preserves the bands if each component functor $`\eta_U`
sends the band automorphism of a coefficient $`a` at $`x` to the band automorphism of $`a` at
$`\eta_U x` (Olsson, Definition 31.1). -/
class BandPreserving {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {J : GrothendieckTopology C}
    {A : Sheaf J AddCommGrpCat.{w}} (bF : F.AbelianBanding J A) (bG : G.AbelianBanding J A)
    (η : StrongTrans F G) : Prop where
  /-- The component functors carry the band of {lean}`F` to the band of {lean}`G`. -/
  mapAut_mulEquiv (U : C) (x : F.obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))) :
    (η.app (.mk (op U))).toFunctor.mapAut x (bF.mulEquiv U x a) =
      bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) a

namespace BandPreserving

variable {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}
  {bH : H.AbelianBanding J A}

variable (bG) in
/-- A band-preserving transformation carries band automorphisms to band automorphisms, stated on
the underlying morphisms. -/
@[reassoc]
lemma map_mulEquiv_hom (η : StrongTrans F G) [BandPreserving bF bG η] (U : C)
    (x : F.obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))) :
    (η.app (.mk (op U))).toFunctor.map (bF.mulEquiv U x a).asIso.hom =
      (bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) a).asIso.hom :=
  congr($(BandPreserving.mapAut_mulEquiv (bG := bG) (η := η) U x a).asIso.hom)

variable (bF) in
/-- The identity transformation preserves every banding. -/
instance id : BandPreserving bF bF (StrongTrans.id F) where
  mapAut_mulEquiv U x a := by
    ext
    rfl

open scoped Pseudofunctor.StrongTrans in
/-- The restriction of a band-preserving transformation {lean}`η` to the slice site over {lean}`U`,
the whiskering of {lean}`η` by {lean}`(Over.forget U).op`, preserves the restricted bands. -/
instance over (η : F ⟶ G) [BandPreserving bF bG η] (U : C) :
    BandPreserving (bF.over U) (bG.over U) ((Over.forget U).op.toPseudofunctor.whiskerLeft η) where
  mapAut_mulEquiv X x a := BandPreserving.mapAut_mulEquiv (bG := bG) (η := η) X.left x a

end BandPreserving

/-- A strong transformation $`\eta : F \longrightarrow G` from a pseudofunctor with an
{lean}`A`-banding {lean}`bF` to one with a {lean}`B`-banding {lean}`bG` is compatible with a
morphism $`\varphi : A \longrightarrow B` of sheaves of abelian groups if each component functor
$`\eta_U` sends the band automorphism of a coefficient $`a` at $`x` to the band automorphism of
$`\varphi a` at $`\eta_U x`; these are the morphisms along which the band is changed in Olsson,
Theorem 31.7. For {lean}`φ` the identity this is {name}`BandPreserving`
({forward}`bandCompatible_id_iff`). -/
class BandCompatible {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {J : GrothendieckTopology C}
    {A B : Sheaf J AddCommGrpCat.{w}} (φ : A ⟶ B) (bF : F.AbelianBanding J A)
    (bG : G.AbelianBanding J B) (η : StrongTrans F G) : Prop where
  /-- The component functors carry the band of {lean}`F` to the band of {lean}`G` along {lean}`φ`.
-/
  mapAut_mulEquiv (U : C) (x : F.obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))) :
    (η.app (.mk (op U))).toFunctor.mapAut x (bF.mulEquiv U x a) =
      bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) (.ofAdd (φ.hom.app (op U) a.toAdd))

section BandCompatible

variable {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {J : GrothendieckTopology C}
  {A B D : Sheaf J AddCommGrpCat.{w}} {bF : F.AbelianBanding J A}

variable (bG : G.AbelianBanding J B) in
/-- A transformation compatible with {lean}`φ` carries band automorphisms to band automorphisms
along {lean}`φ`, stated on the underlying morphisms. -/
@[reassoc]
lemma BandCompatible.map_mulEquiv_hom (φ : A ⟶ B) (η : StrongTrans F G)
    [BandCompatible φ bF bG η] (U : C) (x : F.obj (.mk (op U)))
    (a : Multiplicative (A.obj.obj (op U))) :
    (η.app (.mk (op U))).toFunctor.map (bF.mulEquiv U x a).asIso.hom =
      (bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x)
        (.ofAdd (φ.hom.app (op U) a.toAdd))).asIso.hom :=
  congr($(BandCompatible.mapAut_mulEquiv (bG := bG) (φ := φ) (η := η) U x a).asIso.hom)

variable (bG : G.AbelianBanding J B) in
/-- A transformation is compatible with {lean}`φ` if and only if its component functors carry the
underlying morphisms of band automorphisms to the underlying morphisms of the band automorphisms
of their images along {lean}`φ`. -/
lemma bandCompatible_iff_map_mulEquiv_hom (φ : A ⟶ B) (η : StrongTrans F G) :
    BandCompatible φ bF bG η ↔ ∀ (U : C) (x : F.obj (.mk (op U)))
      (a : Multiplicative (A.obj.obj (op U))),
      (η.app (.mk (op U))).toFunctor.map (bF.mulEquiv U x a).asIso.hom =
        (bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x)
          (.ofAdd (φ.hom.app (op U) a.toAdd))).asIso.hom :=
  ⟨fun _ ↦ BandCompatible.map_mulEquiv_hom bG φ η, fun h ↦ ⟨fun U x a ↦ Aut.ext <| Iso.ext <| by
    rw [Functor.mapAut_apply_asIso]
    exact h U x a⟩⟩

/-- A transformation is compatible with the identity of {lean}`A` if and only if it preserves the
bands. -/
@[simp]
lemma bandCompatible_id_iff {bG : G.AbelianBanding J A} (η : StrongTrans F G) :
    BandCompatible (𝟙 A) bF bG η ↔ BandPreserving bF bG η :=
  ⟨fun h ↦ ⟨h.mapAut_mulEquiv⟩, fun h ↦ ⟨h.mapAut_mulEquiv⟩⟩

/-- Band preservation can be checked on the underlying morphisms of band automorphisms. -/
lemma bandPreserving_iff_map_mulEquiv_hom
    {bG : G.AbelianBanding J A} (η : StrongTrans F G) :
    BandPreserving bF bG η ↔ ∀ (U : C) (x : F.obj (.mk (op U)))
      (a : Multiplicative (A.obj.obj (op U))),
      (η.app (.mk (op U))).toFunctor.map (bF.mulEquiv U x a).asIso.hom =
        (bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) a).asIso.hom := by
  rw [← bandCompatible_id_iff η, bandCompatible_iff_map_mulEquiv_hom bG]
  rfl

/-- A band-preserving transformation is compatible with the identity of the band. -/
instance BandPreserving.bandCompatible {bG : G.AbelianBanding J A} (η : StrongTrans F G)
    [BandPreserving bF bG η] : BandCompatible (𝟙 A) bF bG η :=
  (bandCompatible_id_iff η).2 ‹_›

open scoped Pseudofunctor.StrongTrans in
variable (bG : G.AbelianBanding J B) {bH : H.AbelianBanding J D} in
/-- The composite of a transformation compatible with {lean}`φ` and one compatible with {lean}`ψ` is
compatible with $`\varphi \gg \psi`. -/
lemma BandCompatible.comp (φ : A ⟶ B) (ψ : B ⟶ D) (η : F ⟶ G) (θ : G ⟶ H)
    [BandCompatible φ bF bG η] [BandCompatible ψ bG bH θ] :
    BandCompatible (φ ≫ ψ) bF bH (η ≫ θ) where
  mapAut_mulEquiv U x a := by
    rw [StrongTrans.comp_app_mapAut, BandCompatible.mapAut_mulEquiv (bG := bG) (φ := φ),
      BandCompatible.mapAut_mulEquiv (bG := bH) (φ := ψ)]
    -- Composition of coefficient maps and evaluation of composite component functors are
    -- definitionally given by successive evaluation.
    rfl

open scoped Pseudofunctor.StrongTrans in
variable {bG : G.AbelianBanding J B} (bH : H.AbelianBanding J D) in
/-- Compatibility with morphisms of bands is reflected by postcomposition with faithful components:
if {lean}`θ` has faithful components and is compatible with {lean}`ψ`, and $`\eta \gg \theta` is
compatible with $`\varphi \gg \psi`, then {lean}`η` is compatible with {lean}`φ`. -/
lemma BandCompatible.of_comp_faithful (φ : A ⟶ B) (ψ : B ⟶ D) (η : F ⟶ G) (θ : G ⟶ H)
    (hθ : ∀ U : C, (θ.app (.mk (op U))).toFunctor.Faithful)
    [BandCompatible ψ bG bH θ] [BandCompatible (φ ≫ ψ) bF bH (η ≫ θ)] :
    BandCompatible φ bF bG η where
  mapAut_mulEquiv U x a := by
    have := hθ U
    apply Aut.ext
    apply Iso.ext
    apply (θ.app (.mk (op U))).toFunctor.map_injective
    have h := (StrongTrans.comp_app_mapAut η θ _ x (bF.mulEquiv U x a)).symm.trans
      (BandCompatible.mapAut_mulEquiv (bG := bH) (φ := φ ≫ ψ) (η := η ≫ θ) U x a)
    -- Evaluating `φ ≫ ψ` on a coefficient is successive evaluation, by definition.
    exact congr($(h.trans (BandCompatible.mapAut_mulEquiv (bF := bG) (bG := bH) (φ := ψ) (η := θ)
      U _ (.ofAdd (φ.hom.app (op U) a.toAdd))).symm).asIso.hom)

open scoped Pseudofunctor.StrongTrans in
variable {bG : G.AbelianBanding J A} {bH : H.AbelianBanding J A} in
variable (bG) in
/-- The composite of band-preserving transformations is band-preserving. -/
lemma BandPreserving.comp (η : F ⟶ G) (θ : G ⟶ H) [BandPreserving bF bG η]
    [BandPreserving bG bH θ] : BandPreserving bF bH (η ≫ θ) :=
  (bandCompatible_id_iff _).1 (by simpa using BandCompatible.comp bG (𝟙 A) (𝟙 A) η θ)

open scoped Pseudofunctor.StrongTrans in
variable {bG : G.AbelianBanding J B} in
/-- Compatibility with {lean}`φ` transfers along an isomorphism of strong transformations: the
components of an isomorphism $`\eta \cong \theta` conjugate the images of band automorphisms under
{lean}`η` to those under {lean}`θ`, and band automorphisms are invariant under conjugation. -/
lemma BandCompatible.of_iso {φ : A ⟶ B} {η θ : F ⟶ G} (e : η ≅ θ) [BandCompatible φ bF bG η] :
    BandCompatible φ bF bG θ where
  mapAut_mulEquiv U x a := by
    ext
    rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom]
    let e' := (Cat.Hom.toNatIso (StrongTrans.isoApp e (.mk (op U)))).app x
    have he : e'.hom = (e.hom.as.app (.mk (op U))).toNatTrans.app x :=
      congrArg (fun m ↦ m.toNatTrans.app x) (StrongTrans.isoApp_hom e (.mk (op U)))
    have h := (e.hom.as.app (.mk (op U))).toNatTrans.naturality (bF.mulEquiv U x a).asIso.hom
    rw [← he, BandCompatible.map_mulEquiv_hom bG φ η, ← e'.inv_comp_eq] at h
    rw [← h, bG.inv_comp_mulEquiv_hom_comp]

open scoped Pseudofunctor.StrongTrans in
variable {bG : G.AbelianBanding J B} in
/-- Isomorphic strong transformations are compatible with the same morphisms of bands. -/
lemma bandCompatible_iff_of_iso {φ : A ⟶ B} {η θ : F ⟶ G} (e : η ≅ θ) :
    BandCompatible φ bF bG η ↔ BandCompatible φ bF bG θ :=
  ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

open scoped Pseudofunctor.StrongTrans in
variable {bG : G.AbelianBanding J B} in
/-- The restriction of a transformation {lean}`η` compatible with {lean}`φ` to the slice site over
{lean}`U`, the whiskering of {lean}`η` by {lean}`(Over.forget U).op`, is compatible with the
restriction of {lean}`φ`. -/
instance BandCompatible.over (φ : A ⟶ B) (η : F ⟶ G) [BandCompatible φ bF bG η] (U : C) :
    BandCompatible ((J.overPullback _ U).map φ) (bF.over U) (bG.over U)
      ((Over.forget U).op.toPseudofunctor.whiskerLeft η) where
  mapAut_mulEquiv X x a := BandCompatible.mapAut_mulEquiv (bG := bG) (φ := φ) (η := η) X.left x a

end BandCompatible

end CategoryTheory.Pseudofunctor
