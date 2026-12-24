/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Band-preserving transformations on restricted isomorphisms

Let $`\eta : F \longrightarrow G` be a strong transformation of pseudofunctors from
$`\operatorname{LocallyDiscrete}(C^{\mathrm{op}})` to $`\operatorname{Cat}`, with component functors
$`\eta_U`. For $`f : V \longrightarrow U` and $`x` over $`U`, the strong naturality isomorphism
$`\eta(f) : F(f) \ggg \eta_V \cong \eta_U \ggg G(f)` has the component
$`c_f(x) : \eta_V (F(f) x) \cong G(f) (\eta_U x)`
({name (full := CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso)}`StrongTrans.naturalityObjIso`).
Conjugating by these components carries isomorphisms and morphisms $`F(f) x \longrightarrow F(f) y`
between restrictions of objects over $`U` to isomorphisms and morphisms
$`G(f) (\eta_U x) \longrightarrow G(f) (\eta_U y)`
({forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso)}`GerbeMorphismPullback.mapIso`,
{forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap)}`GerbeMorphismPullback.homMap`).
On restrictions of global morphisms $`p : x \longrightarrow y` this is $`G(f) (\eta_U p)`
({forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap_restrict)}`homMap_restrict`,
{forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_restrict)}`mapIso_restrict`),
but it is defined on every local morphism, whether or not it comes from $`U`.

When $`\eta` preserves $`A`-bandings $`bF` and $`bG`, the maps on isomorphisms and on morphisms are
compatible with the action of the coefficients $`A(V)`
({forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_act)}`mapIso_act`,
{forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap_homAct)}`homMap_homAct`);
the map on isomorphisms keeps differences
({forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_difference)}`mapIso_difference`)
and is injective
({forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_injective)}`mapIso_injective`);
given a local anchor $`p : F(f) x \cong F(f) y` it has the inverse
{forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.preimageIso)}`GerbeMorphismPullback.preimageIso`,
independent of the anchor, and is a bijection
({forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.isomEquiv)}`GerbeMorphismPullback.isomEquiv`).
These are the local forms of the statements of the corresponding global results for banded
morphisms, derived from them over $`V` by conjugating with $`c_f`. They are used to show that a
band-preserving morphism of gerbes induces isomorphisms of the sheaves of morphisms (Olsson, Lemma
31.3).

## Main declarations

In the namespace CategoryTheory.Pseudofunctor.GerbeMorphismPullback:

* {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso)}`mapIso`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap)}`homMap`: transport
  of local isomorphisms and morphisms by {name (full := CategoryTheory.Iso.isoCongr)}`Iso.isoCongr`
  and {name (full := CategoryTheory.Iso.homCongr)}`Iso.homCongr`, with
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_hom)}`mapIso_hom`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap_restrict)}`homMap_restrict`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_restrict)}`mapIso_restrict`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap_id)}`homMap_id`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap_comp)}`homMap_comp`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_refl)}`mapIso_refl`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_trans)}`mapIso_trans`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_symm)}`mapIso_symm`,
  and {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.id_homMap)}`id_homMap`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.id_mapIso)}`id_mapIso` for
  the identity transformation.
* {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.exists_covering_iso_map)}`exists_covering_iso_map`:
  local isomorphy of $`x` and $`y` gives that of $`\eta_U x` and $`\eta_U y`.
* {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_act)}`mapIso_act`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap_homAct)}`homMap_homAct`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_difference)}`mapIso_difference`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_injective)}`mapIso_injective`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap_injective)}`homMap_injective`:
  compatibility with the bands.
* {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.preimageIso)}`preimageIso`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.mapIso_preimageIso)}`mapIso_preimageIso`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.preimageIso_mapIso)}`preimageIso_mapIso`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.preimageIso_eq)}`preimageIso_eq`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.preimageIso_act)}`preimageIso_act`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.preimageIso_restrict)}`preimageIso_restrict`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.isomEquiv)}`isomEquiv`,
  {forward (full := CategoryTheory.Pseudofunctor.GerbeMorphismPullback.homMap_surjective_of_anchor)}`homMap_surjective_of_anchor`:
  the anchored inverse.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Definition 31.1 and Lemma 31.3
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.GerbeMorphismPullback

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (η : StrongTrans F G) {U V : C} (f : V ⟶ U) {x y z : F.obj (.mk (op U))}

/-! ### Transport without bands -/

/-- The transport $`h_f(p) = c_f(x)^{-1} \gg \eta_V(p) \gg c_f(y)` of a local morphism
$`p : F(f) x \longrightarrow F(f) y`. -/
noncomputable def homMap
    (p : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y) :
    (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ⟶
      (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y) :=
  (η.naturalityObjIso f.op.toLoc x).homCongr (η.naturalityObjIso f.op.toLoc y)
    ((η.app (.mk (op V))).toFunctor.map p)

theorem homMap_def
    (p : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y) :
    homMap η f p =
      (η.naturalityObjIso f.op.toLoc x).inv ≫ (η.app (.mk (op V))).toFunctor.map p ≫
        (η.naturalityObjIso f.op.toLoc y).hom :=
  (rfl)

/-- On the restriction of a global morphism $`p : x \longrightarrow y`, the transport is
$`G(f) (\eta_U p)`. -/
@[simp]
theorem homMap_restrict (p : x ⟶ y) :
    homMap η f ((F.map f.op.toLoc).toFunctor.map p) =
      (G.map f.op.toLoc).toFunctor.map ((η.app (.mk (op U))).toFunctor.map p) := by
  rw [homMap_def, StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_inv]
  exact StrongTrans.naturality_naturality_1 η f.op.toLoc p

@[simp]
theorem homMap_id (x : F.obj (.mk (op U))) :
    homMap η f (𝟙 ((F.map f.op.toLoc).toFunctor.obj x)) = 𝟙 _ := by
  simp [homMap_def]

@[simp]
theorem homMap_comp
    (p : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y)
    (q : (F.map f.op.toLoc).toFunctor.obj y ⟶ (F.map f.op.toLoc).toFunctor.obj z) :
    homMap η f (p ≫ q) = homMap η f p ≫ homMap η f q := by
  simp [homMap_def]

/-- The transport $`M_f(p) = c_f(x)^{-1} \ll\gg \eta_V(p) \ll\gg c_f(y)` of a local isomorphism
$`p : F(f) x \cong F(f) y`. -/
noncomputable def mapIso
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ≅
      (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y) :=
  (η.naturalityObjIso f.op.toLoc x).isoCongr (η.naturalityObjIso f.op.toLoc y)
    ((η.app (.mk (op V))).toFunctor.mapIso p)

/-- The transported isomorphism has the transported morphism as its underlying morphism. -/
@[simp]
theorem mapIso_hom
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    (mapIso η f p).hom = homMap η f p.hom := by
  simp [mapIso, homMap_def]

@[simp]
theorem mapIso_inv
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    (mapIso η f p).inv = homMap η f p.inv := by
  simp [mapIso, homMap_def]

/-- On the restriction of a global isomorphism $`p : x \cong y`, the transport is
$`G(f) (\eta_U p)`. -/
@[simp]
theorem mapIso_restrict (p : x ≅ y) :
    mapIso η f ((F.map f.op.toLoc).toFunctor.mapIso p) =
      (G.map f.op.toLoc).toFunctor.mapIso ((η.app (.mk (op U))).toFunctor.mapIso p) := by
  ext; simp

@[simp]
theorem mapIso_refl (x : F.obj (.mk (op U))) :
    mapIso η f (Iso.refl ((F.map f.op.toLoc).toFunctor.obj x)) = Iso.refl _ := by
  ext; simp

@[simp]
theorem mapIso_trans
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)
    (q : (F.map f.op.toLoc).toFunctor.obj y ≅ (F.map f.op.toLoc).toFunctor.obj z) :
    mapIso η f (p ≪≫ q) = mapIso η f p ≪≫ mapIso η f q := by
  ext; simp

@[simp]
theorem mapIso_symm
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    mapIso η f p.symm = (mapIso η f p).symm := by
  ext; simp

/-- *Local isomorphy transfers along {lean}`η`.* If {lean}`x` and {lean}`y` become isomorphic after
pullback along every arrow of a covering sieve of {lean}`U`, then so do $`\eta_U x` and $`\eta_U y`,
by the transports {name}`mapIso`. -/
theorem exists_covering_iso_map {J : GrothendieckTopology C}
    (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      Nonempty ((G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ≅
        (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y)) :=
  h.imp fun _ ⟨hR, hxy⟩ ↦ ⟨hR, fun _ f hf ↦ (hxy f hf).map (mapIso η f)⟩

/-- For the identity transformation, the transport of a local morphism is the morphism itself. -/
@[simp]
theorem id_homMap
    (p : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y) :
    homMap (StrongTrans.id F) f p = p := by
  simp [homMap_def, StrongTrans.id]

/-- For the identity transformation, the transport of a local isomorphism is the isomorphism
itself. -/
@[simp]
theorem id_mapIso
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    mapIso (StrongTrans.id F) f p = p :=
  Iso.ext ((mapIso_hom _ f p).trans (id_homMap f p.hom))

/-! ### Compatibility with the bands -/

variable {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{w}}
  (bF : F.AbelianBanding J A) (bG : G.AbelianBanding J A)

variable [BandPreserving bF bG η]

/-- *Compatibility with the action.* The transport of the action of $`a \in A(V)` on a local
isomorphism is the action of {lean}`a` on its transport. -/
theorem mapIso_act
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)
    (a : Multiplicative (A.obj.obj (op V))) :
    mapIso η f (bF.act p a) = bG.act (mapIso η f p) a := by
  rw [mapIso, BandedMorphism.map_act bF bG η]
  simp [mapIso, AbelianBanding.act_trans]

/-- *Compatibility with the action on morphisms.* The transport of the action
{name (full := CategoryTheory.Pseudofunctor.AbelianBanding.homAct)}`homAct` of $`a \in A(V)` on a
local morphism is the action of {lean}`a` on its transport. -/
theorem homMap_homAct
    (p : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y)
    (a : Multiplicative (A.obj.obj (op V))) :
    homMap η f (bF.homAct p a) = bG.homAct (homMap η f p) a := by
  -- The transport of the band automorphism of `a` at `F(f) y` is the band automorphism of `a` at
  -- `G(f) (η_U y)`: this is `mapIso_act` on the identity of `F(f) y`.
  have h := congrArg Iso.hom
    (mapIso_act η f bF bG (Iso.refl ((F.map f.op.toLoc).toFunctor.obj y)) a)
  simp only [mapIso_hom, mapIso_refl, AbelianBanding.act_refl] at h
  rw [AbelianBanding.homAct_def, AbelianBanding.homAct_def, homMap_comp, h]

/-- *Compatibility with the difference.* The difference of transported local isomorphisms is the
difference of the local isomorphisms. -/
theorem mapIso_difference
    (p q : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    bG.difference (mapIso η f p) (mapIso η f q) = bF.difference p q := by
  rw [AbelianBanding.difference_eq_iff, ← mapIso_act η f bF bG, AbelianBanding.act_difference]

include bF bG in
/-- *Injectivity on local isomorphisms*, with no anchor. -/
theorem mapIso_injective :
    Function.Injective fun
      p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y ↦
        mapIso η f p :=
  (Iso.isoCongr _ _).injective.comp (BandedMorphism.mapIso_injective bF bG η)

include bF bG in
/-- *Injectivity on local morphisms* when the fibre of {lean}`F` over {lean}`V` is a groupoid, for
instance when {lean}`F` is a gerbe. -/
theorem homMap_injective [IsGroupoid (F.obj (.mk (op V)))] :
    Function.Injective fun
      p : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y ↦
        homMap η f p :=
  (Iso.homCongr _ _).injective.comp (BandedMorphism.faithful bF bG η).map_injective

/-- *The anchored inverse on local isomorphisms.* Given a local anchor
$`p : F(f) x \cong F(f) y`, the preimage of $`q : G(f) (\eta_U x) \cong G(f) (\eta_U y)` is the
{name}`BandedMorphism.preimageIso` of $`c_f(x) \ll\gg q \ll\gg c_f(y)^{-1}`. -/
noncomputable def preimageIso
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)
    (q : (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ≅
      (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y)) :
    (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y :=
  BandedMorphism.preimageIso bF bG η p
    (((η.naturalityObjIso f.op.toLoc x).isoCongr (η.naturalityObjIso f.op.toLoc y)).symm q)

/-- *The anchored bijection on local isomorphisms.* Given a local anchor $`p : F(f) x \cong F(f) y`,
$`M_f` is a bijection $`(F(f) x \cong F(f) y) \simeq (G(f) (\eta_U x) \cong G(f) (\eta_U y))` with
inverse {lean}`preimageIso η f bF bG p`: the bijection {name}`BandedMorphism.isomEquiv` applied to
{lean}`p` over {lean}`V` followed by conjugation with $`c_f`. -/
noncomputable def isomEquiv
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) ≃
      ((G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ≅
        (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y)) :=
  (BandedMorphism.isomEquiv bF bG η p).trans
    ((η.naturalityObjIso f.op.toLoc x).isoCongr (η.naturalityObjIso f.op.toLoc y))

@[simp]
theorem isomEquiv_apply
    (p q : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    isomEquiv η f bF bG p q = mapIso η f q := by
  rw [isomEquiv, Equiv.trans_apply, BandedMorphism.isomEquiv_apply, mapIso]

@[simp]
theorem isomEquiv_symm_apply
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)
    (q : (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ≅
      (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y)) :
    (isomEquiv η f bF bG p).symm q = preimageIso η f bF bG p q := by
  rw [isomEquiv, Equiv.symm_trans_apply, BandedMorphism.isomEquiv_symm_apply, preimageIso]

/-- $`M_f` maps the preimage of {lean}`q` to {lean}`q`. -/
@[simp]
theorem mapIso_preimageIso
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)
    (q : (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ≅
      (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y)) :
    mapIso η f (preimageIso η f bF bG p q) = q := by
  simpa using (isomEquiv η f bF bG p).apply_symm_apply q

/-- The preimage of the transport of {lean}`q` is {lean}`q`. -/
@[simp]
theorem preimageIso_mapIso
    (p q : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    preimageIso η f bF bG p (mapIso η f q) = q := by
  simpa using (isomEquiv η f bF bG p).symm_apply_apply q

/-- The preimage does not depend on the anchor. -/
theorem preimageIso_eq
    (p p' : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)
    (q : (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ≅
      (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y)) :
    preimageIso η f bF bG p q = preimageIso η f bF bG p' q :=
  mapIso_injective η f bF bG (by simp only [mapIso_preimageIso])

/-- The preimage is compatible with the action of the coefficients. -/
theorem preimageIso_act
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y)
    (q : (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj x) ≅
      (G.map f.op.toLoc).toFunctor.obj ((η.app (.mk (op U))).toFunctor.obj y))
    (a : Multiplicative (A.obj.obj (op V))) :
    preimageIso η f bF bG p (bG.act q a) = bF.act (preimageIso η f bF bG p q) a :=
  mapIso_injective η f bF bG (by simp only [mapIso_preimageIso, mapIso_act η f bF bG])

/-- On restrictions of a global anchor $`p : x \cong y` and of a global
$`q : \eta_U x \cong \eta_U y`, the preimage is the restriction of the global preimage
{lean}`BandedMorphism.preimageIso bF bG η p q`. -/
theorem preimageIso_restrict (p : x ≅ y)
    (q : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj y) :
    preimageIso η f bF bG ((F.map f.op.toLoc).toFunctor.mapIso p)
        ((G.map f.op.toLoc).toFunctor.mapIso q) =
      (F.map f.op.toLoc).toFunctor.mapIso (BandedMorphism.preimageIso bF bG η p q) :=
  mapIso_injective η f bF bG (by
    simp only [mapIso_preimageIso, mapIso_restrict, BandedMorphism.map_preimageIso])

include bF bG in
/-- *Surjectivity on local morphisms with an anchor.* When the fibre of {lean}`G` over {lean}`V` is
a groupoid and $`F(f) x \cong F(f) y` is inhabited, every morphism
$`G(f) (\eta_U x) \longrightarrow G(f) (\eta_U y)` is the transport of a local morphism. -/
theorem homMap_surjective_of_anchor [IsGroupoid (G.obj (.mk (op V)))]
    (p : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) :
    Function.Surjective fun
      r : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y ↦
        homMap η f r :=
  (Iso.homCongr _ _).surjective.comp (BandedMorphism.hom_surjective_of_anchor bF bG η p)

end CategoryTheory.Pseudofunctor.GerbeMorphismPullback
