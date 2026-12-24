/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Basic
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import scripts.DocRoles

set_option doc.verso true

/-!
# Band-preserving transformations on isomorphisms and automorphisms

Let $`bF` and $`bG` be $`A`-bandings of pseudofunctors $`F` and $`G`, for one sheaf of abelian
groups $`A`, and let $`\eta : F \longrightarrow G` be a strong transformation preserving the bands.
Write $`\eta_U` for its component functor over $`U`. Since $`\eta_U` carries band automorphisms to
band automorphisms, it is compatible with the action of the coefficients $`A(U)` on the isomorphisms
$`x \cong y` of the fibre
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.map_act)}`BandedMorphism.map_act`)
and leaves their differences unchanged
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.map_difference)}`BandedMorphism.map_difference`).
As the action is free, $`\eta_U` is injective on isomorphisms
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.mapIso_injective)}`BandedMorphism.mapIso_injective`),
hence faithful when the fibre of $`F` over $`U` is a groupoid, for instance when $`F` is a gerbe
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.faithful)}`BandedMorphism.faithful`).

Given an isomorphism $`p : x \cong y` (an anchor; it is data, never inferred from local
nonemptiness), every isomorphism $`q : \eta_U x \cong \eta_U y` has the preimage
$`p \cdot (q - \eta_U p)`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso)}`BandedMorphism.preimageIso`),
independent of the anchor. So $`\eta_U` is a bijection
$`(x \cong y) \simeq (\eta_U x \cong \eta_U y)` as soon as $`x \cong y` is inhabited
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.isomEquiv)}`BandedMorphism.isomEquiv`),
and full on that pair when the fibre of $`G` over $`U` is a groupoid
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.hom_surjective_of_anchor)}`BandedMorphism.hom_surjective_of_anchor`).
On automorphisms, $`\eta_U` is the composite of the two band identifications
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.autEquiv)}`BandedMorphism.autEquiv`).

Composition of band-preserving transformations is
{name}`CategoryTheory.Pseudofunctor.BandPreserving.comp`. For the identity transformation the
anchored inverse is the identity
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso_id)}`BandedMorphism.preimageIso_id`),
and for a composite $`\eta \gg \theta` it is the anchored inverse of $`\eta` after that of $`\theta`
at the image anchor
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso_comp)}`BandedMorphism.preimageIso_comp`);
the same holds for the bijections on isomorphisms and the equivalences on automorphisms.

## Main declarations

In the namespace CategoryTheory.Pseudofunctor.BandedMorphism:

* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.map_act)}`map_act`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.map_difference)}`map_difference`:
  compatibility with the action and the difference.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.mapIso_injective)}`mapIso_injective`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.faithful)}`faithful`: injectivity on
  isomorphisms and faithfulness.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso)}`preimageIso`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.map_preimageIso)}`map_preimageIso`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso_map)}`preimageIso_map`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso_eq)}`preimageIso_eq`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso_act)}`preimageIso_act`:
  the anchored inverse on isomorphisms.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.isomEquiv)}`isomEquiv`: the
  bijection $`(x \cong y) \simeq (\eta_U x \cong \eta_U y)` given an anchor.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.hom_surjective_of_anchor)}`hom_surjective_of_anchor`:
  fullness on a pair with an anchor.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.autEquiv)}`autEquiv`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.autEquiv_apply)}`autEquiv_apply`:
  the multiplicative equivalence $`\operatorname{Aut}(x) \simeq_{*} \operatorname{Aut}(\eta_U(x))`,
  equal to the map induced by $`\eta_U` on automorphisms ({name}`CategoryTheory.Functor.mapAut`).
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso_id)}`preimageIso_id`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.preimageIso_comp)}`preimageIso_comp`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.isomEquiv_id)}`isomEquiv_id`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.isomEquiv_comp)}`isomEquiv_comp`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.autEquiv_id)}`autEquiv_id`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.autEquiv_comp)}`autEquiv_comp`: the
  identity transformation and composites.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Definition 31.1 and Lemma 31.3
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

section BandCompatible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {A B : Sheaf J AddCommGrpCat.{w}}

/-- A transformation compatible with {lean}`φ` carries the action of a coefficient {lean}`a` on a
local morphism to the action of $`\varphi a` on its image. -/
lemma BandCompatible.mapPullHom_homAct {bF : F.AbelianBanding J A} (bG : G.AbelianBanding J B)
    (φ : A ⟶ B) (η : StrongTrans F G) [BandCompatible φ bF bG η]
    ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄ ⦃Y : C⦄
    ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (m : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (a : Multiplicative (A.obj.obj (op Y))) :
    η.mapPullHom (bF.homAct m a) =
      bG.homAct (η.mapPullHom m) (.ofAdd (φ.hom.app (op Y) a.toAdd)) := by
  rw [StrongTrans.mapPullHom_def, StrongTrans.mapPullHom_def, AbelianBanding.homAct_def,
    AbelianBanding.homAct_def, Functor.map_comp, BandCompatible.map_mulEquiv_hom bG φ η]
  simp only [Category.assoc]
  congr 2
  exact bG.mulEquiv_hom_comp ((Cat.Hom.toNatIso (η.naturality f₂.op.toLoc)).app M₂) _

end BandCompatible

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{w}} (bF : F.AbelianBanding J A)
  (bG : G.AbelianBanding J A) (η : StrongTrans F G) [BandPreserving bF bG η] {U : C}
  {x y : F.obj (.mk (op U))}

/-- *Compatibility with the action.* The component functor $`\eta_U` carries the action of a
coefficient on an isomorphism to the action of the same coefficient on its image. -/
theorem map_act (p : x ≅ y) (a : Multiplicative (A.obj.obj (op U))) :
    (η.app (.mk (op U))).toFunctor.mapIso (bF.act p a) =
      bG.act ((η.app (.mk (op U))).toFunctor.mapIso p) a := by
  ext
  simp [BandPreserving.map_mulEquiv_hom bG η]

/-- *Compatibility with the difference.* The difference of the images of {lean}`p` and {lean}`q`
under $`\eta_U` is the difference of {lean}`p` and {lean}`q`. -/
theorem map_difference (p q : x ≅ y) :
    bG.difference ((η.app (.mk (op U))).toFunctor.mapIso p)
        ((η.app (.mk (op U))).toFunctor.mapIso q) = bF.difference p q := by
  rw [AbelianBanding.difference_eq_iff, ← map_act bF bG η, AbelianBanding.act_difference]

include bF bG in
/-- *Injectivity on isomorphisms.* Isomorphisms with the same image under $`\eta_U` are equal: their
difference is $`1`. -/
theorem mapIso_injective :
    Function.Injective fun p : x ≅ y ↦ (η.app (.mk (op U))).toFunctor.mapIso p := by
  intro p q h
  have hd := map_difference bF bG η p q
  simp only at h
  rw [h, AbelianBanding.difference_self] at hd
  rw [← bF.act_difference p q, ← hd, AbelianBanding.act_one]

include bF bG in
/-- *Faithfulness.* When the fibre of {lean}`F` over {lean}`U` is a groupoid, for instance when
{lean}`F` is a gerbe, the component functor $`\eta_U` of a band-preserving transformation is
faithful. -/
theorem faithful [IsGroupoid (F.obj (.mk (op U)))] :
    (η.app (.mk (op U))).toFunctor.Faithful where
  map_injective {x y} f g h := by
    have h' : (η.app (.mk (op U))).toFunctor.mapIso (asIso f) =
        (η.app (.mk (op U))).toFunctor.mapIso (asIso g) := Iso.ext (by simpa using h)
    simpa using congrArg Iso.hom (mapIso_injective bF bG η h')

/-- *The anchored inverse on isomorphisms.* Given an isomorphism $`p : x \cong y`, the preimage of
$`q : \eta_U x \cong \eta_U y` is the action on {lean}`p` of the difference of $`\eta_U p` and
{lean}`q`. -/
def preimageIso (p : x ≅ y)
    (q : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj y) : x ≅ y :=
  bF.act p (bG.difference ((η.app (.mk (op U))).toFunctor.mapIso p) q)

omit [BandPreserving bF bG η] in
theorem preimageIso_def (p : x ≅ y)
    (q : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj y) :
    preimageIso bF bG η p q =
      bF.act p (bG.difference ((η.app (.mk (op U))).toFunctor.mapIso p) q) :=
  (rfl)

/-- $`\eta_U` maps the preimage of {lean}`q` to {lean}`q`. -/
@[simp]
theorem map_preimageIso (p : x ≅ y)
    (q : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj y) :
    (η.app (.mk (op U))).toFunctor.mapIso (preimageIso bF bG η p q) = q := by
  rw [preimageIso_def, map_act bF bG η, AbelianBanding.act_difference]

/-- The preimage of the image of {lean}`q` is {lean}`q`. -/
@[simp]
theorem preimageIso_map (p q : x ≅ y) :
    preimageIso bF bG η p ((η.app (.mk (op U))).toFunctor.mapIso q) = q := by
  rw [preimageIso_def, map_difference bF bG η, AbelianBanding.act_difference]

/-- The preimage does not depend on the anchor. -/
theorem preimageIso_eq (p p' : x ≅ y)
    (q : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj y) :
    preimageIso bF bG η p q = preimageIso bF bG η p' q :=
  mapIso_injective bF bG η (by simp only [map_preimageIso])

/-- The preimage is compatible with the action of the coefficients. -/
theorem preimageIso_act (p : x ≅ y)
    (q : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj y)
    (a : Multiplicative (A.obj.obj (op U))) :
    preimageIso bF bG η p (bG.act q a) = bF.act (preimageIso bF bG η p q) a :=
  mapIso_injective bF bG η (by simp only [map_preimageIso, map_act bF bG η])

/-- *The anchored bijection on isomorphisms.* Given an isomorphism $`p : x \cong y`, the component
functor $`\eta_U` is a bijection $`(x \cong y) \simeq (\eta_U x \cong \eta_U y)`, with inverse
{lean}`preimageIso bF bG η p`. -/
def isomEquiv (p : x ≅ y) :
    (x ≅ y) ≃ ((η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj y) where
  toFun q := (η.app (.mk (op U))).toFunctor.mapIso q
  invFun := preimageIso bF bG η p
  left_inv := preimageIso_map bF bG η p
  right_inv := map_preimageIso bF bG η p

@[simp]
theorem isomEquiv_apply (p q : x ≅ y) :
    isomEquiv bF bG η p q = (η.app (.mk (op U))).toFunctor.mapIso q :=
  (rfl)

@[simp]
theorem isomEquiv_symm_apply (p : x ≅ y)
    (q : (η.app (.mk (op U))).toFunctor.obj x ≅ (η.app (.mk (op U))).toFunctor.obj y) :
    (isomEquiv bF bG η p).symm q = preimageIso bF bG η p q :=
  (rfl)

/-- The anchored bijection does not depend on the anchor. -/
theorem isomEquiv_eq (p p' : x ≅ y) : isomEquiv bF bG η p = isomEquiv bF bG η p' :=
  Equiv.ext fun _ ↦ rfl

include bF bG in
/-- *Fullness on an anchored pair.* When the fibre of {lean}`G` over {lean}`U` is a groupoid and
$`x \cong y` is inhabited, every morphism $`\eta_U x \longrightarrow \eta_U y` is the image of a
morphism $`x \longrightarrow y`. -/
theorem hom_surjective_of_anchor [IsGroupoid (G.obj (.mk (op U)))] (p : x ≅ y) :
    Function.Surjective fun f : x ⟶ y ↦ (η.app (.mk (op U))).toFunctor.map f := by
  intro q
  refine ⟨(preimageIso bF bG η p (asIso q)).hom, ?_⟩
  exact congrArg Iso.hom (map_preimageIso bF bG η p (asIso q))

/-- *Automorphisms.* The composite of the band identifications
$`\operatorname{Aut}(x) \simeq_{*} A(U) \simeq_{*} \operatorname{Aut}(\eta_U(x))`. It is the map
{lean}`(η.app (.mk (op U))).toFunctor.mapAut` ({forward}`BandedMorphism.autEquiv_apply`). -/
def autEquiv (x : F.obj (.mk (op U))) : Aut x ≃* Aut ((η.app (.mk (op U))).toFunctor.obj x) :=
  (bF.mulEquiv U x).symm.trans (bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x))

omit [BandPreserving bF bG η] in
@[simp]
theorem autEquiv_mulEquiv (x : F.obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))) :
    autEquiv bF bG η x (bF.mulEquiv U x a) =
      bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) a := by
  simp [autEquiv]

omit [BandPreserving bF bG η] in
@[simp]
theorem autEquiv_symm_mulEquiv (x : F.obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))) :
    (autEquiv bF bG η x).symm (bG.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) a) =
      bF.mulEquiv U x a := by
  rw [MulEquiv.symm_apply_eq, autEquiv_mulEquiv]

/-- The automorphism equivalence is {lean}`(η.app (.mk (op U))).toFunctor.mapAut`,
by band preservation. -/
theorem autEquiv_apply (x : F.obj (.mk (op U))) (g : Aut x) :
    autEquiv bF bG η x g = (η.app (.mk (op U))).toFunctor.mapAut x g := by
  obtain ⟨a, rfl⟩ := (bF.mulEquiv U x).surjective g
  rw [autEquiv_mulEquiv, BandPreserving.mapAut_mulEquiv (bG := bG) (η := η)]

end CategoryTheory.Pseudofunctor.BandedMorphism

namespace CategoryTheory.Pseudofunctor.BandedMorphism

/-! ### The identity transformation and composites -/

open scoped Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{w}} (bF : F.AbelianBanding J A)
  (bG : G.AbelianBanding J A) (bH : H.AbelianBanding J A) {U : C} {x y : F.obj (.mk (op U))}

/-- For the identity transformation, the anchored bijection on isomorphisms is the identity. -/
@[simp]
theorem isomEquiv_id (p : x ≅ y) : isomEquiv bF bF (StrongTrans.id F) p = Equiv.refl (x ≅ y) :=
  -- The component of `StrongTrans.id F` is `𝟙`, whose functor is `𝟭` (`Cat.Hom.id_toFunctor`), so
  -- `isomEquiv_apply` gives `mapIso q = q` by `rfl`. The statement itself only type-checks
  -- through this reduction, which is why it cannot be reached by rewriting.
  Equiv.ext fun _ ↦ rfl

/-- For the identity transformation, the anchored inverse of {lean}`q` is {lean}`q`, for every
anchor. -/
@[simp]
theorem preimageIso_id (p q : x ≅ y) : preimageIso bF bF (StrongTrans.id F) p q = q :=
  -- `q` is its own image under the identity functor (`Cat.Hom.id_toFunctor`) by `rfl`, so this is
  -- `preimageIso_map` at `q`.
  preimageIso_map bF bF (StrongTrans.id F) p q

/-- For the identity transformation, the equivalence on automorphisms is the identity. -/
@[simp]
theorem autEquiv_id (x : F.obj (.mk (op U))) :
    autEquiv bF bF (StrongTrans.id F) x = MulEquiv.refl (Aut x) :=
  MulEquiv.ext fun g ↦ by
    obtain ⟨a, rfl⟩ := (bF.mulEquiv U x).surjective g
    -- The identity functor fixes `x` by `rfl` (`Cat.Hom.id_obj`).
    exact autEquiv_mulEquiv bF bF (StrongTrans.id F) x a

/-- *Composites, on isomorphisms.* The anchored bijection of $`\eta \gg \theta` at {lean}`p` is that
of {lean}`η` at {lean}`p` followed by that of {lean}`θ` at $`\eta_U p`. -/
theorem isomEquiv_comp (η : F ⟶ G) (θ : G ⟶ H) [BandPreserving bF bG η] [BandPreserving bG bH θ]
    (p : x ≅ y) :
    haveI : BandPreserving bF bH (η ≫ θ) := BandPreserving.comp bG η θ
    isomEquiv bF bH (η ≫ θ) p =
      (isomEquiv bF bG η p).trans (isomEquiv bG bH θ ((η.app (.mk (op U))).toFunctor.mapIso p)) :=
  -- The component of `η ≫ θ` is `η_U ≫ θ_U` (`StrongTrans.comp_app`), whose functor is
  -- `η_U ⋙ θ_U` (`Cat.Hom.comp_toFunctor`), and both hold by `rfl`. The statement itself only
  -- type-checks through these reductions, which is why it cannot be reached by rewriting.
  Equiv.ext fun _ ↦ rfl

/-- *Composites, anchored inverse.* The anchored inverse of $`\eta \gg \theta` at {lean}`p` is the
anchored inverse of {lean}`η` at {lean}`p` applied to the anchored inverse of {lean}`θ` at
$`\eta_U p`. -/
theorem preimageIso_comp (η : F ⟶ G) (θ : G ⟶ H) [BandPreserving bF bG η]
    [BandPreserving bG bH θ] (p : x ≅ y)
    (q : ((η ≫ θ).app (.mk (op U))).toFunctor.obj x ≅ ((η ≫ θ).app (.mk (op U))).toFunctor.obj y) :
    haveI : BandPreserving bF bH (η ≫ θ) := BandPreserving.comp bG η θ
    preimageIso bF bH (η ≫ θ) p q =
      preimageIso bF bG η p
        (preimageIso bG bH θ ((η.app (.mk (op U))).toFunctor.mapIso p) q) := by
  have : BandPreserving bF bH (η ≫ θ) := BandPreserving.comp bG η θ
  rw [← isomEquiv_symm_apply, isomEquiv_comp bF bG bH η θ p]
  -- `rw [Equiv.symm_trans_apply]` fails: the codomains agree only up to `StrongTrans.comp_app`.
  exact Equiv.symm_trans_apply _ _ q

/-- *Composites, on automorphisms.* The equivalence on automorphisms of $`\eta \gg \theta` is that
of {lean}`η` followed by that of {lean}`θ`. -/
theorem autEquiv_comp (η : F ⟶ G) (θ : G ⟶ H) (x : F.obj (.mk (op U))) :
    autEquiv bF bH (η ≫ θ) x =
      (autEquiv bF bG η x).trans (autEquiv bG bH θ ((η.app (.mk (op U))).toFunctor.obj x)) :=
  MulEquiv.ext fun g ↦ by
    obtain ⟨a, rfl⟩ := (bF.mulEquiv U x).surjective g
    -- `(η ≫ θ)_U x` is `θ_U (η_U x)` by `rfl` (`StrongTrans.comp_app`, `Cat.Hom.comp_obj`).
    exact (autEquiv_mulEquiv bF bH (η ≫ θ) x a).trans
      ((congrArg (autEquiv bG bH θ _) (autEquiv_mulEquiv bF bG η x a)).trans
        (autEquiv_mulEquiv bG bH θ _ a)).symm

end CategoryTheory.Pseudofunctor.BandedMorphism
