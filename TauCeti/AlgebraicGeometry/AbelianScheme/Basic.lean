/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import scripts.DocRoles

set_option doc.verso true

/-!
# Abelian schemes

An *abelian scheme* over a scheme $`S` is a group object $`A` in
{name (full := CategoryTheory.Over)}`Over` $`S` whose structure morphism is proper and smooth with
geometrically connected fibres. No commutativity, relative dimension or ample line bundle is part of
the data: commutativity is a theorem, the relative dimension is a locally constant function on $`S`,
and a polarization is extra structure. The base $`S` is arbitrary, nonreduced bases included.

The structure {forward_lean (ns := TauCeti.AlgebraicGeometry.AbelianScheme)}`AbelianScheme S`
bundles the underlying object
{forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.toOver)}`toOver` in
{name (full := CategoryTheory.Over)}`Over` $`S` with its group law and the three properties of its
structure morphism. The underlying scheme is
{forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.toScheme)}`toScheme` and the zero section
is {forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.zeroSection)}`zeroSection`, a section
of the structure morphism.

The file also provides:

* {forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.baseChange)}`AbelianScheme.baseChange`:
  for $`f : T \longrightarrow S`, the pullback of $`A` along $`f`, with the group law transported by
  the monoidal pullback functor. Its group object is
  {forward_lean (ns := TauCeti.AlgebraicGeometry.AbelianScheme)}`(CategoryTheory.Over.pullback (f : T ⟶ S)).mapGrp.obj (CategoryTheory.Grp.mk (A : TauCeti.AlgebraicGeometry.AbelianScheme S).toOver)`
  ({forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.grpMk_baseChange_toOver)}`grpMk_baseChange_toOver`),
  so the point-group identification
  {name (scope := "TauCeti.AlgebraicGeometry.GroupScheme.BaseChange")}`TauCeti.GroupScheme.baseChangePointMulEquiv`
  applies to it directly.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.identity)}`AbelianScheme.identity`: the
  base $`S \longrightarrow S` with its trivial group law, the abelian scheme of relative dimension
  zero.
* the category of abelian schemes over $`S`, whose morphisms are morphisms of
  {name (full := CategoryTheory.Over)}`Over` $`S` preserving the group law
  ({name (full := CategoryTheory.IsMonHom)}`IsMonHom`), and the base-change functor
  {forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.baseChangeFunctor)}`AbelianScheme.baseChangeFunctor`.

A smooth morphism with geometrically connected fibres is geometrically integral
({name (scope := "TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral")}`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`).
That instance lives in
{module -checked}`TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral`, which this file
does not import; once it is imported, as in
{module -checked}`TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety`, the structure morphism of
an abelian scheme is geometrically integral by instance search. Together with properness this is
what identifies abelian schemes over a field with Tau Ceti's
{name (scope := "TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety")}`TauCeti.AlgebraicGeometry.AbelianVariety`,
in that file.

## References

* S. Kass, _Notes on abelian schemes_, §1.
* G. Faltings and C.-L. Chai, _Degeneration of abelian varieties_, Chapter I, §1.
* M. Olsson, _Compactifications of moduli of abelian varieties: an introduction_, §2.1.4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- An *abelian scheme* over a scheme {lean}`S`: a group object in {lean}`Over S` whose structure
morphism is proper and smooth with geometrically connected fibres.

The group-object structure lives on
{forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.toOver)}`toOver` in
{name (full := CategoryTheory.Over)}`Over` $`S`; the underlying scheme is
{forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.toScheme)}`toScheme`, defined as the
component {name (full := CategoryTheory.Comma.left)}`left` of
{forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.toOver)}`toOver`. No commutativity,
dimension or ample line bundle is part of the data. -/
structure AbelianScheme (S : Scheme.{u}) where
  /-- The underlying group scheme over {lean}`S`. -/
  toOver : Over S
  /-- The group law. -/
  grpObj : GrpObj toOver
  /-- The structure morphism is proper. -/
  isProper : IsProper toOver.hom
  /-- The structure morphism is smooth. -/
  smooth : Smooth toOver.hom
  /-- The structure morphism has geometrically connected fibres. -/
  geometricallyConnected : GeometricallyConnected toOver.hom

namespace AbelianScheme

variable {S T : Scheme.{u}}

attribute [instance] AbelianScheme.grpObj AbelianScheme.isProper AbelianScheme.smooth
  AbelianScheme.geometricallyConnected

/-- The underlying scheme of an abelian scheme. -/
noncomputable abbrev toScheme (A : AbelianScheme S) : Scheme.{u} :=
  A.toOver.left

/-- Two abelian schemes over {lean}`S` are equal when their underlying group objects are equal. -/
lemma ext {A B : AbelianScheme S} (h : Grp.mk A.toOver = Grp.mk B.toOver) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-! ### The zero section -/

/-- The zero section $`S \longrightarrow A` of an abelian scheme, that is, the unit of its group
law. -/
noncomputable abbrev zeroSection (A : AbelianScheme S) : S ⟶ A.toScheme :=
  η[A.toOver].left

/-- The zero section is a section of the structure morphism. Not a simp lemma: {name}`Over.w` and
{name}`Over.tensorUnit_hom` already prove it. -/
@[reassoc]
lemma zeroSection_comp_toOver_hom (A : AbelianScheme S) :
    A.zeroSection ≫ A.toOver.hom = 𝟙 S := by
  simpa only [Over.tensorUnit_hom] using η[A.toOver].w

/-! ### Base change -/

/-- The base change of an abelian scheme along a morphism $`f : T \longrightarrow S`, obtained by
pulling back the group scheme along {lean}`f`.

Properness, smoothness and geometric connectedness are stable under base change, and the monoidal
pullback functor carries the group-object structure ({name}`Functor.grpObjObj`). -/
@[expose] noncomputable def baseChange (A : AbelianScheme S) (f : T ⟶ S) : AbelianScheme T where
  toOver := (Over.pullback f).obj A.toOver
  grpObj := Functor.grpObjObj
  isProper := inferInstanceAs (IsProper (pullback.snd A.toOver.hom f))
  smooth := inferInstanceAs (Smooth (pullback.snd A.toOver.hom f))
  geometricallyConnected := inferInstanceAs (GeometricallyConnected (pullback.snd A.toOver.hom f))

@[simp]
lemma baseChange_toOver (A : AbelianScheme S) (f : T ⟶ S) :
    (A.baseChange f).toOver = (Over.pullback f).obj A.toOver :=
  (rfl)

/-- The underlying scheme of a base change is the fibre product of {lean}`A` with {lean}`T` over
{lean}`S`. -/
lemma baseChange_toScheme (A : AbelianScheme S) (f : T ⟶ S) :
    (A.baseChange f).toScheme = pullback A.toOver.hom f :=
  (rfl)

/-- The group object underlying a base change is the image of the group object of {lean}`A` under
the pullback functor on group objects. In particular the points of the base change are identified
with points of {lean}`A` by
{name (scope := "TauCeti.AlgebraicGeometry.GroupScheme.BaseChange")}`TauCeti.GroupScheme.baseChangePointMulEquiv`.
-/
lemma grpMk_baseChange_toOver (A : AbelianScheme S) (f : T ⟶ S) :
    Grp.mk (A.baseChange f).toOver = (Over.pullback f).mapGrp.obj (Grp.mk A.toOver) :=
  (rfl)

/-- The zero section of a base change is the pullback of the zero section of {lean}`A`: the point of
{lean}`pullback A.toOver.hom f` given by {lean}`f ≫ A.zeroSection` and {lean}`𝟙 T`. -/
lemma zeroSection_baseChange (A : AbelianScheme S) (f : T ⟶ S) :
    (A.baseChange f).zeroSection = pullback.lift (f ≫ A.zeroSection) (𝟙 T) (by
      rw [Category.assoc, zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]) := by
  refine pullback.hom_ext ?_ ((A.baseChange f).zeroSection_comp_toOver_hom.trans
    (pullback.lift_snd _ _ _).symm)
  -- The unit of the transported group law is `ε (Over.pullback f) ≫ (Over.pullback f).map η`.
  have hη : η[(A.baseChange f).toOver] =
      Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map η[A.toOver] :=
    Functor.obj.η_def _
  rw [zeroSection, hη, Over.comp_left, Over.ε_pullback_left, Category.assoc, IsIso.inv_comp_eq,
    pullback.lift_fst]
  simp only [Over.pullback_map_left, pullback.lift_fst, Over.tensorUnit_hom]
  rw [← pullback.condition_assoc, Category.id_comp]

/-! ### The identity abelian scheme -/

/-- The *identity abelian scheme* over {lean}`S`: the base $`S \longrightarrow S` with its trivial
group law. It is the abelian scheme of relative dimension zero. -/
@[expose] noncomputable def identity (S : Scheme.{u}) : AbelianScheme S where
  toOver := 𝟙_ (Over S)
  grpObj := inferInstance
  isProper := inferInstance
  smooth := inferInstance
  geometricallyConnected := inferInstance

@[simp]
lemma identity_toOver (S : Scheme.{u}) : (identity S).toOver = 𝟙_ (Over S) :=
  (rfl)

/-- The group object underlying the identity abelian scheme is the trivial group object. -/
lemma grpMk_identity_toOver (S : Scheme.{u}) :
    Grp.mk (identity S).toOver = Grp.trivial (Over S) :=
  (rfl)

/-- The zero section of the identity abelian scheme is the identity of {lean}`S`. -/
@[simp]
lemma zeroSection_identity (S : Scheme.{u}) : (identity S).zeroSection = 𝟙 S :=
  (rfl)

/-! ### Homomorphisms -/

noncomputable section

/-- Abelian schemes over {lean}`S` form a category whose morphisms are the morphisms of the
underlying group schemes over {lean}`S`, that is, morphisms of {lean}`Over S` preserving the group
law. -/
instance : Category (AbelianScheme S) :=
  inferInstanceAs (Category (InducedCategory _ (fun A : AbelianScheme S ↦ Grp.mk A.toOver)))

/-- Construct a homomorphism of abelian schemes from a morphism over {lean}`S` and proofs that it
preserves the unit and multiplication. -/
def homMk {A B : AbelianScheme S} (f : A.toOver ⟶ B.toOver)
    (one_f : η[A.toOver] ≫ f = η[B.toOver] := by cat_disch)
    (mul_f : μ[A.toOver] ≫ f = (f ⊗ₘ f) ≫ μ[B.toOver] := by cat_disch) : A ⟶ B :=
  InducedCategory.homMk (Grp.homMk'' f one_f mul_f)

/-- The forgetful functor from abelian schemes to their underlying group schemes over {lean}`S`. -/
@[expose] def toGrpFunctor : AbelianScheme S ⥤ Grp (Over S) :=
  inducedFunctor (fun A : AbelianScheme S ↦ Grp.mk A.toOver)

/-- The underlying group scheme is the group object on {lean}`A.toOver`. -/
@[simp]
lemma toGrpFunctor_obj (A : AbelianScheme S) : toGrpFunctor.obj A = Grp.mk A.toOver :=
  (rfl)

/-- The forgetful functor from abelian schemes over {lean}`S` to schemes over {lean}`S`. -/
@[expose] def toOverFunctor : AbelianScheme S ⥤ Over S :=
  toGrpFunctor ⋙ Grp.forget (Over S)

@[simp]
lemma toOverFunctor_obj (A : AbelianScheme S) : toOverFunctor.obj A = A.toOver :=
  (rfl)

/-- The underlying morphism over {lean}`S` of a homomorphism of abelian schemes. -/
abbrev toOverHom {A B : AbelianScheme S} (f : A ⟶ B) : A.toOver ⟶ B.toOver :=
  toOverFunctor.map f

/-- Forgetting the group structure from {lean}`toGrpFunctor.map f` recovers {lean}`toOverHom f`. -/
@[simp]
lemma toGrpFunctor_map_hom_hom {A B : AbelianScheme S} (f : A ⟶ B) :
    (toGrpFunctor.map f).hom.hom = toOverHom f :=
  (rfl)

/-- {name}`toOverHom` sends the identity homomorphism to the identity over {lean}`S`. Not a simp
lemma: {name}`toOverHom` is reducible, so {name}`Functor.map_id` and {name}`toOverFunctor_obj`
already prove it. -/
lemma toOverHom_id (A : AbelianScheme S) : toOverHom (𝟙 A) = 𝟙 A.toOver :=
  toOverFunctor.map_id A

/-- {name}`toOverHom` sends composition to composition over {lean}`S`. Not a simp lemma:
{name}`toOverHom` is reducible, so {name}`Functor.map_comp` already proves it. -/
@[reassoc]
lemma toOverHom_comp {A B C : AbelianScheme S} (f : A ⟶ B) (g : B ⟶ C) :
    toOverHom (f ≫ g) = toOverHom f ≫ toOverHom g :=
  toOverFunctor.map_comp f g

/-- A morphism over {lean}`S` between abelian schemes, in particular a homomorphism, is locally of
finite presentation. -/
instance locallyOfFinitePresentation_left {A B : AbelianScheme S} (f : A.toOver ⟶ B.toOver) :
    LocallyOfFinitePresentation f.left := by
  have : LocallyOfFinitePresentation (f.left ≫ B.toOver.hom) := by
    rw [Over.w f]
    infer_instance
  exact locallyOfFinitePresentation_of_comp f.left B.toOver.hom

/-- A morphism over {lean}`S` between abelian schemes, in particular a homomorphism, is proper. -/
instance isProper_left {A B : AbelianScheme S} (f : A.toOver ⟶ B.toOver) : IsProper f.left := by
  exact f.isProper_left

/-! The underlying scheme morphism of {forward_lean}`toGrpFunctor.map f` is
{forward_lean}`(toOverHom f).left` ({forward}`toGrpFunctor_map_hom_hom`); the following instances
transfer its properties, so that the group-scheme API applies to {forward_lean}`toGrpFunctor.map f`.
-/

/-- The underlying morphism of the group-scheme homomorphism {lean}`toGrpFunctor.map f` is locally
of finite presentation. -/
instance locallyOfFinitePresentation_toGrpFunctor_map_hom_hom_left {A B : AbelianScheme S}
    (f : A ⟶ B) : LocallyOfFinitePresentation (toGrpFunctor.map f).hom.hom.left :=
  inferInstanceAs (LocallyOfFinitePresentation (toOverHom f).left)

/-- The underlying morphism of the group-scheme homomorphism {lean}`toGrpFunctor.map f` is proper.
-/
instance isProper_toGrpFunctor_map_hom_hom_left {A B : AbelianScheme S} (f : A ⟶ B) :
    IsProper (toGrpFunctor.map f).hom.hom.left :=
  inferInstanceAs (IsProper (toOverHom f).left)

/-- Flatness of {lean}`(toOverHom f).left` transfers to the group-scheme homomorphism
{lean}`toGrpFunctor.map f`. -/
instance flat_toGrpFunctor_map_hom_hom_left {A B : AbelianScheme S} (f : A ⟶ B)
    [Flat (toOverHom f).left] : Flat (toGrpFunctor.map f).hom.hom.left :=
  inferInstanceAs (Flat (toOverHom f).left)

/-- Surjectivity of {lean}`(toOverHom f).left` transfers to the group-scheme homomorphism
{lean}`toGrpFunctor.map f`. -/
instance surjective_toGrpFunctor_map_hom_hom_left {A B : AbelianScheme S} (f : A ⟶ B)
    [Surjective (toOverHom f).left] : Surjective (toGrpFunctor.map f).hom.hom.left :=
  inferInstanceAs (Surjective (toOverHom f).left)

/-- The underlying group scheme of an abelian scheme is separated over the base, being proper. -/
instance isSeparated_toGrpFunctor_obj_X_hom (A : AbelianScheme S) :
    IsSeparated (toGrpFunctor.obj A).X.hom :=
  inferInstanceAs (IsSeparated A.toOver.hom)

/-- The underlying morphism of a homomorphism of abelian schemes preserves the group law. -/
instance {A B : AbelianScheme S} (f : A ⟶ B) : IsMonHom (toOverHom f) :=
  toGrpFunctor_map_hom_hom f ▸ (toGrpFunctor.map f).hom.isMonHom_hom

/-- A homomorphism of abelian schemes preserves the zero section. -/
@[reassoc]
lemma one_hom {A B : AbelianScheme S} (f : A ⟶ B) :
    η[A.toOver] ≫ toOverHom f = η[B.toOver] :=
  IsMonHom.one_hom _

/-- A homomorphism of abelian schemes preserves multiplication. -/
@[reassoc]
lemma mul_hom {A B : AbelianScheme S} (f : A ⟶ B) :
    μ[A.toOver] ≫ toOverHom f = (toOverHom f ⊗ₘ toOverHom f) ≫ μ[B.toOver] :=
  IsMonHom.mul_hom _

/-- A homomorphism of abelian schemes preserves inverses. -/
@[reassoc]
lemma inv_hom {A B : AbelianScheme S} (f : A ⟶ B) :
    ι[A.toOver] ≫ toOverHom f = toOverHom f ≫ ι[B.toOver] :=
  GrpObj.inv_hom _

/-- A homomorphism of abelian schemes carries the zero section of its source to the zero section
of its target. -/
@[reassoc]
lemma zeroSection_comp {A B : AbelianScheme S} (f : A ⟶ B) :
    A.zeroSection ≫ (toOverHom f).left = B.zeroSection := by
  rw [← Over.comp_left, one_hom]

/-- The underlying morphism over {lean}`S` of a homomorphism built by {name}`homMk` is the supplied
morphism. -/
@[simp]
lemma toOverHom_homMk {A B : AbelianScheme S} (f : A.toOver ⟶ B.toOver)
    (one_f : η[A.toOver] ≫ f = η[B.toOver] := by cat_disch)
    (mul_f : μ[A.toOver] ≫ f = (f ⊗ₘ f) ≫ μ[B.toOver] := by cat_disch) :
    toOverHom (homMk f one_f mul_f) = f :=
  (rfl)

/-- Forgetting a homomorphism of abelian schemes to its underlying morphism over {lean}`S` is
faithful. -/
instance : (toOverFunctor (S := S)).Faithful := by
  have : (toGrpFunctor (S := S)).Faithful := InducedCategory.faithful _
  unfold toOverFunctor
  infer_instance

/-- Two homomorphisms of abelian schemes are equal when their underlying scheme morphisms are
equal. -/
@[ext]
lemma hom_ext {A B : AbelianScheme S} {f g : A ⟶ B}
    (h : (toOverHom f).left = (toOverHom g).left) : f = g :=
  toOverFunctor.map_injective (Over.OverMorphism.ext h)

/-- Two homomorphisms of abelian schemes with the same underlying morphism over {lean}`S` are equal.
-/
lemma toOverHom_injective {A B : AbelianScheme S} {f g : A ⟶ B}
    (h : toOverHom f = toOverHom g) : f = g :=
  toOverFunctor.map_injective h

/-- A homomorphism of abelian schemes is a morphism over {lean}`S` that preserves the group law. -/
def homEquivIsMonHom (A B : AbelianScheme S) :
    (A ⟶ B) ≃ {f : A.toOver ⟶ B.toOver // IsMonHom f} where
  toFun f := ⟨toOverHom f, inferInstance⟩
  invFun f :=
    have := f.property
    homMk f.val (IsMonHom.one_hom f.val) (IsMonHom.mul_hom f.val)
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

@[simp]
lemma homEquivIsMonHom_apply_coe {A B : AbelianScheme S} (f : A ⟶ B) :
    (homEquivIsMonHom A B f : A.toOver ⟶ B.toOver) = toOverHom f :=
  (rfl)

/-- The homomorphism attached to a morphism over {lean}`S` preserving the group law has that
morphism as its morphism over {lean}`S`. -/
@[simp]
lemma toOverHom_homEquivIsMonHom_symm_apply {A B : AbelianScheme S}
    (g : {f : A.toOver ⟶ B.toOver // IsMonHom f}) :
    toOverHom ((homEquivIsMonHom A B).symm g) = g.val :=
  (rfl)

/-- Construct an isomorphism of abelian schemes from an isomorphism of the underlying schemes over
{lean}`S` that preserves the group law. -/
def isoMk {A B : AbelianScheme S} (e : A.toOver ≅ B.toOver) [IsMonHom e.hom] : A ≅ B :=
  InducedCategory.isoMk (Grp.mkIso' e)

@[simp]
lemma toOverHom_isoMk_hom {A B : AbelianScheme S} (e : A.toOver ≅ B.toOver) [IsMonHom e.hom] :
    toOverHom (isoMk e).hom = e.hom :=
  (rfl)

@[simp]
lemma toOverHom_isoMk_inv {A B : AbelianScheme S} (e : A.toOver ≅ B.toOver) [IsMonHom e.hom] :
    toOverHom (isoMk e).inv = e.inv :=
  (rfl)

/-- The base-change functor along $`f : T \longrightarrow S`, sending an abelian scheme $`A` to
{name (full := TauCeti.AlgebraicGeometry.AbelianScheme.baseChange)}`baseChange` of $`A` along $`f`
and a homomorphism to its pullback. -/
@[expose] def baseChangeFunctor (f : T ⟶ S) : AbelianScheme S ⥤ AbelianScheme T where
  obj A := A.baseChange f
  map g := InducedCategory.homMk ((Over.pullback f).mapGrp.map g.hom)
  map_id A := InducedCategory.hom_ext ((Over.pullback f).mapGrp.map_id (Grp.mk A.toOver))
  map_comp g h := InducedCategory.hom_ext ((Over.pullback f).mapGrp.map_comp g.hom h.hom)

@[simp]
lemma baseChangeFunctor_obj (f : T ⟶ S) (A : AbelianScheme S) :
    (baseChangeFunctor f).obj A = A.baseChange f :=
  (rfl)

/-- The base change of a homomorphism is its image under the pullback functor of {lean}`Over S`. -/
@[simp]
lemma toOverHom_baseChangeFunctor_map (f : T ⟶ S) {A B : AbelianScheme S} (g : A ⟶ B) :
    toOverHom ((baseChangeFunctor f).map g) = (Over.pullback f).map (toOverHom g) :=
  (rfl)

/-- The base change of a homomorphism, as a homomorphism of group schemes, is its image under the
pullback functor on group objects. -/
@[simp]
lemma toGrpFunctor_map_baseChangeFunctor_map (f : T ⟶ S) {A B : AbelianScheme S} (g : A ⟶ B) :
    toGrpFunctor.map ((baseChangeFunctor f).map g) =
      (Over.pullback f).mapGrp.map (toGrpFunctor.map g) :=
  (rfl)

end

end AbelianScheme

end AlgebraicGeometry

end TauCeti
