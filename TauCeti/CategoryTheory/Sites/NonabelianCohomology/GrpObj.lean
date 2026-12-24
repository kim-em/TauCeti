/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsors under a group object of a site

Let $`(C, J)` be a site whose topology is subcanonical, where $`C` is cartesian monoidal, and let
$`G` be a group object of $`C`, for instance a group scheme over a base scheme $`S` in
$`\operatorname{Over}(S)` with the fppf topology. The functor of points
$`T \mapsto (T \longrightarrow G)` is a sheaf of groups on $`C`, the sheaf of points $`h_G`. This
file compares the torsors of $`C` itself with the torsors under $`h_G` in the sense of
{name}`CategoryTheory.Sheaf.Torsor`.

An object $`X` of $`C` with an action of $`G` is a $`G`-torsor for $`J`,
$`\operatorname{IsTorsor}_J(G, X)`, when the morphism $`(g, x) \mapsto (g \cdot x, x)` from
$`G \otimes X` to $`X \otimes X` is an isomorphism and $`X` has sections locally for $`J`. Its
functor of points is then a torsor under $`h_G`,
{forward (full := CategoryTheory.GrothendieckTopology.IsTorsor.toTorsor)}`IsTorsor.toTorsor`, and
this assignment is fully faithful: morphisms of torsors of sheaves are exactly the equivariant
morphisms in $`C`. Consequently the classes in {name}`CategoryTheory.Sheaf.NonabelianH1` of $`h_G`
detect isomorphism of torsors of $`C`, the class of $`X` is the base point exactly when $`X` has a
global section, and an equivariant morphism of torsors is an isomorphism in $`C`. The $`G`-torsors
of $`C` form a full subcategory of the $`G`-module objects, and the functor of points
{forward (full := CategoryTheory.GrothendieckTopology.toTorsorFunctor)}`toTorsorFunctor` from it is
fully faithful. Conversely, a torsor $`P` under $`h_G` whose underlying sheaf is represented by an
object $`X` comes from a $`G`-torsor structure on $`X`: the action of $`G` on $`X` corresponds by
the Yoneda lemma to the action on $`P`, and $`P` is isomorphic to the torsor of points of $`X`. So
the essential image of the functor of points consists of the torsors whose underlying sheaf is
representable.

The sheaf of points is taken with values in groups of a universe $`\max(v, w)` for an arbitrary
$`w`, so that its torsors can be sheafified in a large site such as the big fppf site of a scheme;
this is what the functoriality
{name (full := CategoryTheory.Sheaf.NonabelianH1.map)}`NonabelianH1.map` along homomorphisms
requires.

## Main declarations

* {forward}`CategoryTheory.GrothendieckTopology.uliftYonedaGrp`: the functor sending a group object
  to its sheaf of points, whose underlying sheaf of sets is represented by the group object
  ({forward (full := CategoryTheory.GrothendieckTopology.uliftYonedaGrpObjRepresentableBy)}`uliftYonedaGrpObjRepresentableBy`).
  Its sections over $`U`, and those of its restriction to the slice over $`T`
  ({forward (full := CategoryTheory.GrothendieckTopology.uliftYonedaGrpOverObjEquiv)}`uliftYonedaGrpOverObjEquiv`),
  are the morphisms $`U \longrightarrow G`.
* {forward}`CategoryTheory.GrothendieckTopology.isMulCommutative_uliftYonedaGrp_obj_obj`: the sheaf
  of points of a commutative group object has commutative groups of sections.
* {forward}`CategoryTheory.GrothendieckTopology.uliftYonedaMulActionSheaf`: the sheaf of points of
  an object with an action of $`G`, with the action of the sheaf of points of $`G`, represented by
  the object
  ({forward (full := CategoryTheory.GrothendieckTopology.uliftYonedaMulActionSheafRepresentableBy)}`uliftYonedaMulActionSheafRepresentableBy`).
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor`: a torsor of $`C` under a group object.
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.toTorsor`: its functor of points, a torsor
  under the sheaf of points.
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.toTorsorSectionEquiv`: its sections are the
  morphisms into the torsor, and
  {forward (full := CategoryTheory.GrothendieckTopology.IsTorsor.toTorsorMulActionSheafSectionEquiv)}`IsTorsor.toTorsorMulActionSheafSectionEquiv`
  identifies them equivariantly with the sections of
  {forward (full := CategoryTheory.GrothendieckTopology.uliftYonedaMulActionSheaf)}`uliftYonedaMulActionSheaf`.
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.toTorsorHomEquiv`: morphisms of these sheaf
  torsors are the equivariant morphisms.
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.isIso_of_isModHom`: equivariant morphisms
  of torsors are isomorphisms.
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.mk_toTorsor_eq_one_iff`: a torsor is
  trivial if and only if it has a global section.
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.mk_toTorsor_eq_mk_toTorsor_iff`: two
  torsors have the same class if and only if there is an equivariant morphism between them.
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.map_mk_toTorsor_eq_mk_toTorsor_iff`: the
  map on torsor classes induced by a homomorphism $`\varphi` of group objects, computed by
  $`\varphi`-equivariant morphisms.
* {forward}`CategoryTheory.GrothendieckTopology.isTorsor_self`: a group object is a torsor under
  itself, with the trivial class
  ({forward (full := CategoryTheory.GrothendieckTopology.mk_toTorsor_isTorsor_self)}`mk_toTorsor_isTorsor_self`);
  a torsor is equivariantly isomorphic to it if and only if it has a global section
  ({forward (full := CategoryTheory.GrothendieckTopology.IsTorsor.exists_iso_isModHom_iff)}`IsTorsor.exists_iso_isModHom_iff`).
* {forward}`CategoryTheory.GrothendieckTopology.subsingleton_nonabelianH1_of_isTerminal`: the
  trivial group object has a single torsor class.
* {forward}`CategoryTheory.GrothendieckTopology.toTorsorFunctor`: the functor of points from the
  category of $`G`-torsors of $`C` to the category of torsors under the sheaf of points, fully
  faithful by
  {forward (full := CategoryTheory.GrothendieckTopology.fullyFaithfulToTorsorFunctor)}`fullyFaithfulToTorsorFunctor`.
* {forward}`CategoryTheory.Sheaf.Torsor.modObjOfRepresentableBy`,
  {forward (full := CategoryTheory.Sheaf.Torsor.isTorsor_of_representableBy)}`Sheaf.Torsor.isTorsor_of_representableBy`
  and
  {forward (full := CategoryTheory.Sheaf.Torsor.toTorsorIsoOfRepresentableBy)}`Sheaf.Torsor.toTorsorIsoOfRepresentableBy`:
  an object representing a torsor under the sheaf of points is a $`G`-torsor whose torsor of points
  is the given torsor.
* {forward}`CategoryTheory.Sheaf.Torsor.toTorsorFunctor_essImage_iff`: a torsor under the sheaf of
  points lies in the essential image of the functor of points if and only if its underlying sheaf is
  representable.

## References

* [The Stacks project, Section 21.4 (03AG)](https://stacks.math.columbia.edu/tag/03AG).
* [The Stacks project, Definition 78.9.3 (04TY)](https://stacks.math.columbia.edu/tag/04TY).
* B. Poonen, _Rational points on varieties_, Section 5.12 and Section 6.5.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe w v u

namespace CategoryTheory

namespace GrothendieckTopology

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (J : GrothendieckTopology C) [J.Subcanonical]

/-- The presheaf of groups of points of a group object of a subcanonical site is a sheaf: its
underlying presheaf of sets is representable. -/
theorem isSheaf_yonedaGrp_obj_comp_uliftFunctor (G : Grp C) :
    Presheaf.IsSheaf J (yonedaGrp.obj G ⋙ GrpCat.uliftFunctor.{w, v}) :=
  Presheaf.isSheaf_of_isSheaf_comp J _ (forget GrpCat.{max v w})
    (J.uliftYoneda.{w}.obj G.X).property

/-- The sheaf of points of a group object $`G` of a subcanonical site: the sheaf of groups
$`T \mapsto (T \longrightarrow G)`, lifted to the universe $`\max(v, w)`.

Use {forward}`uliftYonedaGrpObjEquiv` to identify its sections with morphisms into $`G`. -/
noncomputable def uliftYonedaGrp : Grp C ⥤ Sheaf J GrpCat.{max v w} :=
  ObjectProperty.lift _
    (yonedaGrp ⋙ (Functor.whiskeringRight _ _ _).obj GrpCat.uliftFunctor.{w, v})
    (isSheaf_yonedaGrp_obj_comp_uliftFunctor J)

variable {J}

/-- The group of sections of the sheaf of points of {lean}`G` over {lean}`T` is the group of
morphisms $`T \longrightarrow G`. -/
noncomputable def uliftYonedaGrpObjEquiv (G : Grp C) (T : Cᵒᵖ) :
    (J.uliftYonedaGrp.{w}.obj G).obj.obj T ≃* (unop T ⟶ G.X) :=
  MulEquiv.ulift

/-- The groups of sections of the sheaf of points of a commutative group object are commutative. -/
instance isMulCommutative_uliftYonedaGrp_obj_obj [BraidedCategory C] (G : Grp C)
    [IsCommMonObj G.X] (T : Cᵒᵖ) : IsMulCommutative ((J.uliftYonedaGrp.{w}.obj G).obj.obj T) :=
  ⟨⟨fun a b ↦ (uliftYonedaGrpObjEquiv G T).injective (by
    rw [map_mul, map_mul]
    exact mul_comm _ _)⟩⟩

/-- Restriction of sections of the sheaf of points is precomposition. -/
@[simp]
lemma uliftYonedaGrpObjEquiv_map (G : Grp C) {T T' : Cᵒᵖ} (f : T ⟶ T')
    (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T) :
    uliftYonedaGrpObjEquiv G T' ((J.uliftYonedaGrp.{w}.obj G).obj.map f g) =
      f.unop ≫ uliftYonedaGrpObjEquiv G T g :=
  (rfl)

/-- A homomorphism of group objects acts on sections of the sheaves of points by
postcomposition. -/
@[simp]
lemma uliftYonedaGrpObjEquiv_map_hom_app {G H : Grp C} (φ : G ⟶ H) (T : Cᵒᵖ)
    (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T) :
    uliftYonedaGrpObjEquiv H T ((J.uliftYonedaGrp.{w}.map φ).hom.app T g) =
      uliftYonedaGrpObjEquiv G T g ≫ φ.hom.hom :=
  (rfl)

/-- The group of sections over {lean}`U` of the restriction {lean}`(J.uliftYonedaGrp.obj G).over T`
of the sheaf of points of {lean}`G` to the slice over {lean}`T` is the group of morphisms
{lean}`U.unop.left ⟶ G.X`. -/
noncomputable def uliftYonedaGrpOverObjEquiv (G : Grp C) {T : C} (U : (Over T)ᵒᵖ) :
    ((J.uliftYonedaGrp.{w}.obj G).over T).obj.obj U ≃* (U.unop.left ⟶ G.X) :=
  uliftYonedaGrpObjEquiv (J := J) G (op U.unop.left)

/-- Restriction of sections of the sheaf of points of {lean}`G` on the slice over {lean}`T` is
precomposition. It is a pre-simp lemma ({attr}`simp↓`): otherwise {tactic}`simp` first rewrites the
restriction in the slice into a restriction in {lean}`C`
({name}`Functor.sheafPushforwardContinuous_obj_obj_map`), and the result no longer matches this
lemma. -/
@[simp↓]
lemma uliftYonedaGrpOverObjEquiv_map (G : Grp C) {T : C} {U U' : (Over T)ᵒᵖ} (f : U ⟶ U')
    (g : ((J.uliftYonedaGrp.{w}.obj G).over T).obj.obj U) :
    uliftYonedaGrpOverObjEquiv G U' (((J.uliftYonedaGrp.{w}.obj G).over T).obj.map f g) =
      f.unop.left ≫ uliftYonedaGrpOverObjEquiv G U g :=
  (rfl)

/-- The underlying presheaf of sets of the sheaf of points of {lean}`G` is represented by {lean}`G`.
-/
noncomputable def uliftYonedaGrpObjRepresentableBy (G : Grp C) :
    ((J.uliftYonedaGrp.{w}.obj G).obj ⋙ forget GrpCat).RepresentableBy G.X where
  homEquiv {T} := (uliftYonedaGrpObjEquiv (J := J) G (op T)).symm.toEquiv
  homEquiv_comp _ _ := (rfl)

/-- The representation {name}`uliftYonedaGrpObjRepresentableBy` sends a morphism
$`T \longrightarrow G` to the corresponding section of the sheaf of points. -/
lemma uliftYonedaGrpObjRepresentableBy_homEquiv (G : Grp C) {T : C} (g : T ⟶ G.X) :
    (uliftYonedaGrpObjRepresentableBy.{w} (J := J) G).homEquiv g =
      (uliftYonedaGrpObjEquiv.{w} (J := J) G (op T)).symm g :=
  (rfl)

variable (J) in
/-- The sheaf of points of an object {lean}`X` with an action of a group object {lean}`G`, with the
action of the sheaf of points of {lean}`G`: a point $`g : T \longrightarrow G` acts on a point
$`x : T \longrightarrow X` by $`g \cdot x`. Its contracted products with torsors under the sheaf of
points of {lean}`G` twist {lean}`X` by these torsors.

Use {forward}`uliftYonedaMulActionSheafSectionEquiv` to identify its sections with morphisms into
{lean}`X`, {forward}`uliftYonedaMulActionSheafSectionEquiv_map` and
{forward}`uliftYonedaMulActionSheafSectionEquiv_smul` for restriction and the action, and
{forward}`uliftYonedaMulActionSheafRepresentableBy` for its representation by {lean}`X`. -/
noncomputable def uliftYonedaMulActionSheaf (G : Grp C) (X : C) [ModObj G.X X] :
    Sheaf.MulActionSheaf (J.uliftYonedaGrp.{w}.obj G) where
  sheaf := J.uliftYoneda.{w}.obj X
  mulAction T :=
    { smul g x := ULift.up (uliftYonedaGrpObjEquiv G T g • (ULift.down (α := unop T ⟶ X) x))
      one_smul x := congrArg ULift.up (one_smul _ (ULift.down (α := unop T ⟶ X) x))
      mul_smul g g' x := congrArg ULift.up (mul_smul (uliftYonedaGrpObjEquiv G T g)
        (uliftYonedaGrpObjEquiv G T g') (ULift.down (α := unop T ⟶ X) x)) }
  map_smul T _ f _ x :=
    congrArg ULift.up (ModObj.comp_smul f.unop _ (ULift.down (α := unop T ⟶ X) x))

section uliftYonedaMulActionSheaf

variable (G : Grp C) (X : C) [ModObj G.X X]

/-- The sections over {lean}`T` of the sheaf of points of {lean}`X` are the morphisms
$`T \longrightarrow X`. -/
noncomputable def uliftYonedaMulActionSheafSectionEquiv (T : Cᵒᵖ) :
    (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.obj T ≃ (unop T ⟶ X) :=
  Equiv.ulift

/-- Restriction of sections of the sheaf of points of {lean}`X` is precomposition. -/
@[simp]
lemma uliftYonedaMulActionSheafSectionEquiv_map {T T' : Cᵒᵖ} (f : T ⟶ T')
    (x : (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.obj T) :
    uliftYonedaMulActionSheafSectionEquiv G X T'
        ((J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.map f x) =
      f.unop ≫ uliftYonedaMulActionSheafSectionEquiv G X T x :=
  (rfl)

/-- A point $`g : T \longrightarrow G` acts on a point $`x : T \longrightarrow X` of the sheaf of
points of {lean}`X` by the action of {lean}`G` on {lean}`X`. -/
@[simp]
lemma uliftYonedaMulActionSheafSectionEquiv_smul {T : Cᵒᵖ}
    (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T)
    (x : (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.obj T) :
    uliftYonedaMulActionSheafSectionEquiv G X T (g • x) =
      uliftYonedaGrpObjEquiv G T g • uliftYonedaMulActionSheafSectionEquiv G X T x :=
  (rfl)

/-- The underlying sheaf of sets of the sheaf of points of {lean}`X` is represented by {lean}`X`. -/
noncomputable def uliftYonedaMulActionSheafRepresentableBy :
    (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.RepresentableBy X where
  homEquiv {T} := (uliftYonedaMulActionSheafSectionEquiv G X (op T)).symm
  homEquiv_comp _ _ := (rfl)

/-- The representation {name}`uliftYonedaMulActionSheafRepresentableBy` sends a morphism
$`T \longrightarrow X` to the corresponding section. -/
lemma uliftYonedaMulActionSheafRepresentableBy_homEquiv {T : C} (x : T ⟶ X) :
    (uliftYonedaMulActionSheafRepresentableBy.{w} (J := J) G X).homEquiv x =
      (uliftYonedaMulActionSheafSectionEquiv G X (op T)).symm x :=
  (rfl)

end uliftYonedaMulActionSheaf

/-- For the trivial group object, a terminal object of {lean}`C`, every torsor under its sheaf of
points is trivial: the torsor classes form a point. -/
lemma subsingleton_nonabelianH1_of_isTerminal {G : Grp C} (hG : Limits.IsTerminal G.X) :
    Subsingleton (Sheaf.NonabelianH1 (J.uliftYonedaGrp.{w}.obj G)) :=
  have (T : Cᵒᵖ) : Subsingleton ((J.uliftYonedaGrp.{w}.obj G).obj.obj T) :=
    ⟨fun _ _ ↦ (uliftYonedaGrpObjEquiv G T).injective (hG.hom_ext _ _)⟩
  inferInstance

variable (J) in
/-- An object {lean}`X` of {lean}`C` with an action of a group object {lean}`G` is a
{lean}`G`-torsor for the topology {lean}`J` if the morphism $`(g, x) \mapsto (g \cdot x, x)` from
$`G \otimes X` to $`X \otimes X` is an isomorphism and {lean}`X` has sections locally for {lean}`J`
(Stacks, Definition 78.9.3 (04TY)). -/
structure IsTorsor (G : Grp C) (X : C) [ModObj G.X X] : Prop where
  /-- The action is simply transitive on points with values in every object. -/
  isIso_leftSMul : IsIso (ModObj.leftSMul G.X X)
  /-- The objects over which {lean}`X` has a point cover the site. -/
  coversTop : J.CoversTop fun T : {T : C // Nonempty (T ⟶ X)} ↦ T.val

namespace IsTorsor

variable {G : Grp C} {X Y : C} [ModObj G.X X] [ModObj G.X Y]

omit [J.Subcanonical] in
/-- On a torsor, any point is carried to any other point by a unique point of {lean}`G`. -/
lemma existsUnique_smul_eq (h : J.IsTorsor G X) {T : C} (x y : T ⟶ X) :
    ∃! g : T ⟶ G.X, g • x = y :=
  (ModObj.isIso_leftSMul_iff (M := G.X) (X := X)).1 h.isIso_leftSMul T x y

/-- The functor of points of a torsor {lean}`X` under {lean}`G`, a torsor under the sheaf of points
of {lean}`G`: the sections over $`T` are the morphisms $`T \longrightarrow X`, on which
$`T \longrightarrow G` acts through the action of {lean}`G` on {lean}`X`.

Use {forward}`toTorsorSectionEquiv` to identify its sections with morphisms into {lean}`X`, and
{forward}`toTorsorSectionEquiv_map` and {forward}`toTorsorSectionEquiv_smul` (or
{forward}`toTorsorSectionEquiv_symm_map` and {forward}`toTorsorSectionEquiv_symm_smul`) for
restriction and the action. -/
noncomputable def toTorsor (h : J.IsTorsor G X) :
    Sheaf.Torsor (J.uliftYonedaGrp.{w}.obj G) where
  sheaf := J.uliftYoneda.{w}.obj X
  mulAction := (J.uliftYonedaMulActionSheaf.{w} G X).mulAction
  map_smul := (J.uliftYonedaMulActionSheaf.{w} G X).map_smul
  coversTop Z := J.superset_covering (by
    rintro T a ⟨⟨T', ⟨x⟩⟩, ⟨b⟩⟩
    exact ⟨⟨T', ⟨ULift.up x⟩⟩, ⟨b⟩⟩) (h.coversTop Z)
  bijective T := by
    refine ⟨fun ⟨g, x⟩ ⟨g', x'⟩ hgx ↦ ?_, fun ⟨y, x⟩ ↦ ?_⟩
    · obtain ⟨hg, rfl⟩ := Prod.ext_iff.1 hgx
      refine Prod.ext ((uliftYonedaGrpObjEquiv G T).injective ?_) rfl
      exact (h.existsUnique_smul_eq x.down _).unique rfl (congrArg ULift.down hg).symm
    · obtain ⟨g, hg, -⟩ := h.existsUnique_smul_eq x.down y.down
      exact ⟨((uliftYonedaGrpObjEquiv G T).symm g, x), Prod.ext (congrArg ULift.up
        (by rwa [MulEquiv.apply_symm_apply])) rfl⟩

variable (h : J.IsTorsor G X)

/-- The underlying sheaf of the torsor of points of {lean}`X` is the sheaf represented by {lean}`X`.
-/
lemma toTorsor_sheaf : h.toTorsor.sheaf = J.uliftYoneda.{w}.obj X :=
  (rfl)

/-- The sections over {lean}`T` of the torsor of points of {lean}`X` are the morphisms
$`T \longrightarrow X`. -/
noncomputable def toTorsorSectionEquiv (T : Cᵒᵖ) :
    (toTorsor.{w} h).sheaf.obj.obj T ≃ (unop T ⟶ X) :=
  uliftYonedaMulActionSheafSectionEquiv G X T

/-- Restriction of sections of the torsor of points is precomposition. -/
@[simp]
lemma toTorsorSectionEquiv_map {T T' : Cᵒᵖ} (f : T ⟶ T') (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h.toTorsorSectionEquiv T' ((toTorsor.{w} h).sheaf.obj.map f x) =
      f.unop ≫ h.toTorsorSectionEquiv T x :=
  uliftYonedaMulActionSheafSectionEquiv_map G X f x

/-- A point $`g : T \longrightarrow G` acts on a point $`x : T \longrightarrow X` by the action of
{lean}`G` on {lean}`X`. -/
@[simp]
lemma toTorsorSectionEquiv_smul {T : Cᵒᵖ} (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T)
    (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h.toTorsorSectionEquiv T (g • x) = uliftYonedaGrpObjEquiv G T g • h.toTorsorSectionEquiv T x :=
  uliftYonedaMulActionSheafSectionEquiv_smul G X g x

/-- The section of the torsor of points given by $`f \gg x` is the restriction along {lean}`f` of
the section given by {lean}`x`. -/
@[simp]
lemma toTorsorSectionEquiv_symm_map {T T' : Cᵒᵖ} (f : T ⟶ T') (x : unop T ⟶ X) :
    (toTorsor.{w} h).sheaf.obj.map f ((h.toTorsorSectionEquiv T).symm x) =
      (h.toTorsorSectionEquiv T').symm (f.unop ≫ x) :=
  (h.toTorsorSectionEquiv T').injective (by
    rw [toTorsorSectionEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- The section of the torsor of points given by $`g \cdot x`, for points $`g : T \longrightarrow G`
and $`x : T \longrightarrow X`, is the action of the section of the sheaf of points of {lean}`G`
given by {lean}`g` on the section given by {lean}`x`. -/
@[simp]
lemma toTorsorSectionEquiv_symm_smul {T : Cᵒᵖ} (g : unop T ⟶ G.X) (x : unop T ⟶ X) :
    (toTorsorSectionEquiv.{w} h T).symm (g • x) =
      (uliftYonedaGrpObjEquiv (J := J) G T).symm g • (h.toTorsorSectionEquiv T).symm x :=
  (h.toTorsorSectionEquiv T).injective (by
    rw [toTorsorSectionEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      MulEquiv.apply_symm_apply])

/-- The sections over {lean}`T` of the torsor of points of {lean}`X` are those of the sheaf of
points of {lean}`X` with its action; on morphisms into {lean}`X` this is the identity. It commutes
with restriction ({forward}`toTorsorMulActionSheafSectionEquiv_map`) and with the action
({forward}`toTorsorMulActionSheafSectionEquiv_smul`). -/
noncomputable def toTorsorMulActionSheafSectionEquiv (T : Cᵒᵖ) :
    (toTorsor.{w} h).sheaf.obj.obj T ≃ (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.obj T :=
  (h.toTorsorSectionEquiv T).trans (uliftYonedaMulActionSheafSectionEquiv G X T).symm

/-- The identification {name}`toTorsorMulActionSheafSectionEquiv` sends the section of the torsor of
points given by a morphism $`x : T \longrightarrow X` to the section of the sheaf of points given by
{lean}`x`. -/
@[simp]
lemma toTorsorMulActionSheafSectionEquiv_toTorsorSectionEquiv_symm {T : Cᵒᵖ} (x : unop T ⟶ X) :
    h.toTorsorMulActionSheafSectionEquiv T ((h.toTorsorSectionEquiv T).symm x) =
      (uliftYonedaMulActionSheafSectionEquiv G X T).symm x := by
  rw [toTorsorMulActionSheafSectionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The identification {name}`toTorsorMulActionSheafSectionEquiv` commutes with restriction. -/
@[simp]
lemma toTorsorMulActionSheafSectionEquiv_map {T T' : Cᵒᵖ} (f : T ⟶ T')
    (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h.toTorsorMulActionSheafSectionEquiv T' ((toTorsor.{w} h).sheaf.obj.map f x) =
      (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.map f
        (h.toTorsorMulActionSheafSectionEquiv T x) := by
  apply (uliftYonedaMulActionSheafSectionEquiv G X T').injective
  simp only [toTorsorMulActionSheafSectionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    uliftYonedaMulActionSheafSectionEquiv_map, toTorsorSectionEquiv_map]

/-- The identification {name}`toTorsorMulActionSheafSectionEquiv` commutes with the action of the
sheaf of points of {lean}`G`. -/
@[simp]
lemma toTorsorMulActionSheafSectionEquiv_smul {T : Cᵒᵖ}
    (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T) (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h.toTorsorMulActionSheafSectionEquiv T (g • x) =
      g • h.toTorsorMulActionSheafSectionEquiv T x := by
  apply (uliftYonedaMulActionSheafSectionEquiv G X T).injective
  simp only [toTorsorMulActionSheafSectionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    uliftYonedaMulActionSheafSectionEquiv_smul, toTorsorSectionEquiv_smul]

variable (h' : J.IsTorsor G Y)

/-- Morphisms between the torsors of points of two torsors {lean}`X` and {lean}`Y` under {lean}`G`
are the {lean}`G`-equivariant morphisms $`X \longrightarrow Y`. -/
noncomputable def toTorsorHomEquiv :
    (toTorsor.{w} h ⟶ h'.toTorsor) ≃ {f : X ⟶ Y // IsModHom G.X f} where
  toFun F := ⟨J.fullyFaithfulUliftYoneda.preimage F.hom, (TauCeti.isModHom_iff_map_smul _).2
    fun T g x ↦ (down_hom_app_up_eq_comp_preimage F.hom (g • x)).symm.trans <|
      (congrArg ULift.down
        (F.map_smul (op T) ((uliftYonedaGrpObjEquiv G (op T)).symm g) (ULift.up x))).trans
          (congrArg (g • ·) (down_hom_app_up_eq_comp_preimage F.hom x))⟩
  invFun f :=
    haveI := f.property
    ⟨J.uliftYoneda.map f.val, fun T g x ↦ congrArg ULift.up (IsModHom.map_smul f.val _ x.down)⟩
  left_inv F := by
    ext1
    exact J.fullyFaithfulUliftYoneda.map_preimage F.hom
  right_inv f := Subtype.ext (J.fullyFaithfulUliftYoneda.{w}.preimage_map f.val)

/-- The morphism of torsors of points coming from an equivariant morphism {lean}`f` acts on sections
by composition with {lean}`f`. -/
@[simp]
lemma toTorsorSectionEquiv_toTorsorHomEquiv_symm_apply (f : {f : X ⟶ Y // IsModHom G.X f})
    {T : Cᵒᵖ} (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h'.toTorsorSectionEquiv T (((toTorsorHomEquiv.{w} h h').symm f).hom.hom.app T x) =
      h.toTorsorSectionEquiv T x ≫ f.val :=
  (rfl)

/-- A morphism {lean}`F` of torsors of points acts on sections by composition with the equivariant
morphism {lean}`toTorsorHomEquiv h h' F` it comes from. -/
lemma toTorsorSectionEquiv_hom_app (F : toTorsor.{w} h ⟶ h'.toTorsor) {T : Cᵒᵖ}
    (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h'.toTorsorSectionEquiv T (F.hom.hom.app T x) =
      h.toTorsorSectionEquiv T x ≫ (toTorsorHomEquiv h h' F).val :=
  down_hom_app_up_eq_comp_preimage F.hom (h.toTorsorSectionEquiv T x)

/-- A {lean}`G`-equivariant morphism of torsors under {lean}`G` is an isomorphism. -/
lemma isIso_of_isModHom (h : J.IsTorsor G X) (h' : J.IsTorsor G Y) (f : X ⟶ Y)
    [IsModHom G.X f] : IsIso f := by
  have : IsIso (J.uliftYoneda.{0}.map f) :=
    Sheaf.Torsor.isIso_hom ((toTorsorHomEquiv.{0} h h').symm ⟨f, ‹_›⟩)
  exact isIso_of_fully_faithful J.uliftYoneda.{0} f

/-- Two torsors under {lean}`G` have the same class if and only if there is a {lean}`G`-equivariant
morphism between them, which is then an isomorphism by {name}`isIso_of_isModHom`. -/
lemma mk_toTorsor_eq_mk_toTorsor_iff :
    Sheaf.NonabelianH1.mk (toTorsor.{w} h) = Sheaf.NonabelianH1.mk h'.toTorsor ↔
      ∃ f : X ⟶ Y, IsModHom G.X f := by
  rw [Sheaf.NonabelianH1.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨_, (toTorsorHomEquiv h h' e.hom).property⟩,
    fun ⟨f, hf⟩ ↦ ⟨asIso ((toTorsorHomEquiv h h').symm ⟨f, hf⟩)⟩⟩

/-- A torsor under {lean}`G` has the trivial class if and only if it has a global section
(Stacks, Lemma 21.4.2 (03AI)). -/
lemma mk_toTorsor_eq_one_iff :
    Sheaf.NonabelianH1.mk (toTorsor.{w} h) = 1 ↔ Nonempty (𝟙_ C ⟶ X) :=
  (Sheaf.NonabelianH1.mk_eq_one_iff _).trans
    (J.nonempty_sections_uliftYoneda_obj_iff isTerminalTensorUnit)

section Functoriality

variable {H : Grp C} {Y : C} [ModObj H.X Y]
  [HasWeakSheafify J (Type (max v w))] [J.WEqualsLocallyBijective (Type (max v w))]

/-- Let $`\varphi : G \longrightarrow H` be a homomorphism of group objects, {lean}`X` a torsor
under {lean}`G` and {lean}`Y` a torsor under {lean}`H`. The map induced by {lean}`φ` on torsor
classes sends the class of {lean}`X` to the class of {lean}`Y` if and only if there is a
{lean}`φ`-equivariant morphism $`X \longrightarrow Y`, that is, the class of the contracted product
$`X \times^G H` is that of {lean}`Y` exactly when {lean}`Y` receives such a morphism. -/
lemma map_mk_toTorsor_eq_mk_toTorsor_iff (φ : G ⟶ H) (hY : J.IsTorsor H Y) :
    Sheaf.NonabelianH1.map (J.uliftYonedaGrp.{w}.map φ) (Sheaf.NonabelianH1.mk (toTorsor.{w} h)) =
        Sheaf.NonabelianH1.mk (toTorsor.{w} hY) ↔
      ∃ f : X ⟶ Y, ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X),
        (g • x) ≫ f = (g ≫ φ.hom.hom) • (x ≫ f) := by
  rw [Sheaf.NonabelianH1.map_mk_eq_mk_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨J.fullyFaithfulUliftYoneda.preimage u, fun T g x ↦ ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨J.uliftYoneda.map f, fun T g x ↦ congrArg ULift.up (hf _ _ _)⟩⟩
  exact (down_hom_app_up_eq_comp_preimage u (g • x)).symm.trans <| (congrArg ULift.down
    (hu (op T) ((uliftYonedaGrpObjEquiv G (op T)).symm g) (ULift.up x))).trans
      (congrArg ((g ≫ φ.hom.hom) • ·) (down_hom_app_up_eq_comp_preimage u x))

/-- A {lean}`φ`-equivariant morphism from a torsor {lean}`X` under {lean}`G` to a torsor {lean}`Y`
under {lean}`H` identifies the image of the class of {lean}`X` under the map induced by {lean}`φ`
with the class of {lean}`Y`. -/
lemma map_mk_toTorsor_eq_mk_toTorsor (φ : G ⟶ H) (hY : J.IsTorsor H Y) (f : X ⟶ Y)
    (hf : ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X), (g • x) ≫ f = (g ≫ φ.hom.hom) • (x ≫ f)) :
    Sheaf.NonabelianH1.map (J.uliftYonedaGrp.{w}.map φ) (Sheaf.NonabelianH1.mk (toTorsor.{w} h)) =
      Sheaf.NonabelianH1.mk (toTorsor.{w} hY) :=
  (map_mk_toTorsor_eq_mk_toTorsor_iff h φ hY).2 ⟨f, hf⟩

end Functoriality

end IsTorsor

section Self

attribute [local instance] ModObj.regular

omit [J.Subcanonical] in
variable (J) in
/-- A group object is a torsor under itself, acting by left multiplication. -/
lemma isTorsor_self (G : Grp C) : J.IsTorsor G G.X where
  isIso_leftSMul := (ModObj.isIso_leftSMul_iff (M := G.X) (X := G.X)).2 fun T x y ↦
    ⟨y * x⁻¹, by simp,
      fun g hg ↦ eq_mul_inv_of_mul_eq (by simpa [Hom.smul_def, ← Hom.mul_def] using hg)⟩
  coversTop Z :=
    J.superset_covering (fun T _ _ ↦ ⟨⟨T, ⟨toUnit T ≫ η⟩⟩, ⟨𝟙 T⟩⟩) (J.top_mem Z)

/-- The class of a group object acting on itself is the base point of the torsor classes. -/
@[simp]
lemma mk_toTorsor_isTorsor_self (G : Grp C) :
    Sheaf.NonabelianH1.mk (IsTorsor.toTorsor.{w} (J.isTorsor_self G)) = 1 :=
  (IsTorsor.mk_toTorsor_eq_one_iff _).2 ⟨η⟩

omit [J.Subcanonical] in
/-- A torsor {lean}`X` under {lean}`G` is isomorphic to {lean}`G` acting on itself by a
{lean}`G`-equivariant isomorphism if and only if {lean}`X` has a global section $`x`; the
isomorphism is then the orbit morphism $`g \mapsto g \cdot x`. This holds for every topology
{lean}`J`. -/
lemma IsTorsor.exists_iso_isModHom_iff {G : Grp C} {X : C} [ModObj G.X X]
    (h : J.IsTorsor G X) :
    (∃ e : G.X ≅ X, IsModHom G.X e.hom) ↔ Nonempty (𝟙_ C ⟶ X) := by
  refine ⟨fun ⟨e, _⟩ ↦ ⟨η ≫ e.hom⟩, fun ⟨x⟩ ↦ ?_⟩
  have : IsIso (TauCeti.orbitMap G.X x) := by
    rw [isIso_iff_yoneda_map_bijective]
    refine fun T ↦ ⟨fun g g' hg ↦ ?_, fun y ↦ ?_⟩
    · simp only [TauCeti.comp_orbitMap] at hg
      exact (h.existsUnique_smul_eq (toUnit T ≫ x) _).unique hg rfl
    · obtain ⟨g, hg, -⟩ := h.existsUnique_smul_eq (toUnit T ≫ x) y
      exact ⟨g, by simpa using hg⟩
  exact ⟨asIso (TauCeti.orbitMap G.X x), ⟨TauCeti.mul_orbitMap G.X x⟩⟩

end Self

section TorsorFunctor

variable (J) in
/-- The {lean}`G`-module objects of {lean}`C` which are {lean}`G`-torsors for the topology
{lean}`J`. The full subcategory of these, with the {lean}`G`-equivariant morphisms, is the category
of {lean}`G`-torsors of {lean}`C`. -/
abbrev torsorProperty (G : Grp C) : ObjectProperty (Mod C G.X) :=
  fun X ↦ J.IsTorsor G X.X

variable (J) in
/-- The functor of points from the category of {lean}`G`-torsors of {lean}`C` to the category of
torsors under the sheaf of points of {lean}`G`, sending a torsor to its torsor of points
{name}`IsTorsor.toTorsor` and an equivariant morphism to the morphism
{name}`IsTorsor.toTorsorHomEquiv` assigns to it. It is fully faithful
({forward}`fullyFaithfulToTorsorFunctor`). -/
-- The body is exposed so that `toTorsorFunctor_map` can be stated: its right-hand side is a
-- morphism between torsors of points, which must be seen to be the images of `X` and `Y`. The
-- functor laws are tactic proofs, which can still use the hidden body of `toTorsorHomEquiv`.
@[expose] noncomputable def toTorsorFunctor (G : Grp C) :
    (J.torsorProperty G).FullSubcategory ⥤ Sheaf.Torsor (J.uliftYonedaGrp.{w}.obj G) where
  obj X := IsTorsor.toTorsor X.property
  map f := (IsTorsor.toTorsorHomEquiv _ _).symm ⟨f.hom.hom, inferInstance⟩
  map_id _ := by exact Sheaf.Torsor.hom_ext (J.uliftYoneda.map_id _)
  map_comp _ _ := by exact Sheaf.Torsor.hom_ext (J.uliftYoneda.map_comp _ _)

/-- The functor of points sends a torsor to its torsor of points {name}`IsTorsor.toTorsor`. -/
@[simp]
lemma toTorsorFunctor_obj (G : Grp C) (X : (J.torsorProperty G).FullSubcategory) :
    (J.toTorsorFunctor.{w} G).obj X = IsTorsor.toTorsor X.property :=
  (rfl)

/-- The functor of points sends an equivariant morphism to the morphism of torsors of points
{name}`IsTorsor.toTorsorHomEquiv` assigns to it. -/
@[simp]
lemma toTorsorFunctor_map (G : Grp C) {X Y : (J.torsorProperty G).FullSubcategory} (f : X ⟶ Y) :
    (J.toTorsorFunctor.{w} G).map f =
      (IsTorsor.toTorsorHomEquiv X.property Y.property).symm ⟨f.hom.hom, inferInstance⟩ :=
  (rfl)

/-- The functor of points from {lean}`G`-torsors of {lean}`C` to torsors under the sheaf of points
of {lean}`G` is fully faithful: morphisms of torsors of points are the {lean}`G`-equivariant
morphisms ({name}`IsTorsor.toTorsorHomEquiv`). -/
noncomputable def fullyFaithfulToTorsorFunctor (G : Grp C) :
    (J.toTorsorFunctor.{w} G).FullyFaithful where
  preimage {X Y} f :=
    haveI := ((IsTorsor.toTorsorHomEquiv X.property Y.property) f).property
    ObjectProperty.homMk ⟨((IsTorsor.toTorsorHomEquiv X.property Y.property) f).val⟩
  map_preimage {X Y} f := (IsTorsor.toTorsorHomEquiv X.property Y.property).symm_apply_apply f
  preimage_map {X Y} f := by
    ext
    exact congrArg Subtype.val
      ((IsTorsor.toTorsorHomEquiv X.property Y.property).apply_symm_apply ⟨f.hom.hom, _⟩)

instance (G : Grp C) : (J.toTorsorFunctor.{w} G).Full :=
  (fullyFaithfulToTorsorFunctor G).full

instance (G : Grp C) : (J.toTorsorFunctor.{w} G).Faithful :=
  (fullyFaithfulToTorsorFunctor G).faithful

end TorsorFunctor

end GrothendieckTopology

namespace Sheaf.Torsor

open GrothendieckTopology

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {J : GrothendieckTopology C} [J.Subcanonical] {G : Grp C}
  (P : Torsor (J.uliftYonedaGrp.{w}.obj G)) {X : C} (e : P.sheaf.obj.RepresentableBy X)

/-- The action of {lean}`G` on an object {lean}`X` representing a torsor {lean}`P` under the sheaf
of points of {lean}`G`: the action morphism $`G \otimes X \longrightarrow X` corresponds to the
section $`\operatorname{fst} \cdot \operatorname{snd}` of {lean}`P` over $`G \otimes X`. The
representation {lean}`e` is then equivariant ({forward}`homEquiv_smul_modObjOfRepresentableBy`). -/
@[instance_reducible]
noncomputable def modObjOfRepresentableBy : ModObj G.X X :=
  letI (T : C) : MulAction (T ⟶ G.X) (P.sheaf.obj.obj (op T)) :=
    MulAction.compHom _ (uliftYonedaGrpObjEquiv (J := J) G (op T)).symm.toMonoidHom
  TauCeti.ModObj.ofRepresentableBy G.X (fun _ _ f _ x ↦ P.map_smul f.op _ x) e

/-- For the action {name}`modObjOfRepresentableBy`, the representation {lean}`e` sends $`g \cdot x`
to the action on {lean}`e.homEquiv x` of the section of the sheaf of points corresponding to
{lean}`g`. -/
lemma homEquiv_smul_modObjOfRepresentableBy {T : C} (g : T ⟶ G.X) (x : T ⟶ X) :
    letI := P.modObjOfRepresentableBy e
    e.homEquiv (g • x) = (uliftYonedaGrpObjEquiv (J := J) G (op T)).symm g • e.homEquiv x :=
  letI (T : C) : MulAction (T ⟶ G.X) (P.sheaf.obj.obj (op T)) :=
    MulAction.compHom _ (uliftYonedaGrpObjEquiv (J := J) G (op T)).symm.toMonoidHom
  TauCeti.ModObj.homEquiv_smul_ofRepresentableBy (fun _ _ f _ x ↦ P.map_smul f.op _ x) e g x

/-- An object {lean}`X` representing a torsor {lean}`P` under the sheaf of points of {lean}`G` is a
{lean}`G`-torsor for the action {name}`modObjOfRepresentableBy`. -/
lemma isTorsor_of_representableBy :
    letI := P.modObjOfRepresentableBy e
    J.IsTorsor G X := by
  let := P.modObjOfRepresentableBy e
  refine ⟨(ModObj.isIso_leftSMul_iff (M := G.X) (X := X)).2 fun Z x y ↦ ?_, fun Z ↦ ?_⟩
  · obtain ⟨⟨g, x'⟩, hg⟩ := (P.bijective (op Z)).2 (e.homEquiv y, e.homEquiv x)
    obtain ⟨hg, rfl⟩ := Prod.ext_iff.1 hg
    refine ⟨uliftYonedaGrpObjEquiv G (op Z) g, e.homEquiv.injective ?_, fun m hm ↦ ?_⟩
    · rw [P.homEquiv_smul_modObjOfRepresentableBy e, MulEquiv.symm_apply_apply]
      exact hg
    · rw [← MulEquiv.symm_apply_eq]
      refine P.smul_left_injective (e.homEquiv x) ?_
      dsimp only
      rw [← P.homEquiv_smul_modObjOfRepresentableBy e, hm]
      exact hg.symm
  · exact J.superset_covering (by
      rintro T a ⟨⟨T', ⟨x⟩⟩, ⟨b⟩⟩
      exact ⟨⟨T', ⟨e.homEquiv.symm x⟩⟩, ⟨b⟩⟩) (P.coversTop Z)

/-- A torsor {lean}`P` under the sheaf of points of {lean}`G` whose underlying sheaf is represented
by {lean}`X` is isomorphic to the torsor of points of {lean}`X`, for the action
{name}`modObjOfRepresentableBy`. -/
noncomputable def toTorsorIsoOfRepresentableBy :
    letI := P.modObjOfRepresentableBy e
    (P.isTorsor_of_representableBy e).toTorsor ≅ P :=
  letI := P.modObjOfRepresentableBy e
  asIso (C := Torsor (J.uliftYonedaGrp.{w}.obj G))
    (X := (P.isTorsor_of_representableBy e).toTorsor) (Y := P)
    { hom := ObjectProperty.homMk (Functor.RepresentableBy.equivUliftYonedaIso _ _ e).hom
      map_smul _ _ x := P.homEquiv_smul_modObjOfRepresentableBy e _ x.down }

/-- The isomorphism {name}`toTorsorIsoOfRepresentableBy` sends a point $`x : T \longrightarrow X` of
the torsor of points of {lean}`X` to its image under {lean}`e.homEquiv`, a section of {lean}`P`. -/
lemma toTorsorIsoOfRepresentableBy_hom_app (T : Cᵒᵖ) :
    letI := P.modObjOfRepresentableBy e
    ∀ x : (P.isTorsor_of_representableBy e).toTorsor.sheaf.obj.obj T,
      (P.toTorsorIsoOfRepresentableBy e).hom.hom.hom.app T x =
        e.homEquiv ((P.isTorsor_of_representableBy e).toTorsorSectionEquiv T x) :=
  fun _ ↦ (rfl)

/-- A torsor under the sheaf of points of {lean}`G` lies in the essential image of the functor of
points {name}`toTorsorFunctor` if and only if its underlying sheaf of sets is representable. -/
lemma toTorsorFunctor_essImage_iff :
    (J.toTorsorFunctor.{w} G).essImage P ↔ P.sheaf.obj.IsRepresentable := by
  refine ⟨fun ⟨Y, ⟨i⟩⟩ ↦ ?_, fun ⟨X, ⟨e⟩⟩ ↦ ?_⟩
  · -- The underlying sheaf of the torsor of points of `Y` is the sheaf represented by `Y`.
    have : IsIso i.hom.hom := inferInstance
    exact ((Functor.RepresentableBy.equivUliftYonedaIso _ _).symm
      ((sheafToPresheaf J _).mapIso (asIso i.hom.hom))).isRepresentable
  · let := P.modObjOfRepresentableBy e
    exact ⟨⟨Mod.mk (A := G.X) X, P.isTorsor_of_representableBy e⟩,
      ⟨P.toTorsorIsoOfRepresentableBy e⟩⟩

end Sheaf.Torsor

end CategoryTheory
