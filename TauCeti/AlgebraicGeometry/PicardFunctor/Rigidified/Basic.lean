/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import Mathlib.Algebra.Category.Grp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The rigidified Picard functor

Let $`f : X \longrightarrow S` be a morphism of schemes with a section $`x_0 : S \longrightarrow X`.
For a scheme $`T` over $`S`, the base change $`X_T = T \times_S X` of $`X` has the section
$`{x_0}_T : T \longrightarrow X_T` induced by $`x_0`. The _rigidified Picard functor_ of $`(X, x_0)`
sends $`T` to the set of isomorphism classes of line bundles on $`X_T` rigidified along $`{x_0}_T`:
line bundles $`L` on $`X_T` together with a trivialization $`{x_0}_T^* L \cong \mathcal{O}_T`, up to
isomorphisms of line bundles respecting the trivializations. These classes form a commutative group
under tensor product ({module}`TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct`), and
a morphism $`T' \longrightarrow T` over $`S` acts by the group homomorphism of pullback along the
induced morphism $`X_{T'} \longrightarrow X_T`.

The rigidification is how the section $`x_0` enters the construction of the Picard scheme: when
$`f_* \mathcal{O}_X = \mathcal{O}_S` holds universally, a rigidified line bundle has no
automorphisms other than the identity, and for every section the rigidified functor is the relative
Picard presheaf $`T \mapsto \operatorname{Pic}(X_T) / \operatorname{Pic}(T)`. The first statement is
the rigidity theorem
{name (scope := "TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms")}`TauCeti.AlgebraicGeometry.RigidifiedLineBundle.autSubgroup_eq_bot_iff`
of the separate module
{module -checked}`TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms`, which this file
does not import; it identifies the automorphisms of a rigidified line bundle with the kernel of the
pullback of global units along the section. The second statement is
{name (scope := "TauCeti.AlgebraicGeometry.PicardFunctor.Relative")}`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorIso`
of the module {module -checked}`TauCeti.AlgebraicGeometry.PicardFunctor.Relative`; this file
constructs the functor and its pullback along morphisms of pointed schemes.

The functor is contravariant in the pointed scheme: a morphism $`h : X \longrightarrow Y` over $`S`
carrying a section $`x_0` of $`X` to a section $`y_0` of $`Y` induces pullback of rigidified line
bundles along every $`h_T : X_T \longrightarrow Y_T`, a morphism of presheaves of commutative groups
from the rigidified Picard functor of $`(Y, y_0)` to that of $`(X, x_0)`. For a homomorphism of
abelian schemes, restricting this morphism to the identity components gives the dual homomorphism
once those are represented.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor`: the rigidified Picard functor
  $`(\operatorname{Over} S)^{\mathrm{op}} \longrightarrow \operatorname{CommGrpCat}`, with
  {forward (full := TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor_map_apply)}`rigidifiedPicardFunctor_map_apply`
  computing its action on classes and
  {forward (full := TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor_map_mk)}`rigidifiedPicardFunctor_map_mk`
  on representatives.
* {forward}`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorPullback`: pullback along a morphism of
  pointed schemes over $`S`, with
  {forward (full := TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorPullback_id)}`rigidifiedPicardFunctorPullback_id`
  and
  {forward (full := TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorPullback_comp)}`rigidifiedPicardFunctorPullback_comp`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Section 8.1.
* G. Faltings and C.-L. Chai, _Degeneration of Abelian Varieties_, Chapter I, §1.
* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section Functor

variable {S X : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- The *rigidified Picard functor* of a morphism $`f : X \longrightarrow S` with a section
{lean}`x₀`: it sends a scheme $`T` over {lean}`S` to the commutative group, under tensor product, of
isomorphism classes of line bundles on $`X_T = T \times_S X` rigidified along the base-changed
section $`{x_0}_T`, and a morphism over {lean}`S` to pullback along the induced morphism of base
changes. -/
-- Expose the object type so the functor's action can be stated directly on rigidified classes.
@[expose]
def rigidifiedPicardFunctor : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj T := CommGrpCat.of (RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop))
  map φ := CommGrpCat.ofHom <| RigidifiedLineBundleClass.pullbackHom
    (baseChangeSection_comp_pullback_map f x₀ hx₀ φ.unop)
  map_id T := by
    ext a
    simpa using RigidifiedLineBundleClass.pullback_id (by simp) (by simp) _ a
  map_comp φ ψ := by
    ext a
    simp only [CommGrpCat.hom_comp, CommGrpCat.hom_ofHom, MonoidHom.coe_comp,
      Function.comp_apply, RigidifiedLineBundleClass.pullbackHom_apply]
    refine (RigidifiedLineBundleClass.pullback_comp ?_ (by simp) _ _ _ a).symm
    rw [← Over.comp_left, ← Functor.map_comp, ← unop_comp]

/-- The value of the rigidified Picard functor at {lean}`T` is the group of classes of line bundles
on $`X_T` rigidified along the base-changed section. -/
lemma rigidifiedPicardFunctor_obj (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardFunctor f x₀ hx₀).obj T =
      CommGrpCat.of (RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :=
  rfl

/-- The rigidified Picard functor acts by pullback along the induced map of base changes. -/
@[simp]
lemma rigidifiedPicardFunctor_map_apply {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    (rigidifiedPicardFunctor f x₀ hx₀).map φ a = RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_pullback_map f x₀ hx₀ φ.unop) a :=
  RigidifiedLineBundleClass.pullbackHom_apply _ a

/-- The rigidified Picard functor acts on the class of a rigidified line bundle by pulling it
back along the induced morphism of base changes. -/
lemma rigidifiedPicardFunctor_map_mk {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (P : RigidifiedLineBundle (baseChangeSection f x₀ hx₀ T.unop)) :
    (rigidifiedPicardFunctor f x₀ hx₀).map φ (RigidifiedLineBundleClass.mk P) =
      RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_pullback_map f x₀ hx₀ φ.unop) P) := by
  rw [rigidifiedPicardFunctor_map_apply]
  exact RigidifiedLineBundleClass.pullback_mk _ P

end Functor

section Pullback

open MonoidalCategory

variable {S : Scheme.{u}} {X Y Z : Over S} {x₀ : S ⟶ X.left} {y₀ : S ⟶ Y.left}
  {z₀ : S ⟶ Z.left} (hx₀ : x₀ ≫ X.hom = 𝟙 S) (hy₀ : y₀ ≫ Y.hom = 𝟙 S) (hz₀ : z₀ ≫ Z.hom = 𝟙 S)

/-- Pullback along $`h_T` commutes with restriction of the test scheme. -/
private lemma pullback_rigidifiedPicardFunctor_map (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : RigidifiedLineBundleClass (baseChangeSection Y.hom y₀ hy₀ T.unop)) :
    RigidifiedLineBundleClass.pullbackHom
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T'.unop).trans
          (Category.id_comp _).symm)
        ((rigidifiedPicardFunctor Y.hom y₀ hy₀).map φ a) =
      (rigidifiedPicardFunctor X.hom x₀ hx₀).map φ (RigidifiedLineBundleClass.pullbackHom
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans
          (Category.id_comp _).symm) a) := by
  -- Both sides are pullback along the composite square `X_{T'} ⟶ Y_{T'} ⟶ Y_T`.
  have hcomp : ((Over.pullback X.hom).map φ.unop).left ≫ (T.unop ◁ h).left =
      (T'.unop ◁ h).left ≫ ((Over.pullback Y.hom).map φ.unop).left := by
    apply pullback.hom_ext <;> simp
  simp only [RigidifiedLineBundleClass.pullbackHom_apply, rigidifiedPicardFunctor_map_apply]
  exact (RigidifiedLineBundleClass.pullback_comp rfl rfl _ _ (by
      rw [baseChangeSection_comp_whiskerLeft_left_assoc hx₀ hy₀ h hxy,
        baseChangeSection_comp_pullback_map, Category.id_comp]) a).trans
    (RigidifiedLineBundleClass.pullback_comp hcomp
      ((Category.comp_id _).trans (Category.id_comp _).symm) _ _ _ a).symm

/-- *Pullback of rigidified Picard functors.* A morphism $`h : X \longrightarrow Y` over {lean}`S`
carrying the section {lean}`x₀` to the section {lean}`y₀` induces, on every scheme $`T` over
{lean}`S`, pullback of rigidified line bundles along $`h_T : X_T \longrightarrow Y_T`. These maps
form a morphism of presheaves of commutative groups from the rigidified Picard functor of
$`(Y, y_0)` to that of $`(X, x_0)`.

For a homomorphism of abelian schemes, pointed by their zero sections, this is the morphism of
rigidified Picard functors whose restriction to the identity components is the dual
homomorphism. -/
def rigidifiedPicardFunctorPullback (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀) :
    rigidifiedPicardFunctor Y.hom y₀ hy₀ ⟶ rigidifiedPicardFunctor X.hom x₀ hx₀ where
  app T := CommGrpCat.ofHom <| RigidifiedLineBundleClass.pullbackHom
    ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans (Category.id_comp _).symm)
  naturality T T' φ := by
    ext a
    exact pullback_rigidifiedPicardFunctor_map hx₀ hy₀ h hxy φ a

/-- The component of pullback of rigidified Picard functors at {lean}`T` is pullback of rigidified
classes along $`h_T : X_T \longrightarrow Y_T`, as a group homomorphism. -/
lemma rigidifiedPicardFunctorPullback_app (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀)
    (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy).app T =
      CommGrpCat.ofHom (RigidifiedLineBundleClass.pullbackHom
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans
          (Category.id_comp _).symm)) :=
  (rfl)

/-- On the classes over {lean}`T`, pullback of rigidified Picard functors is pullback of rigidified
classes along $`h_T : X_T \longrightarrow Y_T`. -/
@[simp]
lemma rigidifiedPicardFunctorPullback_app_apply (h : X ⟶ Y) (hxy : x₀ ≫ h.left = y₀)
    (T : (Over S)ᵒᵖ) (a : RigidifiedLineBundleClass (baseChangeSection Y.hom y₀ hy₀ T.unop)) :
    (rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy).app T a =
      RigidifiedLineBundleClass.pullback
        ((baseChangeSection_comp_whiskerLeft_left hx₀ hy₀ h hxy T.unop).trans
          (Category.id_comp _).symm) a :=
  RigidifiedLineBundleClass.pullbackHom_apply _ a

/-- Pullback along the identity is the identity of the rigidified Picard functor. -/
@[simp]
lemma rigidifiedPicardFunctorPullback_id :
    rigidifiedPicardFunctorPullback hx₀ hx₀ (𝟙 X) (Category.comp_id x₀) =
      𝟙 (rigidifiedPicardFunctor X.hom x₀ hx₀) := by
  refine NatTrans.ext (funext fun T ↦ ?_)
  rw [rigidifiedPicardFunctorPullback_app, NatTrans.id_app]
  refine CommGrpCat.hom_ext (MonoidHom.ext fun a ↦ ?_)
  rw [CommGrpCat.hom_ofHom, RigidifiedLineBundleClass.pullbackHom_apply]
  exact RigidifiedLineBundleClass.pullback_id (by simp) rfl _ a

/-- Pullback of rigidified Picard functors reverses composition of pointed morphisms. -/
@[reassoc]
lemma rigidifiedPicardFunctorPullback_comp (h : X ⟶ Y) (k : Y ⟶ Z) (hxy : x₀ ≫ h.left = y₀)
    (hyz : y₀ ≫ k.left = z₀) :
    rigidifiedPicardFunctorPullback hx₀ hz₀ (h ≫ k)
        (by rw [Over.comp_left, ← Category.assoc, hxy, hyz]) =
      rigidifiedPicardFunctorPullback hy₀ hz₀ k hyz ≫
        rigidifiedPicardFunctorPullback hx₀ hy₀ h hxy := by
  refine NatTrans.ext (funext fun T ↦ ?_)
  rw [NatTrans.comp_app, rigidifiedPicardFunctorPullback_app, rigidifiedPicardFunctorPullback_app,
    rigidifiedPicardFunctorPullback_app]
  -- `ofHom f ≫ ofHom g` is `ofHom (g.comp f)` by definition; the middle object is the value of
  -- the functor, which unfolds to the class group only at default transparency.
  exact congrArg CommGrpCat.ofHom
    (RigidifiedLineBundleClass.pullbackHom_comp (by simp) (Category.id_comp _) _ _ _).symm

end Pullback

end

end AlgebraicGeometry

end TauCeti
