/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Enriched.Basic
public import TauCeti.CategoryTheory.Sites.Descent.PresheafHomMap
public import TauCeti.CategoryTheory.Sites.Over.SheafifySections
import scripts.DocRoles

set_option doc.verso true

/-!
# The fibres of the Hom-sheafification of a pseudofunctor

Let $`F`, from {name}`CategoryTheory.LocallyDiscrete` $`C^{\mathrm{op}}` to
{name}`CategoryTheory.Cat`, be a pseudofunctor and $`J` a Grothendieck topology on $`C`. The
stackification of $`F` is obtained by Hom-sheafification followed by adjoining descent data (Stacks,
Section 02ZM). The second step, for prestacks, is
{module -checked}`TauCeti.CategoryTheory.Sites.Descent.Stackification.Basic`. This file constructs
the fibres of the first step for an arbitrary $`F`, whose presheaves of morphisms
{name (full := CategoryTheory.Pseudofunctor.presheafHom)}`Pseudofunctor.presheafHom` of $`F` at $`M`
and $`N` need not be sheaves.

The fibre over $`U` has the objects of $`F` over $`U`, and its morphisms from $`M` to $`N` are the
sections over the terminal object $`\operatorname{Over.mk}(\mathbb{1}_U)` of the sheafification of
$`\operatorname{presheafHom}_F(M, N)` for the topology
{name (full := CategoryTheory.GrothendieckTopology.over)}`GrothendieckTopology.over` of $`J` at
$`U`. Composition is induced by composition of local morphisms, through the compatibility of
sheafification with finite products. Concretely, the presheaves
{name (full := CategoryTheory.Pseudofunctor.presheafHom)}`Pseudofunctor.presheafHom` of $`F` at $`M`
and $`N` enrich the fibre of $`F` over $`U` in presheaves of types on
{name (full := CategoryTheory.Over)}`Over` $`U`
({forward (full := TauCeti.Stack.Prestackification.HomEnriched)}`HomEnriched`), the functor
{name (full := CategoryTheory.GrothendieckTopology.sheafifySections)}`GrothendieckTopology.sheafifySections`
of $`J` at $`U` (sheafify, then take sections over the terminal object,
{name}`CategoryTheory.GrothendieckTopology.sheafifySections`) preserves finite products and so is
monoidal, and the fibre {forward (full := TauCeti.Stack.Prestackification.Fiber)}`Fiber` of $`J`,
$`F`, $`U` is the category obtained by transporting the enrichment along it (Mathlib's
{name (full := CategoryTheory.TransportEnrichment)}`TransportEnrichment`).

The comparison functor {forward (full := TauCeti.Stack.Prestackification.toFiber)}`toFiber` of $`J`,
$`F`, $`U` from the fibre of $`F` is the identity on objects and sends a morphism to its image in
the sheafification. For a prestack it is an equivalence
({forward (full := TauCeti.Stack.Prestackification.toFiberEquivalence)}`toFiberEquivalence`). These
fibres form a pseudofunctor, the Hom-sheafification of $`F`, in
{module -checked}`TauCeti.CategoryTheory.Sites.Descent.Stackification.Prestackification`.

## Main declarations

* {forward}`TauCeti.Stack.Prestackification.HomEnriched`: the fibre of $`F` over $`U`, enriched in
  presheaves of types on {name (full := CategoryTheory.Over)}`Over` $`U` by
  {name (full := CategoryTheory.Pseudofunctor.presheafHom)}`Pseudofunctor.presheafHom` of $`F`.
* {forward}`TauCeti.Stack.Prestackification.Fiber`: the fibre over $`U` of the Hom-sheafification of
  $`F`.
* {forward}`TauCeti.Stack.Prestackification.Fiber.homMk`: the morphism given by a local morphism,
  and {forward (full := TauCeti.Stack.Prestackification.Fiber.homMk_comp)}`Fiber.homMk_comp`,
  {forward (full := TauCeti.Stack.Prestackification.Fiber.homMk_id)}`Fiber.homMk_id`, which compute
  composition and identities.
* {forward}`TauCeti.Stack.Prestackification.Fiber.homEquiv_comp_toFiber_map` and
  {forward (full := TauCeti.Stack.Prestackification.Fiber.homEquiv_toFiber_map_comp)}`Fiber.homEquiv_toFiber_map_comp`:
  composing with the image of a morphism of $`F` is induced by composing local morphisms with its
  pullbacks
  ({name (full := CategoryTheory.Pseudofunctor.presheafHomPostcomp)}`Pseudofunctor.presheafHomPostcomp`,
  {name (full := CategoryTheory.Pseudofunctor.presheafHomPrecomp)}`Pseudofunctor.presheafHomPrecomp`).
* {forward}`TauCeti.Stack.Prestackification.toFiber`: the comparison functor from the fibre of $`F`,
  and {forward (full := TauCeti.Stack.Prestackification.toFiberEquivalence)}`toFiberEquivalence`,
  the equivalence it gives for a prestack.

## References

* [Stacks Project, Section 02ZM](https://stacks.math.columbia.edu/tag/02ZM)
-/

public section

noncomputable section

universe v' u' v u

open CategoryTheory Limits Opposite MonoidalCategory Bicategory Pseudofunctor
  LocallyDiscreteOpToCat

namespace TauCeti.Stack.Prestackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- The fibre of {lean}`F` over {lean}`U`, as a type synonym carrying the enrichment in presheaves
of types on {lean}`Over U` given by the presheaves of morphisms {lean}`F.presheafHom`. -/
-- The body is exposed so that objects of `HomEnriched F U` are objects of `F` over `U`.
@[expose] def HomEnriched (U : C) : Type u' := F.obj (.mk (op U))

instance instEnrichedCategoryHomEnriched (U : C) :
    EnrichedCategory ((Over U)ᵒᵖ ⥤ Type v') (HomEnriched F U) where
  Hom M N := F.presheafHom (S := U) M N
  id M := presheafHomId M
  comp M N P := presheafHomComp M N P
  -- Objectwise, the tensor product of presheaves of types is the product, so each side is
  -- composition of local morphisms on a pair (`presheafHomComp_app_apply`), and the laws are those
  -- of the fibre of `F`. The arguments of `presheafHomComp_app_apply` and
  -- `presheafHomId_app_apply` are given explicitly: `simp` and `rw` cannot match them, because
  -- `(P ⊗ Q).obj T` is only definitionally `P.obj T × Q.obj T` and `HomEnriched F U` is a type
  -- synonym.
  id_comp M N := by
    ext T f
    calc _ = (presheafHomId M).app T PUnit.unit ≫ f := presheafHomComp_app_apply M M N T (_, f)
      _ = 𝟙 _ ≫ f := congrArg (· ≫ f) (presheafHomId_app_apply M T _)
      _ = f := Category.id_comp f
  comp_id M N := by
    ext T f
    calc _ = f ≫ (presheafHomId N).app T PUnit.unit := presheafHomComp_app_apply M N N T (f, _)
      _ = f ≫ 𝟙 _ := congrArg (f ≫ ·) (presheafHomId_app_apply N T _)
      _ = f := Category.comp_id f
  assoc M N P Q := by
    ext T ⟨f, g, h⟩
    calc _ = (presheafHomComp M N P).app T (f, g) ≫ h := presheafHomComp_app_apply M P Q T (_, h)
      _ = (f ≫ g) ≫ h := by rw [presheafHomComp_app_apply M N P T (f, g)]
      _ = f ≫ g ≫ h := Category.assoc f g h
      _ = f ≫ (presheafHomComp N P Q).app T (g, h) := by
        rw [presheafHomComp_app_apply N P Q T (g, h)]
      _ = _ := (presheafHomComp_app_apply M N Q T (f, _)).symm

/-- The fibre over {lean}`U` of the Hom-sheafification of {lean}`F`: its objects are those of
{lean}`F` over {lean}`U`, and its morphisms from $`M` to $`N` are the sections over the terminal
object of the sheafification of $`\operatorname{presheafHom}_F(M, N)`. -/
-- The body is exposed so that the enriched category structure of `TransportEnrichment` and the
-- objects of `F` over `U` can be used for it.
@[expose] def Fiber (U : C) [HasSheafify (J.over U) (Type v')] : Type u' :=
  TransportEnrichment (J.sheafifySections U) (HomEnriched F U)

instance instEnrichedCategoryFiber (U : C) [HasSheafify (J.over U) (Type v')] :
    EnrichedCategory (Type v') (Fiber J F U) :=
  inferInstanceAs (EnrichedCategory (Type v')
    (TransportEnrichment (J.sheafifySections U) (HomEnriched F U)))

instance instCategoryFiber (U : C) [HasSheafify (J.over U) (Type v')] :
    Category.{v'} (Fiber J F U) :=
  categoryOfEnrichedCategoryType _

variable {J F} {U : C} [HasSheafify (J.over U) (Type v')]

/-- An object of {lean}`F` over {lean}`U` as an object of the fibre of the Hom-sheafification. -/
-- This and `Fiber.obj` are exposed so that they are the identity by definition.
@[expose] def Fiber.mk (M : F.obj (.mk (op U))) : Fiber J F U := M

/-- The object of {lean}`F` underlying an object of the fibre of the Hom-sheafification. -/
@[expose] def Fiber.obj (M : Fiber J F U) : F.obj (.mk (op U)) := M

@[simp]
lemma Fiber.obj_mk (M : F.obj (.mk (op U))) : (Fiber.mk (J := J) M).obj = M := (rfl)

@[simp]
lemma Fiber.mk_obj (M : Fiber J F U) : Fiber.mk M.obj = M := (rfl)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The morphisms of the fibre of the Hom-sheafification are the sections over the terminal
object of the sheafified presheaves of morphisms of {lean}`F`. -/
def Fiber.homEquiv (M N : Fiber J F U) :
    (M ⟶ N) ≃ (J.sheafifySections U).obj (F.presheafHom M.obj N.obj) :=
  Equiv.refl _

lemma Fiber.homEquiv_comp {M N P : Fiber J F U} (f : M ⟶ N) (g : N ⟶ P) :
    Fiber.homEquiv M P (f ≫ g) = (μ (J.sheafifySections U) _ _ ≫ (J.sheafifySections U).map
      (presheafHomComp M.obj N.obj P.obj)) ((Fiber.homEquiv M N f, Fiber.homEquiv N P g) :
        (_ ⊗ _)) := (rfl)

/-- The identity of {lean}`M` in the fibre of the Hom-sheafification is the image of
{name}`PUnit.unit` under the unit morphism {name}`ε` of the monoidal functor
{lean}`J.sheafifySections U` followed by the image of the identities of local morphisms. -/
-- This holds by definition of the category obtained by transporting the enrichment
-- (`TransportEnrichment`) and of the category of a type-enriched category
-- (`categoryOfEnrichedCategoryType`).
lemma Fiber.homEquiv_id (M : Fiber J F U) :
    Fiber.homEquiv M M (𝟙 M) =
      (ε (J.sheafifySections U) ≫ (J.sheafifySections U).map (presheafHomId M.obj))
        PUnit.unit := (rfl)

@[ext]
lemma Fiber.hom_ext {M N : Fiber J F U} {f g : M ⟶ N}
    (h : Fiber.homEquiv M N f = Fiber.homEquiv M N g) : f = g :=
  (Fiber.homEquiv M N).injective h

/-- The morphism of the fibre of the Hom-sheafification given by a morphism {lean}`x` of {lean}`F`
over {lean}`U`, written as a section over the terminal object of {lean}`F.presheafHom M N`. -/
def Fiber.homMk {M N : Fiber J F U} (x : (F.presheafHom M.obj N.obj).obj (op (Over.mk (𝟙 U)))) :
    M ⟶ N :=
  (Fiber.homEquiv M N).symm ((J.toSheafifySections U).app _ x)

@[simp]
lemma Fiber.homEquiv_homMk {M N : Fiber J F U}
    (x : (F.presheafHom M.obj N.obj).obj (op (Over.mk (𝟙 U)))) :
    Fiber.homEquiv M N (Fiber.homMk x) =
      (J.toSheafifySections U).app (F.presheafHom M.obj N.obj) x :=
  Equiv.apply_symm_apply _ _

/-- The composite of the morphisms given by local morphisms {lean}`x` and {lean}`y` is the morphism
given by $`x \gg y`. -/
@[simp, reassoc]
lemma Fiber.homMk_comp {M N P : Fiber J F U}
    (x : (F.presheafHom M.obj N.obj).obj (op (Over.mk (𝟙 U))))
    (y : (F.presheafHom N.obj P.obj).obj (op (Over.mk (𝟙 U)))) :
    Fiber.homMk x ≫ Fiber.homMk y = Fiber.homMk (M := M) (N := P) (x ≫ y) := by
  ext
  rw [Fiber.homEquiv_comp, ConcreteCategory.comp_apply, Fiber.homEquiv_homMk,
    Fiber.homEquiv_homMk, Fiber.homEquiv_homMk, GrothendieckTopology.μ_toSheafifySections]
  refine (ConcreteCategory.congr_hom ((J.toSheafifySections U).naturality
    (presheafHomComp M.obj N.obj P.obj))
    ((x, y) : (F.presheafHom M.obj N.obj ⊗ F.presheafHom N.obj P.obj).obj _)).symm.trans ?_
  exact congrArg ((J.toSheafifySections U).app _)
    (presheafHomComp_app_apply M.obj N.obj P.obj _ (x, y))

/-- The morphism given by the identity local morphism is the identity. -/
lemma Fiber.homMk_id (M : Fiber J F U) : Fiber.homMk (𝟙 _) = 𝟙 M := by
  ext
  rw [Fiber.homEquiv_homMk, Fiber.homEquiv_id, ConcreteCategory.comp_apply,
    GrothendieckTopology.ε_toSheafifySections]
  exact (congrArg ((J.toSheafifySections U).app _)
    (presheafHomId_app_apply M.obj _ PUnit.unit)).symm.trans
    (ConcreteCategory.congr_hom ((J.toSheafifySections U).naturality (presheafHomId M.obj)) _)

variable (J F U) in
/-- The comparison functor from the fibre of {lean}`F` over {lean}`U` to the fibre of its
Hom-sheafification. It is the identity on objects. -/
-- The body is exposed so that the comparison functor is the identity on objects by definition.
@[expose] def toFiber : F.obj (.mk (op U)) ⥤ Fiber J F U where
  obj M := Fiber.mk M
  map φ := Fiber.homMk (F.presheafHomObjHomEquiv φ)
  map_id M := by
    rw [← Fiber.homMk_id]
    exact congrArg _ (presheafHomObjHomEquiv_id F M)
  map_comp φ ψ := by
    rw [Fiber.homMk_comp]
    exact congrArg _ (presheafHomObjHomEquiv_comp F φ ψ)

@[simp]
lemma toFiber_obj (M : F.obj (.mk (op U))) : (toFiber J F U).obj M = Fiber.mk M := (rfl)

@[simp]
lemma toFiber_map {M N : F.obj (.mk (op U))} (φ : M ⟶ N) :
    (toFiber J F U).map φ = Fiber.homMk (F.presheafHomObjHomEquiv φ) := (rfl)

/-- Composing with the image under {name}`toFiber` of a morphism {lean}`ψ` of {lean}`F` is induced
by postcomposition of local morphisms with the pullbacks of {lean}`ψ`. -/
lemma Fiber.homEquiv_comp_toFiber_map {M : Fiber J F U} {N P : F.obj (.mk (op U))}
    (x : M ⟶ Fiber.mk N) (ψ : N ⟶ P) :
    Fiber.homEquiv M (Fiber.mk P) (x ≫ (toFiber J F U).map ψ) =
      (J.sheafifySections U).map (F.presheafHomPostcomp M.obj ψ)
        (Fiber.homEquiv M (Fiber.mk N) x) := by
  rw [presheafHomPostcomp_eq_lift_comp_presheafHomComp, Functor.map_comp,
    ← Functor.Monoidal.lift_μ_assoc]
  refine (Fiber.homEquiv_comp x ((toFiber J F U).map ψ)).trans ?_
  exact congrArg (μ (J.sheafifySections U) _ _ ≫
    (J.sheafifySections U).map (presheafHomComp M.obj N P))
      (Prod.ext (ConcreteCategory.congr_hom ((J.sheafifySections U).map_id _) _).symm
        ((Fiber.homEquiv_homMk _).trans
          ((GrothendieckTopology.sheafifySections_map_toUnit_comp _ _).trans
            (congrArg _ ((presheafHomGlobalSection_app_apply ψ _ _).trans
              (presheafHomObjHomEquiv_eq_map F ψ).symm))).symm))

/-- Composing on the left with the image under {name}`toFiber` of a morphism {lean}`φ` of {lean}`F`
is induced by precomposition of local morphisms with the pullbacks of {lean}`φ`. -/
lemma Fiber.homEquiv_toFiber_map_comp {M M' : F.obj (.mk (op U))} {N : Fiber J F U}
    (φ : M' ⟶ M) (x : Fiber.mk M ⟶ N) :
    Fiber.homEquiv (Fiber.mk M') N ((toFiber J F U).map φ ≫ x) =
      (J.sheafifySections U).map (F.presheafHomPrecomp φ N.obj)
        (Fiber.homEquiv (Fiber.mk M) N x) := by
  rw [presheafHomPrecomp_eq_lift_comp_presheafHomComp, Functor.map_comp,
    ← Functor.Monoidal.lift_μ_assoc]
  refine (Fiber.homEquiv_comp ((toFiber J F U).map φ) x).trans ?_
  exact congrArg (μ (J.sheafifySections U) _ _ ≫
    (J.sheafifySections U).map (presheafHomComp M' M N.obj))
      (Prod.ext ((Fiber.homEquiv_homMk _).trans
          ((GrothendieckTopology.sheafifySections_map_toUnit_comp _ _).trans
            (congrArg _ ((presheafHomGlobalSection_app_apply φ _ _).trans
              (presheafHomObjHomEquiv_eq_map F φ).symm))).symm)
        (ConcreteCategory.congr_hom ((J.sheafifySections U).map_id _) _).symm)

instance essSurj_toFiber : (toFiber J F U).EssSurj where
  mem_essImage M := ⟨M.obj, ⟨Iso.refl _⟩⟩

/-- For a prestack, the comparison functor is bijective on morphisms. -/
lemma toFiber_map_bijective [F.IsPrestack J] (M N : F.obj (.mk (op U))) :
    Function.Bijective ((toFiber J F U).map : (M ⟶ N) → _) := by
  have := isIso_toSheafify (J.over U) (IsPrestack.isSheaf J M N)
  have hη : Function.Bijective ((J.toSheafifySections U).app (F.presheafHom M N)) := by
    rw [GrothendieckTopology.toSheafifySections_app]
    exact (isIso_iff_bijective _).1 (NatIso.isIso_app_of_isIso _ _)
  exact (Fiber.homEquiv (Fiber.mk M) (Fiber.mk N)).symm.bijective.comp
    (hη.comp F.presheafHomObjHomEquiv.bijective)

instance full_toFiber [F.IsPrestack J] : (toFiber J F U).Full where
  map_surjective := (toFiber_map_bijective _ _).2

instance faithful_toFiber [F.IsPrestack J] : (toFiber J F U).Faithful where
  map_injective h := (toFiber_map_bijective _ _).1 h

variable (J F U) in
/-- For a prestack {lean}`F`, the comparison functor from the fibre of {lean}`F` over {lean}`U` to
the fibre of its Hom-sheafification is an equivalence. -/
def toFiberEquivalence [F.IsPrestack J] : F.obj (.mk (op U)) ≌ Fiber J F U :=
  have : (toFiber J F U).IsEquivalence := { }
  (toFiber J F U).asEquivalence

@[simp]
lemma toFiberEquivalence_functor [F.IsPrestack J] :
    (toFiberEquivalence J F U).functor = toFiber J F U := (rfl)

end TauCeti.Stack.Prestackification
end
