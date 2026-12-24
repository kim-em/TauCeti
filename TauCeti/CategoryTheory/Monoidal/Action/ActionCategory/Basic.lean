/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import TauCeti.CategoryTheory.Monoidal.Action.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The action category of a monoidal left action

Let a monoidal category $`S` act on the left on a category $`X`. The action category
$`\langle S, X\rangle` ({forward}`TauCeti.MonoidalActionCategory` of $`S` and $`X`) has the objects
of $`X`. A morphism $`x \longrightarrow y` is represented by a translation arrow: an object $`s` of
$`S` together with a morphism $`\varphi : s \odot_{\ell} x \longrightarrow y` of $`X`. Two
translation arrows $`(s, \varphi)` and $`(t, \psi)` represent the same morphism when some
isomorphism $`e : s \cong t` satisfies $`e \trianglerighteq_{\ell} x \gg \psi = \varphi`. The
identity of $`x` is represented by $`(\mathbb{1}_S, \lambda_{\ell}(x))`, and $`(s, \varphi)`
followed by $`(t, \psi)` is represented by
$`(t \otimes s, \alpha_{\ell}(t, s, x) \gg t \trianglelefteq_{\ell} \varphi \gg \psi)`; the
coherence axioms of the action make this a category.

* Translating by the unit sends a morphism $`f` of $`X` to the morphism represented by
  $`(\mathbb{1}_S, \lambda_{\ell}(x) \gg f)`. This is a functor $`X \to \langle S, X\rangle` which
  is the identity on objects. Every morphism of $`\langle S, X\rangle` is a translation morphism
  $`x \longrightarrow s \odot_{\ell} x` followed by the image of a morphism of $`X`. If every object
  of $`S` is isomorphic to the unit and the unit has no nontrivial automorphisms, as for the trivial
  monoidal category, then $`X \to \langle S, X\rangle` is an equivalence.
* A lax left-linear functor $`F : X \to Y` (Mathlib's {name}`CategoryTheory.Functor.LaxLeftLinear`)
  induces a functor {forward}`CategoryTheory.Functor.mapMonoidalActionCategory` of $`F`, from
  $`\langle S, X\rangle` to $`\langle S, Y\rangle`, sending $`(s, \varphi)` to
  $`(s, \mu_{\ell}(F, s, x) \gg F(\varphi))`.
* Quillen's category $`S^{-1}X` is the action category $`\langle S, S \times X\rangle` of the
  diagonal action of $`S` on $`S \times X`, where $`S` acts on itself by tensoring. A morphism
  $`(s, x) \longrightarrow (s', x')` of $`S^{-1}X` is represented by an object $`t` of $`S` with
  morphisms $`t \otimes s \longrightarrow s'` and $`t \odot_{\ell} x \longrightarrow x'`, up to
  isomorphism of $`t`. The projection $`(s, x) \mapsto s` to $`\langle S, S\rangle` is induced by
  the left-linear first projection. Each object $`s` of $`S` gives a functor $`x \mapsto (s, x)`
  from $`X` to $`S^{-1}X`; for the unit this is the inclusion of $`X` in $`S^{-1}X`.
* If $`S` is a groupoid, then the unit $`𝟙_S` is an initial object of $`\langle S, S\rangle`, so
  that $`\langle S, S\rangle` has a contractible classifying space (by
  {name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy")}`CategoryTheory.Limits.IsInitial.contractibleSpace_classifyingSpace`).
  Without the groupoid hypothesis the unit need not be initial: if $`S` is the poset $`\mathbb{N}`
  with addition as tensor product, then the morphisms $`0 \longrightarrow y` of
  $`\langle S, S\rangle` correspond to the $`s \le y`.

## Main definitions

* {forward}`TauCeti.MonoidalActionCategory` of $`S` and $`X`: the action category
  $`\langle S, X\rangle`.
* {forward}`TauCeti.MonoidalActionCategory.homMk`: the morphism represented by a translation arrow.
* {forward}`TauCeti.MonoidalActionCategory.homLift`: a function on morphisms defined on translation
  arrows.
* {forward}`TauCeti.MonoidalActionCategory.inclusion`, for $`S` and $`X` a functor
  $`X \to \langle S, X\rangle`: translation by the unit.
* {forward}`TauCeti.MonoidalActionCategory.translationHom` of $`s` and $`x`, a morphism
  $`x \longrightarrow s \odot_{\ell} x`: the translation morphism.
* {forward}`CategoryTheory.Functor.mapMonoidalActionCategory` of $`F`, a functor
  $`\langle S, X\rangle \to \langle S, Y\rangle` for a lax left-linear $`F : X \to Y`.
* {forward}`TauCeti.MonoidalActionCategory.Loc` of $`S` and $`X`: Quillen's category
  $`S^{-1}X = \langle S, S \times X\rangle`.
* {forward}`TauCeti.MonoidalActionCategory.locProj` of $`S` and $`X`, a functor
  $`S^{-1}X \to \langle S, S\rangle`: the projection $`(s, x) \mapsto s`.
* {forward}`TauCeti.MonoidalActionCategory.toLoc` of $`X` and $`s`, a functor $`X \to S^{-1}X`:
  the functor $`x \mapsto (s, x)`.

## Main results

* {forward}`TauCeti.MonoidalActionCategory.homMk_eq_homMk_iff`: when two translation arrows
  represent the same morphism.
* {forward}`TauCeti.MonoidalActionCategory.homMk_comp_homMk`: composition of represented morphisms.
* {forward}`TauCeti.MonoidalActionCategory.loc_homMk_eq_homMk_iff`: when two translation arrows
  represent the same morphism of $`S^{-1}X`, factor by factor.
* {forward}`TauCeti.MonoidalActionCategory.translationHom_comp_inclusion_map`: every morphism is a
  translation morphism followed by the image of a morphism of $`X`.
* {forward}`TauCeti.MonoidalActionCategory.isEquivalence_inclusion`: the inclusion
  $`X \to \langle S, X\rangle` is an equivalence when every object of $`S` is isomorphic to the unit
  and the unit has no nontrivial automorphisms.
* {forward}`TauCeti.MonoidalActionCategory.isInitialUnit`: for a groupoid $`S`, the unit is initial
  in $`\langle S, S\rangle`.

## Implementation notes

The morphisms of $`\langle S, X\rangle` are a quotient of translation arrows.
{forward (full := TauCeti.MonoidalActionCategory.homMk)}`homMk` and
{forward (full := TauCeti.MonoidalActionCategory.homLift)}`homLift` do not expose their definitions
in terms of it: they are used through
{forward (full := TauCeti.MonoidalActionCategory.homMk_surjective)}`homMk_surjective`,
{forward (full := TauCeti.MonoidalActionCategory.hom_induction)}`hom_induction`,
{forward (full := TauCeti.MonoidalActionCategory.homMk_eq_homMk_iff)}`homMk_eq_homMk_iff`,
{forward (full := TauCeti.MonoidalActionCategory.id_eq_homMk)}`id_eq_homMk`,
{forward (full := TauCeti.MonoidalActionCategory.homMk_comp_homMk)}`homMk_comp_homMk` and
{forward (full := TauCeti.MonoidalActionCategory.homLift_homMk)}`homLift_homMk`.

The functors {forward (full := TauCeti.MonoidalActionCategory.inclusion)}`inclusion`,
{forward}`CategoryTheory.Functor.mapMonoidalActionCategory`,
{forward (full := TauCeti.MonoidalActionCategory.locProj)}`locProj` and
{forward (full := TauCeti.MonoidalActionCategory.toLoc)}`toLoc` expose their definitions: the
statements of their map lemmas, such as
{forward (full := TauCeti.MonoidalActionCategory.inclusion_map)}`inclusion_map` and
{forward (full := TauCeti.MonoidalActionCategory.translationHom_comp_inclusion_map)}`translationHom_comp_inclusion_map`,
use that their object maps are definitionally $`x \mapsto \langle x\rangle`,
$`x \mapsto \langle F(x)\rangle`, $`x \mapsto \langle \operatorname{pr}_1(x)\rangle` and
$`x \mapsto \langle(s, x)\rangle`. With hidden definitions these statements would only hold up to
{name}`CategoryTheory.eqToHom`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definitions 4.2, 4.7 and 4.7.1, pp. IV.37 and IV.41.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

namespace TauCeti

/-- The action category $`\langle S, X\rangle` of a left action of a monoidal category {lean}`S` on
a category {lean}`X`. Its objects are those of {lean}`X`, and a morphism $`x \longrightarrow y` is
represented by an object $`s` of {lean}`S` together with a morphism
$`s \odot_{\ell} x \longrightarrow y`, up to isomorphism of $`s`
({forward}`TauCeti.MonoidalActionCategory.homMk`). -/
@[ext]
structure MonoidalActionCategory (S : Type u₁) [Category.{v₁} S] [MonoidalCategory S]
    (X : Type u₂) [Category.{v₂} X] [MonoidalLeftAction S X] where
  /-- The object of {lean}`X` underlying an object of the action category. -/
  of : X

namespace MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]

/-- The relation on translation arrows $`s \odot_{\ell} x \longrightarrow y` defining the morphisms
of the action category: $`(s, \varphi)` and $`(t, \psi)` are related when an isomorphism
$`e : s \cong t` satisfies $`e \trianglerighteq_{\ell} x \gg \psi = \varphi`. -/
def homSetoid (x y : X) : Setoid (Σ s : S, s ⊙ₗ x ⟶ y) where
  r f g := ∃ e : f.1 ≅ g.1, e.hom ⊵ₗ x ≫ g.2 = f.2
  iseqv :=
    { refl _ := ⟨Iso.refl _, by simp⟩
      symm := fun ⟨e, he⟩ ↦ ⟨e.symm, by simp [← he]⟩
      trans := fun ⟨e, he⟩ ⟨e', he'⟩ ↦ ⟨e ≪≫ e', by simp [he', he]⟩ }

/-- The action category: a morphism $`x \longrightarrow y` is a class of translation arrows
$`s \odot_{\ell} x \longrightarrow y`; the identity is represented by $`\lambda_{\ell}(x)`, and
$`(s, \varphi)` followed by $`(t, \psi)` is represented by
$`(t \otimes s, \alpha_{\ell}(t, s, x) \gg t \trianglelefteq_{\ell} \varphi \gg \psi)`. -/
instance : Category.{max u₁ v₂} (MonoidalActionCategory S X) where
  Hom x y := Quotient (homSetoid x.of y.of)
  id x := ⟦⟨𝟙_ S, (λₗ x.of).hom⟩⟧
  comp {x _ _} := Quotient.map₂ (fun f g ↦ ⟨g.1 ⊗ f.1, (αₗ g.1 f.1 x.of).hom ≫ g.1 ⊴ₗ f.2 ≫ g.2⟩)
    fun _ _ hf _ _ hg ↦ by
      obtain ⟨e, he⟩ := hf
      obtain ⟨e', he'⟩ := hg
      refine Exists.intro (e' ⊗ᵢ e) ?_
      have h := actionAssocIso_hom_naturality e'.hom e.hom (𝟙 x.of)
      simp only [actionHom_id] at h
      simp only [tensorIso_hom, reassoc_of% h, ← he, ← he', actionHom_def', actionHomRight_comp,
        Category.assoc, action_exchange_assoc]
  id_comp f := by
    induction f using Quotient.ind
    exact Quotient.sound ⟨ρ_ _, by simp⟩
  comp_id f := by
    induction f using Quotient.ind
    exact Quotient.sound ⟨λ_ _, by simp⟩
  assoc f g h := by
    induction f using Quotient.ind
    induction g using Quotient.ind
    induction h using Quotient.ind
    refine Quotient.sound ⟨(α_ _ _ _).symm, ?_⟩
    simp only [Iso.symm_hom, actionHomRight_comp, tensor_actionHomRight, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← associator_actionHom_assoc, inv_hom_actionHomLeft_assoc]

/-- The morphism of the action category represented by the translation arrow
$`\varphi : s \odot_{\ell} x \longrightarrow y`. -/
def homMk {x y : MonoidalActionCategory S X} (s : S) (φ : s ⊙ₗ x.of ⟶ y.of) : x ⟶ y :=
  ⟦⟨s, φ⟩⟧

/-- Every morphism of the action category is represented by a translation arrow. -/
lemma homMk_surjective {x y : MonoidalActionCategory S X} (f : x ⟶ y) :
    ∃ (s : S) (φ : s ⊙ₗ x.of ⟶ y.of), homMk s φ = f := by
  induction f using Quotient.ind with | _ f => exact ⟨f.1, f.2, rfl⟩

/-- Induction principle for morphisms of the action category: it suffices to prove a property
for the morphisms represented by translation arrows. -/
@[elab_as_elim]
lemma hom_induction {x y : MonoidalActionCategory S X} {motive : (x ⟶ y) → Prop}
    (homMk : ∀ (s : S) (φ : s ⊙ₗ x.of ⟶ y.of), motive (homMk s φ)) (f : x ⟶ y) : motive f := by
  obtain ⟨s, φ, rfl⟩ := homMk_surjective f
  exact homMk s φ

/-- Two translation arrows represent the same morphism exactly when an isomorphism $`e : s \cong t`
carries one to the other. -/
lemma homMk_eq_homMk_iff {x y : MonoidalActionCategory S X} {s t : S} (φ : s ⊙ₗ x.of ⟶ y.of)
    (ψ : t ⊙ₗ x.of ⟶ y.of) : homMk s φ = homMk t ψ ↔ ∃ e : s ≅ t, e.hom ⊵ₗ x.of ≫ ψ = φ :=
  Quotient.eq

/-- A function on the morphisms $`x \longrightarrow y` of the action category, given by its values
on translation arrows, provided that these values do not change under reindexing along isomorphisms.
-/
def homLift {x y : MonoidalActionCategory S X} {β : Sort*} (f : ∀ s : S, (s ⊙ₗ x.of ⟶ y.of) → β)
    (hf : ∀ (s t : S) (e : s ≅ t) (ψ : t ⊙ₗ x.of ⟶ y.of), f s (e.hom ⊵ₗ x.of ≫ ψ) = f t ψ) :
    (x ⟶ y) → β :=
  Quotient.lift (fun g ↦ f g.1 g.2) fun _ _ h ↦ by
    obtain ⟨e, he⟩ := h
    exact he ▸ hf _ _ e _

/-- The function {lean}`homLift f hf` takes the value {lean}`f s φ` on the morphism represented by
$`(s, \varphi)`. -/
@[simp]
lemma homLift_homMk {x y : MonoidalActionCategory S X} {β : Sort*}
    (f : ∀ s : S, (s ⊙ₗ x.of ⟶ y.of) → β)
    (hf : ∀ (s t : S) (e : s ≅ t) (ψ : t ⊙ₗ x.of ⟶ y.of), f s (e.hom ⊵ₗ x.of ≫ ψ) = f t ψ)
    (s : S) (φ : s ⊙ₗ x.of ⟶ y.of) : homLift f hf (homMk s φ) = f s φ :=
  (rfl)

end MonoidalActionCategory

end TauCeti

namespace CategoryTheory.Iso

open TauCeti TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]

/-- Reindexing a translation arrow along an isomorphism $`e : s \cong t` does not change the
morphism of the action category that it represents. -/
@[simp]
lemma homMk_hom_actionHomLeft_comp {x y : MonoidalActionCategory S X} {s t : S} (e : s ≅ t)
    (ψ : t ⊙ₗ x.of ⟶ y.of) : homMk s (e.hom ⊵ₗ x.of ≫ ψ) = homMk t ψ :=
  (homMk_eq_homMk_iff _ _).2 ⟨e, rfl⟩

end CategoryTheory.Iso

namespace TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]

/-- The identity of {lean}`x` is represented by the unit isomorphism
$`\lambda_{\ell}(x) : \mathbb{1}_S \odot_{\ell} x \cong x`. -/
lemma id_eq_homMk (x : MonoidalActionCategory S X) : 𝟙 x = homMk (𝟙_ S) (λₗ x.of).hom :=
  (rfl)

/-- The composite of the morphisms represented by $`(s, \varphi)` and $`(t, \psi)` is represented by
$`(t \otimes s, \alpha_{\ell}(t, s, x) \gg t \trianglelefteq_{\ell} \varphi \gg \psi)`. -/
@[reassoc (attr := simp)]
lemma homMk_comp_homMk {x y z : MonoidalActionCategory S X} (s : S) (φ : s ⊙ₗ x.of ⟶ y.of)
    (t : S) (ψ : t ⊙ₗ y.of ⟶ z.of) :
    homMk s φ ≫ homMk t ψ = homMk (t ⊗ s) ((αₗ t s x.of).hom ≫ t ⊴ₗ φ ≫ ψ) :=
  (rfl)

variable (S X) in
/-- The functor $`X \to \langle S, X\rangle` which is the identity on objects and sends a morphism
$`f` to its translation by the unit, represented by $`(\mathbb{1}_S, \lambda_{\ell}(x) \gg f)`. -/
@[expose, implicit_reducible, simps obj]
def inclusion : X ⥤ MonoidalActionCategory S X where
  obj x := ⟨x⟩
  map {x y} f := homMk (X := X) (x := ⟨x⟩) (y := ⟨y⟩) (𝟙_ S) ((λₗ x).hom ≫ f)
  map_id x := by simp [id_eq_homMk]
  map_comp f g := by
    rw [homMk_comp_homMk, ← (λ_ (𝟙_ S)).homMk_hom_actionHomLeft_comp]
    simp

/-- The translation of a morphism $`f : x \longrightarrow y` of {lean}`X` by the unit is represented
by $`(\mathbb{1}_S, \lambda_{\ell}(x) \gg f)`. -/
lemma inclusion_map {x y : X} (f : x ⟶ y) :
    (inclusion S X).map f = homMk (x := ⟨x⟩) (y := ⟨y⟩) (𝟙_ S) ((λₗ x).hom ≫ f) :=
  rfl

/-- The identity of {lean}`x` is the translation by the unit of the identity of {lean}`x.of`. -/
lemma id_eq_inclusion_map (x : MonoidalActionCategory S X) :
    𝟙 x = (inclusion S X).map (𝟙 x.of) :=
  ((inclusion S X).map_id x.of).symm

/-- The morphism represented by $`\varphi : s \odot_{\ell} x \longrightarrow y`, followed by the
translation of $`g : y \longrightarrow z` by the unit, is represented by $`\varphi \gg g`. -/
@[reassoc (attr := simp)]
lemma homMk_comp_inclusion_map {x : MonoidalActionCategory S X} {y z : X} (s : S)
    (φ : s ⊙ₗ x.of ⟶ y) (g : y ⟶ z) :
    homMk (y := ⟨y⟩) s φ ≫ (inclusion S X).map g = homMk (y := ⟨z⟩) s (φ ≫ g) :=
  (homMk_comp_homMk s φ (𝟙_ S) ((λₗ y).hom ≫ g)).trans <|
    (homMk_eq_homMk_iff _ _).2 ⟨λ_ s, by simp⟩

/-- The translation of $`g : x \longrightarrow y` by the unit, followed by the morphism represented
by $`\varphi : s \odot_{\ell} y \longrightarrow z`, is represented by {lean}`s ⊴ₗ g ≫ φ`. -/
@[reassoc (attr := simp)]
lemma inclusion_map_comp_homMk {x y : X} {z : MonoidalActionCategory S X} (g : x ⟶ y) (s : S)
    (φ : s ⊙ₗ y ⟶ z.of) :
    (inclusion S X).map g ≫ homMk (x := ⟨y⟩) s φ = homMk (x := ⟨x⟩) s (s ⊴ₗ g ≫ φ) :=
  (homMk_comp_homMk (𝟙_ S) ((λₗ x).hom ≫ g) s φ).trans <|
    (homMk_eq_homMk_iff _ _).2 ⟨ρ_ s, by simp⟩

/-- The translation morphism {lean}`x ⟶ s ⊙ₗ x` of the action category, represented by the identity
of {lean}`s ⊙ₗ x`. -/
def translationHom (s : S) (x : X) : (⟨x⟩ : MonoidalActionCategory S X) ⟶ ⟨s ⊙ₗ x⟩ :=
  homMk s (𝟙 _)

/-- The translation morphism {lean}`x ⟶ s ⊙ₗ x` is represented by the identity of {lean}`s ⊙ₗ x`. -/
lemma translationHom_def (s : S) (x : X) :
    translationHom s x = homMk (x := ⟨x⟩) (y := ⟨s ⊙ₗ x⟩) s (𝟙 _) :=
  (rfl)

/-- The morphism represented by {lean}`φ : s ⊙ₗ x ⟶ y` is the translation morphism
{lean}`x ⟶ s ⊙ₗ x` followed by the translation of {lean}`φ` by the unit. -/
@[reassoc (attr := simp)]
lemma translationHom_comp_inclusion_map (s : S) {x y : X} (φ : s ⊙ₗ x ⟶ y) :
    translationHom s x ≫ (inclusion S X).map φ = homMk (x := ⟨x⟩) (y := ⟨y⟩) s φ := by
  rw [translationHom_def, homMk_comp_inclusion_map, Category.id_comp]

section Groupoid

variable (S) in
/-- If {lean}`S` is a groupoid, the unit $`𝟙_S` is an initial object of the action category
$`\langle S, S\rangle`: the morphism $`𝟙_S \longrightarrow y` represented by $`\rho_y` is the only
one, since a translation arrow $`s \otimes 𝟙_S \longrightarrow y` is an isomorphism. -/
def isInitialUnit [IsGroupoid S] : IsInitial (⟨𝟙_ S⟩ : MonoidalActionCategory S S) :=
  IsInitial.ofUniqueHom (fun y ↦ homMk y.of (ρ_ y.of).hom) fun y f ↦ by
    induction f using hom_induction with
    | homMk s φ => exact (homMk_eq_homMk_iff _ _).2 ⟨(ρ_ s).symm ≪≫ asIso φ, by simp⟩

/-- If {lean}`S` is a groupoid, the action category $`\langle S, S\rangle` has an initial object, so
that its classifying space is contractible. -/
instance [IsGroupoid S] : HasInitial (MonoidalActionCategory S S) :=
  (isInitialUnit S).hasInitial

end Groupoid

section Trivial

/-- If the unit of {lean}`S` has no nontrivial automorphisms, then the inclusion
$`X \to \langle S, X\rangle` is faithful. -/
lemma faithful_inclusion [Subsingleton (𝟙_ S ≅ 𝟙_ S)] : (inclusion S X).Faithful where
  map_injective {x y} f g h := by
    obtain ⟨e, he⟩ := (homMk_eq_homMk_iff _ _).1 h
    rw [Subsingleton.elim e (Iso.refl _), Iso.refl_hom, id_actionHomLeft, Category.id_comp] at he
    exact ((cancel_epi _).1 he).symm

/-- If every object of {lean}`S` is isomorphic to the unit, then the inclusion
$`X \to \langle S, X\rangle` is full. -/
lemma full_inclusion (h : ∀ s : S, Nonempty (s ≅ 𝟙_ S)) : (inclusion S X).Full where
  map_surjective {x y} f := by
    induction f using hom_induction with
    | homMk s φ =>
      obtain ⟨e⟩ := h s
      exact ⟨(λₗ x).inv ≫ e.inv ⊵ₗ x ≫ φ,
        (homMk_eq_homMk_iff _ _).2 ⟨e.symm, (Iso.hom_inv_id_assoc _ _).symm⟩⟩

/-- The inclusion $`X \to \langle S, X\rangle` is the identity on objects, so it is essentially
surjective. -/
instance : (inclusion S X).EssSurj where
  mem_essImage x := ⟨x.of, ⟨Iso.refl _⟩⟩

/-- If every object of {lean}`S` is isomorphic to the unit and the unit has no nontrivial
automorphisms, for instance if {lean}`S` is the trivial monoidal category, then the inclusion
$`X \to \langle S, X\rangle` is an equivalence of categories. -/
lemma isEquivalence_inclusion [Subsingleton (𝟙_ S ≅ 𝟙_ S)] (h : ∀ s : S, Nonempty (s ≅ 𝟙_ S)) :
    (inclusion S X).IsEquivalence :=
  have := faithful_inclusion (S := S) (X := X)
  have := full_inclusion (X := X) h
  { }

end Trivial

end TauCeti.MonoidalActionCategory

namespace CategoryTheory.Functor

open TauCeti TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalLeftAction S Y]

/-- A lax left-linear functor {lean}`F : X ⥤ Y` induces a functor
$`\langle S, X\rangle \to \langle S, Y\rangle` of action categories, sending the morphism
represented by $`(s, \varphi)` to the morphism represented by
$`(s, \mu_{\ell}(F, s, x) \gg F(\varphi))`. -/
@[expose, implicit_reducible, simps obj]
def mapMonoidalActionCategory (F : X ⥤ Y) [F.LaxLeftLinear S] :
    MonoidalActionCategory S X ⥤ MonoidalActionCategory S Y where
  obj x := ⟨F.obj x.of⟩
  map {x y} := homLift (fun s φ ↦ homMk (x := ⟨F.obj x.of⟩) (y := ⟨F.obj y.of⟩) s
      (LaxLeftLinear.μₗ F s x.of ≫ F.map φ))
    fun _ _ e _ ↦ (homMk_eq_homMk_iff _ _).2 ⟨e, by simp⟩
  map_id x := by
    simp only [id_eq_homMk, homLift_homMk]
    exact (homMk_eq_homMk_iff _ _).2 ⟨Iso.refl _, by simp⟩
  map_comp f g := by
    induction f using hom_induction with | homMk s φ => ?_
    induction g using hom_induction with | homMk t ψ => ?_
    simp only [homMk_comp_homMk, homLift_homMk]
    exact (homMk_eq_homMk_iff _ _).2 ⟨Iso.refl _, by simp⟩

variable (F : X ⥤ Y) [F.LaxLeftLinear S]

/-- The functor induced by a lax left-linear functor {lean}`F` sends the morphism represented by
$`(s, \varphi)` to the morphism represented by $`(s, \mu_{\ell}(F, s, x) \gg F(\varphi))`. -/
@[simp]
lemma mapMonoidalActionCategory_map_homMk {x y : MonoidalActionCategory S X} (s : S)
    (φ : s ⊙ₗ x.of ⟶ y.of) :
    F.mapMonoidalActionCategory.map (homMk s φ) =
      homMk (x := ⟨F.obj x.of⟩) (y := ⟨F.obj y.of⟩) s (LaxLeftLinear.μₗ F s x.of ≫ F.map φ) :=
  (rfl)

/-- The functor induced by a lax left-linear functor {lean}`F` sends the translation of a morphism
{lean}`f` of {lean}`X` by the unit to the translation of {lean}`F.map f`. -/
@[simp]
lemma mapMonoidalActionCategory_map_inclusion_map {x y : X} (f : x ⟶ y) :
    F.mapMonoidalActionCategory.map ((inclusion S X).map f) = (inclusion S Y).map (F.map f) := by
  simp [inclusion_map]

/-- The functor induced by a lax left-linear functor {lean}`F` is compatible with the inclusions:
{lean}`inclusion S X ⋙ F.mapMonoidalActionCategory ≅ F ⋙ inclusion S Y`, with identity components.
-/
def inclusionCompMapMonoidalActionCategoryIso :
    inclusion S X ⋙ F.mapMonoidalActionCategory ≅ F ⋙ inclusion S Y :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by simp

/-- The components of {lean}`F.inclusionCompMapMonoidalActionCategoryIso (S := S)` are identities.
-/
@[simp]
lemma inclusionCompMapMonoidalActionCategoryIso_hom_app (x : X) :
    (F.inclusionCompMapMonoidalActionCategoryIso (S := S)).hom.app x = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of {lean}`F.inclusionCompMapMonoidalActionCategoryIso (S := S)`
are identities. -/
@[simp]
lemma inclusionCompMapMonoidalActionCategoryIso_inv_app (x : X) :
    (F.inclusionCompMapMonoidalActionCategoryIso (S := S)).inv.app x = 𝟙 _ :=
  (rfl)

end CategoryTheory.Functor

namespace TauCeti.MonoidalActionCategory

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S]
  {X : Type u₂} [Category.{v₂} X] [MonoidalLeftAction S X]

section Loc

variable (S X) in
/-- Quillen's category $`S^{-1}X`: the action category $`\langle S, S \times X\rangle` of the
diagonal action of {lean}`S` on $`S \times X`, where {lean}`S` acts on itself by tensoring. A
morphism $`(s, x) \longrightarrow (s', x')` is represented by an object $`t` of {lean}`S` with
morphisms $`t \otimes s \longrightarrow s'` and $`t \odot_{\ell} x \longrightarrow x'`, up to
isomorphism of $`t`. -/
abbrev Loc : Type (max u₁ u₂) := MonoidalActionCategory S (S × X)

variable (S X) in
/-- The projection $`S^{-1}X \to \langle S, S\rangle`, $`(s, x) \mapsto s`, induced by the
left-linear first projection {lean}`S × X ⥤ S`. -/
@[expose, implicit_reducible]
def locProj : Loc S X ⥤ MonoidalActionCategory S S :=
  (CategoryTheory.Prod.fst S X).mapMonoidalActionCategory

/-- The projection $`S^{-1}X \to \langle S, S\rangle` sends $`(s, x)` to $`s`. -/
@[simp]
lemma locProj_obj (x : Loc S X) : (locProj S X).obj x = ⟨x.of.1⟩ :=
  rfl

/-- The projection $`S^{-1}X \to \langle S, S\rangle` sends the morphism represented by
$`(t, \varphi)` to the morphism represented by {lean}`(t, φ.1)`. -/
@[simp]
lemma locProj_map_homMk {x y : Loc S X} (t : S) (φ : t ⊙ₗ x.of ⟶ y.of) :
    (locProj S X).map (homMk t φ) = homMk (x := ⟨x.of.1⟩) (y := ⟨y.of.1⟩) t φ.1 :=
  congrArg (homMk t) (Category.id_comp φ.1)

/-- Two translation arrows of $`S^{-1}X` represent the same morphism exactly when an isomorphism
$`e : s \cong t` carries one to the other in both factors. -/
lemma loc_homMk_eq_homMk_iff {x y : Loc S X} {s t : S} (φ : s ⊙ₗ x.of ⟶ y.of)
    (ψ : t ⊙ₗ x.of ⟶ y.of) :
    homMk s φ = homMk t ψ ↔
      ∃ e : s ≅ t, e.hom ▷ x.of.1 ≫ ψ.1 = φ.1 ∧ e.hom ⊵ₗ x.of.2 ≫ ψ.2 = φ.2 := by
  rw [homMk_eq_homMk_iff]
  exact exists_congr fun e ↦ ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h ↦ Prod.hom_ext h.1 h.2⟩

variable (X) in
/-- For an object {lean}`s` of {lean}`S`, the functor $`X \to S^{-1}X` sending $`x` to $`(s, x)` and
a morphism to its translation by the unit. For $`s = 𝟙_S` this is the inclusion of {lean}`X` in
$`S^{-1}X`. -/
@[expose, implicit_reducible]
def toLoc (s : S) : X ⥤ Loc S X :=
  ((Functor.const X).obj s).prod' (𝟭 X) ⋙ inclusion S (S × X)

/-- The functor $`X \to S^{-1}X` for {lean}`s` sends {lean}`x` to $`(s, x)`. -/
@[simp]
lemma toLoc_obj (s : S) (x : X) : (toLoc X s).obj x = ⟨(s, x)⟩ :=
  rfl

/-- The functor $`X \to S^{-1}X` for {lean}`s` sends a morphism {lean}`f` to the translation by the
unit of the morphism {lean}`(𝟙 s, f)` of $`S \times X`. -/
lemma toLoc_map (s : S) {x y : X} (f : x ⟶ y) :
    (toLoc X s).map f = (inclusion S (S × X)).map (Prod.mkHom (𝟙 s) f) :=
  rfl

end Loc

end TauCeti.MonoidalActionCategory
