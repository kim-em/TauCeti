/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Action categories of discrete monoidal categories

Let the discrete monoidal category {forward_lean (ns := CategoryTheory)}`Discrete M` of a monoid
$`M` act on the left on a discrete category {forward_lean (ns := CategoryTheory)}`Discrete α`. A
morphism of the action category
$`\langle \operatorname{Discrete}(M), \operatorname{Discrete}(\alpha) \rangle` is determined by the
object of {forward_lean (ns := CategoryTheory)}`Discrete M` translating its source
({forward}`TauCeti.MonoidalActionCategory.homMk_eq_homMk_iff_of_discrete`). If $`M` acts on
$`\alpha` by the action that $`\odot_l` induces on objects,
$`\langle m\rangle \odot_l \langle a\rangle = \langle m \cdot a\rangle`, then
$`\langle \operatorname{Discrete}(M), \operatorname{Discrete}(\alpha) \rangle` is isomorphic to
Mathlib's action category $`\operatorname{ActionCategory}(M, \alpha)`, in which a morphism
$`a \longrightarrow b` is an element $`m` with $`m \cdot a = b`
({forward}`TauCeti.MonoidalActionCategory.actionCategoryEquivalence`, an equivalence whose unit and
counit are identities). A translation arrow
$`\langle m\rangle \odot_l \langle a\rangle \longrightarrow \langle b\rangle` corresponds to the
element $`m`, and on both sides the composite of $`m` followed by $`n` is $`n \cdot m`.

For the trivial monoidal category {forward_lean (ns := CategoryTheory)}`Discrete PUnit` acting on
any category $`X`, the inclusion
$`X \longrightarrow \langle \operatorname{Discrete}(\operatorname{PUnit}), X \rangle` is an
equivalence.

If $`M` is right cancellative, then the action category of
{forward_lean (ns := CategoryTheory)}`Discrete M` acting on itself by tensoring is thin. For the
monoid $`\mathbb{N}` under addition, written as
{forward_lean (ns := CategoryTheory)}`Discrete (Multiplicative ℕ)`, it is the poset $`\mathbb{N}`
({forward}`TauCeti.MonoidalActionCategory.multiplicativeNatEquivalence`): there is a morphism
$`m \longrightarrow n` exactly when $`m \le n`, so it is not the discrete category $`\mathbb{N}`.
Its classifying space is contractible since
{forward_lean (ns := CategoryTheory)}`Discrete (Multiplicative ℕ)` is a groupoid, so that $`0` is
initial ({name}`TauCeti.MonoidalActionCategory.isInitialUnit`).

## Main definitions

* {forward}`TauCeti.MonoidalActionCategory.actionCategoryEquivalence`: the isomorphism of categories
  $`\langle \operatorname{Discrete}(M), \operatorname{Discrete}(\alpha) \rangle \simeq \operatorname{ActionCategory}(M, \alpha)`,
  as an equivalence with identity unit and counit.
* {forward}`TauCeti.MonoidalActionCategory.multiplicativeNatEquivalence`: the isomorphism of the
  action category of $`\mathbb{N}` acting on itself by addition with the poset $`\mathbb{N}`.

## Main results

* {forward}`TauCeti.MonoidalActionCategory.homMk_eq_homMk_iff_of_discrete`: a morphism of
  $`\langle \operatorname{Discrete}(M), \operatorname{Discrete}(\alpha) \rangle` is determined by
  the translating object.
* {forward}`TauCeti.MonoidalActionCategory.nonempty_hom_multiplicativeNat_iff`: in the action
  category of $`\mathbb{N}` acting on itself by addition, there is a morphism $`m \longrightarrow n`
  exactly when $`m \le n`.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.7, p. IV.41.
-/

public section

universe u v

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti.MonoidalActionCategory

variable {M : Type u} [Monoid M]

section Discrete

variable {α : Type v} [MonoidalLeftAction (Discrete M) (Discrete α)]

/-- In the action category of {lean}`Discrete M` acting on a discrete category, two translation
arrows represent the same morphism exactly when they translate by the same object. -/
lemma homMk_eq_homMk_iff_of_discrete {x y : MonoidalActionCategory (Discrete M) (Discrete α)}
    {s t : Discrete M} (φ : s ⊙ₗ x.of ⟶ y.of) (ψ : t ⊙ₗ x.of ⟶ y.of) :
    homMk s φ = homMk t ψ ↔ s = t :=
  (homMk_eq_homMk_iff φ ψ).trans
    ⟨fun ⟨e, _⟩ ↦ Discrete.ext (Discrete.eq_of_hom e.hom),
      fun hst ↦ ⟨eqToIso hst, Subsingleton.elim _ _⟩⟩

section ActionCategory

variable [MulAction M α]
  (h : ∀ (m : M) (a : α), ((⟨m⟩ : Discrete M) ⊙ₗ (⟨a⟩ : Discrete α)).as = m • a)

/-- The action category of {lean}`Discrete M` acting on {lean}`Discrete α` is isomorphic to
Mathlib's action category {lean}`ActionCategory M α`. The functor sends the object
$`\langle a\rangle` to $`a` and the morphism represented by a translation arrow
$`\langle m\rangle \odot_l \langle a\rangle \longrightarrow \langle b\rangle` to $`m`; its inverse
sends a morphism $`m : a \longrightarrow b`, where $`m \cdot a = b`, to the morphism represented by
$`\langle m\rangle \odot_l \langle a\rangle \longrightarrow \langle b\rangle`. The unit and counit
are identities. -/
def actionCategoryEquivalence :
    MonoidalActionCategory (Discrete M) (Discrete α) ≌ ActionCategory M α where
  functor :=
    { obj x := (x.of.as : ActionCategory M α)
      map {x y} := homLift (fun s φ ↦ Functor.Elements.homMk s.as
          ((h s.as x.of.as).symm.trans (Discrete.eq_of_hom φ)))
        fun _ _ e _ ↦ Functor.Elements.Hom.ext (Discrete.eq_of_hom e.hom)
      map_id _ := Functor.Elements.Hom.ext (by simp [id_eq_homMk])
      map_comp f g := by
        induction f using hom_induction with | homMk s φ => ?_
        induction g using hom_induction with | homMk t ψ => ?_
        exact Functor.Elements.Hom.ext (by simp) }
  inverse :=
    { obj x := ⟨⟨x.val⟩⟩
      map f := homMk ⟨f.hom⟩ (eqToHom (Discrete.ext ((h _ _).trans f.map_val)))
      map_id _ := by
        rw [id_eq_homMk]
        exact (homMk_eq_homMk_iff_of_discrete _ _).2 (Discrete.ext (by simp))
      map_comp _ _ := by
        rw [homMk_comp_homMk]
        exact (homMk_eq_homMk_iff_of_discrete _ _).2 (Discrete.ext (by simp)) }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    induction f using hom_induction with
    | homMk s φ => simp [homMk_eq_homMk_iff_of_discrete]
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Functor.Elements.Hom.ext (by simp)
  functor_unitIso_comp _ := Functor.Elements.Hom.ext (by simp [id_eq_homMk])

/-- The equivalence {name}`actionCategoryEquivalence` sends the object $`\langle a\rangle` to the
element $`a`. -/
@[simp]
lemma actionCategoryEquivalence_functor_obj
    (x : MonoidalActionCategory (Discrete M) (Discrete α)) :
    (actionCategoryEquivalence h).functor.obj x = (x.of.as : ActionCategory M α) :=
  (rfl)

/-- The equivalence {name}`actionCategoryEquivalence` sends the morphism represented by a
translation arrow $`\langle m\rangle \odot_l \langle a\rangle \longrightarrow \langle b\rangle` to
$`m`. -/
@[simp]
lemma actionCategoryEquivalence_functor_map_homMk
    {x y : MonoidalActionCategory (Discrete M) (Discrete α)} (s : Discrete M)
    (φ : s ⊙ₗ x.of ⟶ y.of) :
    ((actionCategoryEquivalence h).functor.map (homMk s φ)).hom = s.as :=
  congrArg Functor.Elements.Hom.hom (homLift_homMk _ _ s φ)

/-- The inverse of {name}`actionCategoryEquivalence` sends an element $`a` to the object
$`\langle a\rangle`. -/
@[simp]
lemma actionCategoryEquivalence_inverse_obj (x : ActionCategory M α) :
    (actionCategoryEquivalence h).inverse.obj x = ⟨⟨x.val⟩⟩ :=
  (rfl)

/-- The inverse of {name}`actionCategoryEquivalence` sends a morphism $`m : a \longrightarrow b` to
the morphism represented by the translation arrow
$`\langle m\rangle \odot_l \langle a\rangle \longrightarrow \langle b\rangle`. -/
@[simp]
lemma actionCategoryEquivalence_inverse_map {x y : ActionCategory M α} (f : x ⟶ y) :
    (actionCategoryEquivalence h).inverse.map f = homMk ⟨f.hom⟩ (eqToHom (by
      rw [actionCategoryEquivalence_inverse_obj, actionCategoryEquivalence_inverse_obj]
      exact Discrete.ext ((h _ _).trans f.map_val))) :=
  (rfl)

end ActionCategory

end Discrete

/-- The trivial monoidal category acting on {lean}`X`: the inclusion
$`X \longrightarrow \langle \operatorname{Discrete}(\operatorname{PUnit}), X \rangle` is an
equivalence of categories. -/
instance {X : Type*} [Category* X] [MonoidalLeftAction (Discrete PUnit) X] :
    (inclusion (Discrete PUnit) X).IsEquivalence :=
  isEquivalence_inclusion fun _ ↦ ⟨eqToIso (Subsingleton.elim _ _)⟩

section SelfAction

/-- If the monoid {lean}`M` is right cancellative, then the action category of {lean}`Discrete M`
acting on itself by tensoring is thin: a translation arrow
$`\langle m\rangle \otimes \langle a\rangle \longrightarrow \langle b\rangle` forces
$`m \cdot a = b`, which determines $`m`. -/
instance [IsRightCancelMul M] :
    Quiver.IsThin (MonoidalActionCategory (Discrete M) (Discrete M)) :=
  fun _ _ ↦ ⟨fun f g ↦ by
    induction f using hom_induction with | homMk s φ => ?_
    induction g using hom_induction with | homMk t ψ => ?_
    refine (homMk_eq_homMk_iff_of_discrete _ _).2 (Discrete.ext ?_)
    have hs := Discrete.eq_of_hom φ
    have ht := Discrete.eq_of_hom ψ
    simp only [selfLeftAction_actionObj, Discrete.monoidal_tensorObj_as] at hs ht
    exact mul_right_cancel (hs.trans ht.symm)⟩

/-- In the action category of the monoid $`\mathbb{N}` under addition acting on itself, a morphism
$`x \longrightarrow y` shows $`x \le y`. -/
private lemma toAdd_le_toAdd_of_hom {x y : MonoidalActionCategory (Discrete (Multiplicative ℕ))
    (Discrete (Multiplicative ℕ))} (f : x ⟶ y) : x.of.as.toAdd ≤ y.of.as.toAdd := by
  induction f using hom_induction with
  | homMk s φ =>
    have := congrArg Multiplicative.toAdd (Discrete.eq_of_hom φ)
    simp only [selfLeftAction_actionObj, Discrete.monoidal_tensorObj_as, toAdd_mul] at this
    omega

/-- The action category of the monoid $`\mathbb{N}` under addition acting on itself is isomorphic to
the poset $`\mathbb{N}`: the equivalence sends the object $`n` to $`n`, and its unit and counit are
identities. A morphism $`m \longrightarrow n` with $`m \le n` is represented by translation by
$`n - m`. -/
def multiplicativeNatEquivalence :
    MonoidalActionCategory (Discrete (Multiplicative ℕ)) (Discrete (Multiplicative ℕ)) ≌ ℕ where
  functor :=
    { obj x := x.of.as.toAdd
      map f := homOfLE (toAdd_le_toAdd_of_hom f) }
  inverse :=
    { obj n := ⟨⟨.ofAdd n⟩⟩
      map {m n} f := homMk ⟨.ofAdd (n - m)⟩
        (eqToHom (Discrete.ext (congrArg Multiplicative.ofAdd (Nat.sub_add_cancel (leOfHom f)))))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Subsingleton.elim _ _
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The equivalence {name}`multiplicativeNatEquivalence` sends the object $`n` to $`n`. -/
@[simp]
lemma multiplicativeNatEquivalence_functor_obj
    (x : MonoidalActionCategory (Discrete (Multiplicative ℕ)) (Discrete (Multiplicative ℕ))) :
    multiplicativeNatEquivalence.functor.obj x = x.of.as.toAdd :=
  (rfl)

/-- The inverse of {name}`multiplicativeNatEquivalence` sends {lean}`n` to the object {lean}`n`. -/
@[simp]
lemma multiplicativeNatEquivalence_inverse_obj (n : ℕ) :
    multiplicativeNatEquivalence.inverse.obj n = ⟨⟨.ofAdd n⟩⟩ :=
  (rfl)

/-- The inverse of {name}`multiplicativeNatEquivalence` sends the morphism $`m \longrightarrow n` of
the poset $`\mathbb{N}` to the morphism represented by translation by $`n - m`. -/
@[simp]
lemma multiplicativeNatEquivalence_inverse_map {m n : ℕ} (f : m ⟶ n) :
    multiplicativeNatEquivalence.inverse.map f = homMk ⟨.ofAdd (n - m)⟩ (eqToHom (by
      rw [multiplicativeNatEquivalence_inverse_obj, multiplicativeNatEquivalence_inverse_obj]
      exact Discrete.ext (congrArg Multiplicative.ofAdd (Nat.sub_add_cancel (leOfHom f))))) :=
  (rfl)

/-- In the action category of the monoid $`\mathbb{N}` under addition acting on itself, there is a
morphism $`m \longrightarrow n` exactly when $`m \le n`; so it is not the discrete category
$`\mathbb{N}`. -/
theorem nonempty_hom_multiplicativeNat_iff (m n : ℕ) :
    Nonempty ((⟨⟨.ofAdd m⟩⟩ : MonoidalActionCategory (Discrete (Multiplicative ℕ))
      (Discrete (Multiplicative ℕ))) ⟶ ⟨⟨.ofAdd n⟩⟩) ↔ m ≤ n :=
  ⟨fun ⟨f⟩ ↦ toAdd_le_toAdd_of_hom f,
    fun hmn ↦ ⟨multiplicativeNatEquivalence.inverse.map (homOfLE hmn)⟩⟩

end SelfAction

end TauCeti.MonoidalActionCategory
