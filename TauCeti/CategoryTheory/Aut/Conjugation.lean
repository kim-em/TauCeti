/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.GroupTheory.GroupAction.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation of automorphisms along isomorphisms

An isomorphism $`e : x \cong y` conjugates $`\operatorname{Aut} x` onto $`\operatorname{Aut} y`
(Mathlib's {name (full := CategoryTheory.Aut.autMulEquivOfIso)}`Aut.autMulEquivOfIso`). This file
records how this conjugation depends on $`e`. When $`\operatorname{Aut} x` is commutative, it does
not depend on $`e` at all
({forward (full := CategoryTheory.Aut.autMulEquivOfIso_eq_of_commute)}`Aut.autMulEquivOfIso_eq_of_commute`):
two isomorphisms $`x \cong y` differ by an automorphism of $`x`, whose inner conjugation is trivial.
This is the first part of the Stacks Project, Lemma 8.11.8 (tag 0CJY): the automorphism groups of a
gerbe with abelian inertia are identified with each other independently of the chosen object
isomorphisms. Without commutativity the statement fails: in {lean}`Fin 3`, conjugation by the
identity and by the transposition {lean}`Equiv.swap (0 : Fin 3) 1` differ on the transposition
{lean}`Equiv.swap (1 : Fin 3) 2`.

Conjugation is compatible with composition of isomorphisms
({forward (full := CategoryTheory.Aut.autMulEquivOfIso_trans)}`Aut.autMulEquivOfIso_trans`) and with
every functor
({forward (full := CategoryTheory.Functor.mapAut_autMulEquivOfIso)}`Functor.mapAut_autMulEquivOfIso`),
and conjugates of automorphisms related by isomorphisms $`c : x_1 \cong x_2`, $`d : y_1 \cong y_2`
stay related, whatever isomorphisms $`x_1 \cong y_1` and $`x_2 \cong y_2` are used
({forward (full := CategoryTheory.Aut.autMulEquivOfIso_hom_comp_of_commute)}`Aut.autMulEquivOfIso_hom_comp_of_commute`),
again when $`\operatorname{Aut} x_1` is commutative.

The automorphisms of $`x` also act on its endomorphisms by conjugation,
$`e \cdot \theta = e \theta e^{-1}` ({forward}`CategoryTheory.Aut.conjMulAction`, enabled as a local
instance), and the stabilizer of $`\theta` consists of the automorphisms commuting with $`\theta`
({forward}`CategoryTheory.Aut.mem_stabilizer_conj_iff`).

## Main declarations

* {forward}`CategoryTheory.Aut.autMulEquivOfIso_eq_of_commute`: conjugation does not depend on the
  isomorphism when $`\operatorname{Aut} x` is commutative.
* {forward}`CategoryTheory.Aut.autMulEquivOfIso_eq_conjAut`: agreement with Mathlib's
  {name (full := CategoryTheory.Iso.conjAut)}`Iso.conjAut`.
* {forward}`CategoryTheory.Aut.autMulEquivOfIso_trans`,
  {forward}`CategoryTheory.Aut.autMulEquivOfIso_refl`: composition and identity, from the
  corresponding facts for {name (full := CategoryTheory.Iso.conjAut)}`Iso.conjAut`.
* {forward}`CategoryTheory.Functor.mapAut_autMulEquivOfIso`: compatibility with a functor.
* {forward}`CategoryTheory.Functor.mapAut_eq_autMulEquivOfIso_app`: a natural isomorphism of
  functors conjugates their actions on automorphisms.
* {forward}`CategoryTheory.Aut.autMulEquivOfIso_hom_comp_of_commute`: conjugates of related
  automorphisms are related.
* {forward}`CategoryTheory.Aut.conjMulAction`: the action of $`\operatorname{Aut} x` on
  $`\operatorname{End} x` by conjugation.
* {forward}`CategoryTheory.Aut.mem_stabilizer_conj_iff`: the stabilizer of an endomorphism under
  conjugation is its centralizer.

## References

* [The Stacks Project, Lemma 8.11.8 (0CJY)](https://stacks.math.columbia.edu/tag/0CJY)
-/

public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace Aut

variable {x y z : C}

/-- Mathlib's two conjugations along an isomorphism, {name}`Aut.autMulEquivOfIso` and
{name}`Iso.conjAut`, agree. -/
theorem autMulEquivOfIso_eq_conjAut (e : x ≅ y) : autMulEquivOfIso e = e.conjAut :=
  MulEquiv.ext fun a ↦ Aut.ext (by rw [Iso.conjAut_apply, autMulEquivOfIso_apply_asIso])

/-- Conjugation along the identity is the identity. -/
@[simp]
theorem autMulEquivOfIso_refl (x : C) : autMulEquivOfIso (Iso.refl x) = MulEquiv.refl _ := by
  refine MulEquiv.ext fun a ↦ Aut.ext (Iso.ext ?_)
  simp

/-- Conjugation along a composite of isomorphisms is the composite of the conjugations. -/
@[simp]
theorem autMulEquivOfIso_trans (e : x ≅ y) (d : y ≅ z) :
    autMulEquivOfIso (e ≪≫ d) = (autMulEquivOfIso e).trans (autMulEquivOfIso d) := by
  simp only [autMulEquivOfIso_eq_conjAut]
  exact MulEquiv.ext fun a ↦ Iso.trans_conjAut e d a

/-- Conjugation takes one automorphism to another exactly when their underlying morphisms
commute with the conjugating isomorphism. -/
theorem autMulEquivOfIso_eq_iff (e : x ≅ y) (a : Aut x) (b : Aut y) :
    autMulEquivOfIso e a = b ↔ a.asIso.hom ≫ e.hom = e.hom ≫ b.asIso.hom := by
  rw [Aut.ext_iff, Iso.ext_iff]
  simp only [autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.symm_hom]
  exact e.inv_comp_eq

/-- *Conjugation does not depend on the isomorphism* when {lean}`Aut x` is commutative: two
isomorphisms $`e e' : x \cong y` conjugate {lean}`Aut x` onto {lean}`Aut y` in the same way (the
first part of the Stacks Project, Lemma 8.11.8). -/
theorem autMulEquivOfIso_eq_of_commute (h : ∀ a b : Aut x, a * b = b * a) (e e' : x ≅ y) :
    autMulEquivOfIso e = autMulEquivOfIso e' := by
  refine MulEquiv.ext fun a ↦ Aut.ext (Iso.ext ?_)
  have hab := congrArg (fun b : Aut x ↦ b.asIso.hom) (h a (.of (e' ≪≫ e.symm)))
  simp only [mul_asIso, Iso.trans_hom, Iso.symm_hom, Category.assoc] at hab
  simp only [autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.symm_hom]
  rw [← cancel_epi e'.hom, ← cancel_mono e.inv]
  simpa using hab

/-- Conjugates of automorphisms related by isomorphisms stay related: if
$`a_1 \in \operatorname{Aut} x_1` and $`a_2 \in \operatorname{Aut} x_2` satisfy
$`a_1 \gg c = c \gg a_2` for $`c : x_1 \cong x_2`, then their conjugates along arbitrary
isomorphisms $`e_1 : x_1 \cong y_1` and $`e_2 : x_2 \cong y_2` satisfy the same relation with any
$`d : y_1 \cong y_2`, provided {lean}`Aut x₁` is commutative. No compatibility of {lean}`e₁`,
{lean}`e₂`, {lean}`c` and {lean}`d` is assumed. -/
theorem autMulEquivOfIso_hom_comp_of_commute {x₁ x₂ y₁ y₂ : C}
    (h : ∀ a b : Aut x₁, a * b = b * a) (c : x₁ ≅ x₂) (d : y₁ ≅ y₂) (e₁ : x₁ ≅ y₁)
    (e₂ : x₂ ≅ y₂) (a₁ : Aut x₁) (a₂ : Aut x₂) (ha : a₁.asIso.hom ≫ c.hom = c.hom ≫ a₂.asIso.hom) :
    (autMulEquivOfIso e₁ a₁).asIso.hom ≫ d.hom = d.hom ≫ (autMulEquivOfIso e₂ a₂).asIso.hom := by
  have key := congrArg (fun b : Aut y₂ ↦ b.asIso.hom)
    (DFunLike.congr_fun (autMulEquivOfIso_eq_of_commute h (e₁ ≪≫ d) (c ≪≫ e₂)) a₁)
  simp only [autMulEquivOfIso_apply_asIso, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom,
    Category.assoc, reassoc_of% ha, Iso.inv_hom_id_assoc] at key
  simp only [autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi d.inv, ← key]
  simp

/-- The automorphisms of {lean}`x` act on its endomorphisms by conjugation,
$`e \cdot \theta = e \theta e^{-1}`, which is {name}`Iso.conj` along $`e`. It is not a global
instance, since conjugation is only one of the natural actions of {lean}`Aut x` on {lean}`End x`;
enable it with {lit}`attribute [local instance]`. -/
@[instance_reducible]
def conjMulAction (x : C) : MulAction (Aut x) (End x) where
  smul e θ := e.asIso.conj θ
  one_smul θ := Iso.refl_conj θ
  mul_smul e f θ := Iso.trans_conj f.asIso e.asIso θ

attribute [local instance] conjMulAction

/-- Conjugation by an automorphism {lean}`e` is {name}`Iso.conj` along {lean}`e`. -/
@[simp]
theorem conj_smul_def (e : Aut x) (θ : End x) : e • θ = e.asIso.conj θ :=
  (rfl)

/-- An automorphism fixes an endomorphism {lean}`θ` under conjugation exactly when it commutes with
{lean}`θ`. -/
theorem mem_stabilizer_conj_iff {e : Aut x} {θ : End x} :
    e ∈ MulAction.stabilizer (Aut x) θ ↔ θ.asHom ≫ e.asIso.hom = e.asIso.hom ≫ θ.asHom := by
  rw [MulAction.mem_stabilizer_iff, conj_smul_def, End.ext_iff, Iso.conj_apply_asHom,
    Iso.inv_comp_eq]

end Aut

/-- Conjugation along an isomorphism commutes with every functor: {lean}`G` maps the conjugate of
{lean}`a` along {lean}`e` to the conjugate of {lean}`G.mapAut x a` along {lean}`G.mapIso e`. -/
theorem Functor.mapAut_autMulEquivOfIso (G : C ⥤ D) {x y : C} (e : x ≅ y) (a : Aut x) :
    G.mapAut y (Aut.autMulEquivOfIso e a) =
      Aut.autMulEquivOfIso (G.mapIso e) (G.mapAut x a) := by
  simp only [Aut.autMulEquivOfIso_eq_conjAut]
  exact Aut.ext (G.map_conjAut e a)

/-- A natural isomorphism $`\alpha : G \cong H` conjugates the action of {lean}`G` on automorphisms
to that of {lean}`H`: {lean}`H.mapAut y b` is the conjugate of {lean}`G.mapAut y b` along
$`\alpha_y`. -/
theorem Functor.mapAut_eq_autMulEquivOfIso_app {G H : C ⥤ D} (α : G ≅ H) (y : C) (b : Aut y) :
    H.mapAut y b = Aut.autMulEquivOfIso (α.app y) (G.mapAut y b) :=
  Aut.ext (Iso.ext (by simp))

end CategoryTheory
