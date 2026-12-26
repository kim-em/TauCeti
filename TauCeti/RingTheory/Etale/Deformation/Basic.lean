/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.Smooth.Lifting
import scripts.DocRoles

set_option doc.verso true

/-!
# Marked étale deformations

An {forward (full := TauCeti.EtaleDeformation)}`EtaleDeformation` packages an étale lift to $`B` of
a prescribed algebra over $`B / I`, together with an identification of the special fibre. The
marking can be changed without changing the lift. The special fibre of such a lift is étale, and
conversely every étale $`B / I`-algebra has a marked étale deformation, for every ideal $`I`
({forward}`TauCeti.EtaleDeformation.nonempty`).

{forward}`AlgEquiv.reduceMap` sends maps of lifts to maps of the marked fibres. It preserves
identities and composition ({forward}`AlgEquiv.reduceMap_id` and {forward}`AlgEquiv.reduceMap_comp`)
and transports maps along changes of markings; {forward}`AlgEquiv.reduceEquiv` is its version for
isomorphisms of lifts. This makes it possible to impose compatibility with prescribed fibre maps in
a system of étale lifts. Maps from a lift to the reduction $`C / I C` of a $`B`-algebra $`C` are the
maps from the marked fibre to $`(B / I) \otimes_{B} C`
({forward}`TauCeti.EtaleDeformation.quotientHomEquiv`); on reductions of maps it is
{forward}`AlgEquiv.reduceMap`. See [Stacks Project, Tag
04D1](https://stacks.math.columbia.edu/tag/04D1).
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u

variable {B : Type u} [CommRing B]

/-- A marked étale deformation of a $`B / I`-algebra {lean}`D` is an étale {lean}`B`-algebra
with a specified $`B / I`-algebra equivalence from its base change to {lean}`D`.
See [Stacks Project, Tag 04D1](https://stacks.math.columbia.edu/tag/04D1). -/
structure EtaleDeformation (I : Ideal B) (D : Type*) [CommRing D] [Algebra (B ⧸ I) D] where
  /-- The carrier of the étale lift. -/
  carrier : Type*
  [instCommRing : CommRing carrier]
  [instAlgebra : Algebra B carrier]
  [instEtale : Algebra.Etale B carrier]
  /-- The marking identifies the base change of the lift with the prescribed fibre {lean}`D`. -/
  marking : (B ⧸ I) ⊗[B] carrier ≃ₐ[B ⧸ I] D

namespace EtaleDeformation

attribute [instance] instCommRing instAlgebra instEtale

variable {I : Ideal B}

/-- The marked special fibre {lean}`D` of an étale deformation is étale over $`B / I`. -/
theorem etale_fiber {D : Type*} [CommRing D] [Algebra (B ⧸ I) D]
    (X : EtaleDeformation I D) : Algebra.Etale (B ⧸ I) D :=
  Algebra.Etale.of_equiv X.marking

variable (I) in
/-- *Existence of marked étale deformations.* Every étale $`B / I`-algebra {lean}`D` has a marked
étale deformation, with lift in the universe of {lean}`B`. Nothing is assumed of the ideal
{lean}`I`. The lift is not unique: over $`B = \mathbb{Z}[t]` and $`I = (t)`, both {lean}`B` and
$`B[1 / (1 - t)]` lift $`\mathbb{Z}`, and they are not isomorphic as {lean}`B`-algebras. -/
@[stacks 04D1]
theorem nonempty (D : Type*) [CommRing D] [Algebra (B ⧸ I) D] [Algebra.Etale (B ⧸ I) D] :
    Nonempty (EtaleDeformation.{u, _, u} I D) := by
  obtain ⟨E, _, _, _, ⟨e⟩⟩ := Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective B (B ⧸ I) D
    Ideal.Quotient.mk_surjective
  exact ⟨⟨E, e⟩⟩

/-- Change the prescribed fibre of an étale deformation along an equivalence {lean}`e`,
keeping the same lift and its {lean}`B`-algebra structure. -/
abbrev remark {D D' : Type*} [CommRing D] [CommRing D']
    [Algebra (B ⧸ I) D] [Algebra (B ⧸ I) D']
    (X : EtaleDeformation I D) (e : D ≃ₐ[B ⧸ I] D') : EtaleDeformation I D' where
  carrier := X.carrier
  marking := X.marking.trans e

/-- The marking after {name}`remark` is the old marking followed by {lean}`e`. -/
@[simp]
theorem remark_marking {D D' : Type*} [CommRing D] [CommRing D']
    [Algebra (B ⧸ I) D] [Algebra (B ⧸ I) D']
    (X : EtaleDeformation I D) (e : D ≃ₐ[B ⧸ I] D') :
    (X.remark e).marking = X.marking.trans e :=
  rfl

end EtaleDeformation

end TauCeti

namespace AlgEquiv

variable {B A : Type*} [CommSemiring B] [CommSemiring A] [Algebra B A]
  {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂] [Algebra B E₁] [Algebra B E₂]
  {D₁ D₂ : Type*} [Semiring D₁] [Semiring D₂] [Algebra A D₁] [Algebra A D₂]

/-- Base change a {lean}`B`-algebra map {lean}`f` to {lean}`A` and transport it along the source and
target markings {lean}`e₁` and {lean}`e₂`. For $`A = B / I` this is reduction modulo $`I`. -/
def reduceMap (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂) (f : E₁ →ₐ[B] E₂) : D₁ →ₐ[A] D₂ :=
  e₁.arrowCongr e₂ (Algebra.TensorProduct.lTensor A f)

/-- On an element {lean}`x`, use the inverse source marking, the base-changed map {lean}`f`,
and then the target marking. -/
@[simp]
theorem reduceMap_apply (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁)
    (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂) (f : E₁ →ₐ[B] E₂) (x : D₁) :
    e₁.reduceMap e₂ f x = e₂ (Algebra.TensorProduct.lTensor (S := A) A f (e₁.symm x)) := by
  rw [reduceMap]
  simp only [arrowCongr_apply, AlgHom.comp_apply, coe_toAlgHom]

/-- With the same marking on both sides, the identity map reduces to the identity. -/
@[simp]
theorem reduceMap_id (e : A ⊗[B] E₁ ≃ₐ[A] D₁) :
    e.reduceMap e (AlgHom.id B E₁) = AlgHom.id A D₁ := by
  ext x
  simp only [reduceMap_apply, Algebra.TensorProduct.map_id, AlgHom.id_apply, apply_symm_apply]

/-- Reduction commutes with composition when the intermediate marking agrees. -/
theorem reduceMap_comp {E₃ D₃ : Type*} [Semiring E₃] [Algebra B E₃]
    [Semiring D₃] [Algebra A D₃]
    (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (e₃ : A ⊗[B] E₃ ≃ₐ[A] D₃) (f : E₁ →ₐ[B] E₂) (g : E₂ →ₐ[B] E₃) :
    e₁.reduceMap e₃ (g.comp f) = (e₂.reduceMap e₃ g).comp (e₁.reduceMap e₂ f) := by
  rw [reduceMap, reduceMap, reduceMap]
  simp only [Algebra.TensorProduct.map_id_comp]
  exact arrowCongr_comp e₁ e₂ e₃ _ _

/-- Changing the source marking along {lean}`e` precomposes the reduced map with {lean}`e.symm`. -/
@[simp]
theorem reduceMap_trans_left {D₁' : Type*} [Semiring D₁'] [Algebra A D₁']
    (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e : D₁ ≃ₐ[A] D₁')
    (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂) (f : E₁ →ₐ[B] E₂) :
    (e₁.trans e).reduceMap e₂ f = (e₁.reduceMap e₂ f).comp e.symm.toAlgHom := by
  ext x
  simp only [reduceMap_apply, AlgHom.comp_apply, coe_toAlgHom, symm_trans_apply]

/-- Changing the target marking along {lean}`e` postcomposes the reduced map with {lean}`e`. -/
@[simp]
theorem reduceMap_trans_right {D₂' : Type*} [Semiring D₂'] [Algebra A D₂']
    (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (e : D₂ ≃ₐ[A] D₂') (f : E₁ →ₐ[B] E₂) :
    e₁.reduceMap (e₂.trans e) f = e.toAlgHom.comp (e₁.reduceMap e₂ f) := by
  ext x
  simp only [reduceMap_apply, AlgHom.comp_apply, coe_toAlgHom, trans_apply]

section ReduceEquiv

variable {E₃ D₃ : Type*} [Semiring E₃] [Algebra B E₃] [Semiring D₃] [Algebra A D₃]

/-- Base change a {lean}`B`-algebra isomorphism {lean}`f` to {lean}`A` and transport it along the
source and target markings {lean}`e₁` and {lean}`e₂`: the isomorphism whose underlying map is
{lean}`e₁.reduceMap e₂ f` ({forward}`AlgEquiv.toAlgHom_reduceEquiv`). -/
def reduceEquiv (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂) (f : E₁ ≃ₐ[B] E₂) :
    D₁ ≃ₐ[A] D₂ :=
  e₁.symm.trans ((Algebra.TensorProduct.congr AlgEquiv.refl f).trans e₂)

/-- On an element {lean}`x`, use the inverse source marking, the base-changed isomorphism {lean}`f`,
and then the target marking. -/
@[simp]
theorem reduceEquiv_apply (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (f : E₁ ≃ₐ[B] E₂) (x : D₁) :
    e₁.reduceEquiv e₂ f x = e₂ (Algebra.TensorProduct.lTensor (S := A) A f (e₁.symm x)) := by
  simp [reduceEquiv, Algebra.TensorProduct.congr_apply]

/-- The underlying map of {name}`reduceEquiv` is {name}`reduceMap`. -/
@[simp]
theorem toAlgHom_reduceEquiv (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (f : E₁ ≃ₐ[B] E₂) : (e₁.reduceEquiv e₂ f : D₁ →ₐ[A] D₂) = e₁.reduceMap e₂ f := by
  ext x
  rw [coe_toAlgHom, reduceEquiv_apply, reduceMap_apply]

/-- With the same marking on both sides, the identity isomorphism reduces to the identity. -/
@[simp]
theorem reduceEquiv_refl (e : A ⊗[B] E₁ ≃ₐ[A] D₁) :
    e.reduceEquiv e AlgEquiv.refl = AlgEquiv.refl := by
  ext x
  simp

/-- The inverse of a reduced isomorphism is the reduction of the inverse. -/
@[simp]
theorem reduceEquiv_symm (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (f : E₁ ≃ₐ[B] E₂) : (e₁.reduceEquiv e₂ f).symm = e₂.reduceEquiv e₁ f.symm := by
  ext x
  simp [reduceEquiv]

/-- Reduction commutes with composition of isomorphisms when the intermediate marking agrees. -/
theorem reduceEquiv_trans (e₁ : A ⊗[B] E₁ ≃ₐ[A] D₁) (e₂ : A ⊗[B] E₂ ≃ₐ[A] D₂)
    (e₃ : A ⊗[B] E₃ ≃ₐ[A] D₃) (f : E₁ ≃ₐ[B] E₂) (g : E₂ ≃ₐ[B] E₃) :
    e₁.reduceEquiv e₃ (f.trans g) = (e₁.reduceEquiv e₂ f).trans (e₂.reduceEquiv e₃ g) := by
  ext x
  obtain ⟨t, rfl⟩ := e₁.surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a y => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

end ReduceEquiv

end AlgEquiv

namespace TauCeti.EtaleDeformation

variable {B : Type*} [CommRing B] {I : Ideal B} {D : Type*} [CommRing D] [Algebra (B ⧸ I) D]
  (L : EtaleDeformation I D) (C : Type*) [CommRing C] [Algebra B C]

/-- For a {lean}`B`-algebra {lean}`C`, the bijection between {lean}`B`-algebra maps from the lift of
{lean}`L` to the reduction $`C / I C` and $`B / I`-algebra maps $`D \to (B / I) \otimes_{B} C`, by
base change along $`B \to B / I` followed by the marking. The reduction of a map $`h` to {lean}`C`
goes to $`\operatorname{reduceMap}(h)`
({forward}`TauCeti.EtaleDeformation.quotientHomEquiv_mkₐ_comp`). -/
noncomputable def quotientHomEquiv :
    (L.carrier →ₐ[B] C ⧸ I.map (algebraMap B C)) ≃ (D →ₐ[B ⧸ I] (B ⧸ I) ⊗[B] C) :=
  (AlgEquiv.refl.arrowCongr
      ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).restrictScalars B)).trans <|
    (Algebra.TensorProduct.liftEquivRight B (B ⧸ I) L.carrier ((B ⧸ I) ⊗[B] C)).trans <|
    L.marking.arrowCongr AlgEquiv.refl

/-- The map of fibres corresponding to $`\varphi : E \to C / I C`, on the image of $`b \otimes x`
under the marking. -/
@[simp]
theorem quotientHomEquiv_marking_tmul (φ : L.carrier →ₐ[B] C ⧸ I.map (algebraMap B C))
    (b : B ⧸ I) (x : L.carrier) :
    L.quotientHomEquiv C φ (L.marking (b ⊗ₜ x)) =
      b ⊗ₜ[B] 1 * Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I (φ x) := by
  simp [quotientHomEquiv]

/-- On the reduction of a map $`h : E \to C` modulo $`I C`, {name}`quotientHomEquiv` is
$`\operatorname{reduceMap}(h)`. -/
@[simp]
theorem quotientHomEquiv_mkₐ_comp (h : L.carrier →ₐ[B] C) :
    L.quotientHomEquiv C ((Ideal.Quotient.mkₐ B (I.map (algebraMap B C))).comp h) =
      L.marking.reduceMap AlgEquiv.refl h := by
  ext d
  obtain ⟨t, rfl⟩ := L.marking.surjective d
  induction t using TensorProduct.inductionOn with
  | tmul b x => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

end TauCeti.EtaleDeformation
