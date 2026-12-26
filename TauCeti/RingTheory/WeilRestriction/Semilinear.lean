/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WeilRestriction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear functoriality of the Weil restriction and induced Galois actions

Let $`B` be a finite projective $`A`-algebra and $`C`, $`D` arbitrary $`B`-algebras. Besides
$`B`-algebra homomorphisms, the Weil restriction is functorial in pairs $`(\sigma, \varphi)`
consisting of an $`A`-algebra automorphism $`\sigma` of $`B` and a ring homomorphism $`\varphi` from
$`C` to $`D` that is semilinear over $`\sigma`, in the sense that
$`\varphi (b \cdot c) = \sigma b \cdot \varphi c`. The induced $`A`-algebra homomorphism
$`\operatorname{WeilRestriction}(A, B, C) \to \operatorname{WeilRestriction}(A, B, D)`,
{forward}`TauCeti.Algebra.WeilRestriction.semilinearMap` applied to $`\sigma`, $`\varphi` and
$`h_\varphi`, acts on points by twisting: it sends a point $`y`, a $`B`-algebra homomorphism
$`D \to B \otimes_A T`, to its semilinear twist
{name}`AlgHom.semilinearTwist`, that is, to $`(\sigma^{-1} \otimes id) \circ y \circ \varphi`
({forward (full := TauCeti.Algebra.WeilRestriction.homEquiv_comp_semilinearMap_apply)}`WeilRestriction.homEquiv_comp_semilinearMap_apply`).
For $`\sigma = id` this is the usual functoriality
{name (full := TauCeti.Algebra.WeilRestriction.map)}`WeilRestriction.map`.

Consequently, an action of a group (or monoid) $`\Gamma` on $`B` by $`A`-algebra automorphisms
together with a compatible semilinear action on $`C` by ring automorphisms induces an action of
$`\Gamma` on the Weil restriction by $`A`-algebra automorphisms,
{forward (full := TauCeti.Algebra.WeilRestriction.inducedAction)}`WeilRestriction.inducedAction`,
even though $`\Gamma` does not act on $`C` by $`B`-algebra automorphisms. This is the action used
for the Weil restriction of a model $`\mathcal{X}'` over a Galois extension $`O'/O` of discrete
valuation rings whose Galois group acts semilinearly on $`\mathcal{X}'`: a point is fixed by
$`\gamma` exactly when the point of $`C` it classifies is $`\gamma`-equivariant
({forward (full := TauCeti.Algebra.WeilRestriction.comp_inducedAction_eq_iff)}`WeilRestriction.comp_inducedAction_eq_iff`),
which is the starting point of the fixed-point schemes of Edixhoven's tame descent.

## Main definitions

* {forward}`TauCeti.Algebra.WeilRestriction.semilinearMap` applied to σ, φ and hφ: the
  homomorphism of Weil restrictions induced by a ring homomorphism $`\varphi`
  semilinear over $`\sigma`.
* {forward}`TauCeti.Algebra.WeilRestriction.semilinearEquiv` applied to σ, φ and hφ: the
  isomorphism of Weil restrictions induced by a ring isomorphism semilinear over $`\sigma`.
* {forward}`TauCeti.Algebra.WeilRestriction.inducedAction` applied to ρB, ρC and h: the action of a
  monoid $`\Gamma` on $`\operatorname{WeilRestriction}(A, B, C)` induced by actions $`\rho_B` on
  $`B` and $`\rho_C` on $`C` that are compatible with the algebra map $`B \to C`.
* {forward}`TauCeti.Algebra.WeilRestriction.mulSemiringActionOfInduced` applied to ρB, ρC and h: the
  left {name}`MulSemiringAction` of $`\Gamma` on $`\operatorname{WeilRestriction}(A, B, C)` attached
  to {forward (full := TauCeti.Algebra.WeilRestriction.inducedAction)}`inducedAction`.

## Main results

* {forward}`TauCeti.Algebra.WeilRestriction.homEquiv_comp_semilinearMap_apply`: the effect of
  {forward (full := TauCeti.Algebra.WeilRestriction.semilinearMap)}`semilinearMap` on points.
* {forward}`TauCeti.Algebra.WeilRestriction.semilinearMap_refl`: for $`\sigma = id`,
  {forward (full := TauCeti.Algebra.WeilRestriction.semilinearMap)}`semilinearMap` is
  {forward_lean (ns := TauCeti.Algebra.WeilRestriction)}`map`.
* {forward}`TauCeti.Algebra.WeilRestriction.semilinearMap_comp`:
  {forward (full := TauCeti.Algebra.WeilRestriction.semilinearMap)}`semilinearMap` respects
  composition.
* {forward}`TauCeti.Algebra.WeilRestriction.homEquiv_comp_inducedAction_apply`: precomposition with
  the action of $`\gamma` sends a point $`y` to $`(\gamma^{-1} \otimes id) \circ y \circ \gamma`.
* {forward}`TauCeti.Algebra.WeilRestriction.comp_inducedAction_eq_iff`: a point is fixed by
  $`\gamma` if and only if the point it classifies is $`\gamma`-equivariant.
* {forward}`TauCeti.Algebra.WeilRestriction.smulCommClass_mulSemiringActionOfInduced` and
  {forward}`TauCeti.Algebra.WeilRestriction.toAlgHom_mulSemiringActionOfInduced`: $`A`-linearity and
  {name}`MulSemiringAction.toAlgHom` identification for
  {forward (full := TauCeti.Algebra.WeilRestriction.mulSemiringActionOfInduced)}`mulSemiringActionOfInduced`.

## References

* B. Edixhoven, _Néron models and tame ramification_, Compositio Math. 81 (1992), §2.4, p. 292.
* M. Kisin, G. Pappas, _Integral models of Shimura varieties with parahoric level structure_,
  Publ. Math. IHÉS 128 (2018), proof of Prop. 1.3.3 and Prop. 1.3.9, pp. 142–143.
-/

public noncomputable section

open Algebra TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable {A B C D E : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
  [Algebra A B] [Algebra B C] [Algebra B D] [Algebra B E]
  {T : Type*} [CommRing T] [Algebra A T]

section Semilinear

variable [Module.Finite A B] [Module.Projective A B]

/-- The *semilinear functoriality of the Weil restriction*: a ring homomorphism {lean}`φ : C →+* D`
that is semilinear over an {lean}`A`-algebra automorphism {lean}`σ` of {lean}`B`, in the sense that
$`\varphi (b \cdot c) = \sigma b \cdot \varphi c`, induces an {lean}`A`-algebra homomorphism of Weil
restrictions. On points it sends a point $`y`, a $`B`-algebra homomorphism
$`D \to B \otimes_A T`, to $`(\sigma^{-1} \otimes id) \circ y \circ \varphi`, see
{forward}`WeilRestriction.homEquiv_comp_semilinearMap_apply`. -/
def semilinearMap (σ : B ≃ₐ[A] B) (φ : C →+* D)
    (hφ : ∀ b, φ (algebraMap B C b) = algebraMap B D (σ b)) :
    WeilRestriction A B C →ₐ[A] WeilRestriction A B D :=
  (homEquiv A B C _).symm ((universalPoint A B D).semilinearTwist σ φ hφ)

/-- {lean}`WeilRestriction.semilinearMap σ φ hφ` classifies the twist
$`(\sigma^{-1} \otimes id) \circ u \circ \varphi` of the universal point $`u` of {lean}`D`. -/
theorem homEquiv_semilinearMap_apply (σ : B ≃ₐ[A] B) (φ : C →+* D)
    (hφ : ∀ b, φ (algebraMap B C b) = algebraMap B D (σ b)) (c : C) :
    homEquiv A B C _ (semilinearMap σ φ hφ) c =
      Algebra.TensorProduct.rTensor _ (σ.symm : B →ₐ[A] B) (universalPoint A B D (φ c)) := by
  rw [semilinearMap, Equiv.apply_symm_apply, AlgHom.semilinearTwist_apply]

/-- The *effect of {name}`WeilRestriction.semilinearMap` on points*: precomposing a point {lean}`g`
of the Weil restriction of {lean}`D` with {lean}`semilinearMap σ φ hφ` twists the point $`y` of
{lean}`D` it classifies to $`(\sigma^{-1} \otimes id) \circ y \circ \varphi`. -/
theorem homEquiv_comp_semilinearMap_apply (σ : B ≃ₐ[A] B) (φ : C →+* D)
    (hφ : ∀ b, φ (algebraMap B C b) = algebraMap B D (σ b))
    (g : WeilRestriction A B D →ₐ[A] T) (c : C) :
    homEquiv A B C T (g.comp (semilinearMap σ φ hφ)) c =
      Algebra.TensorProduct.rTensor T (σ.symm : B →ₐ[A] B) (homEquiv A B D T g (φ c)) := by
  rw [homEquiv_comp, AlgHom.comp_apply, homEquiv_semilinearMap_apply, homEquiv_apply,
    AlgHom.comp_apply]
  -- `B ⊗[A] g` and `σ⁻¹ ⊗ T` act on different tensor factors, so they commute.
  exact LinearMap.lTensor_rTensor_comm (σ.symm : B →ₐ[A] B).toLinearMap g.toLinearMap _

/-- For $`\sigma = id`, the semilinear functoriality of the Weil restriction is the usual
functoriality {name}`WeilRestriction.map` in {lean}`B`-algebra homomorphisms. -/
theorem semilinearMap_refl (φ : C →ₐ[B] D) :
    semilinearMap (AlgEquiv.refl : B ≃ₐ[A] B) (φ : C →+* D) (fun b ↦ φ.commutes b) =
      map A B φ := by
  apply (homEquiv A B C _).injective
  ext c
  rw [homEquiv_semilinearMap_apply AlgEquiv.refl (φ : C →+* D) (fun b ↦ φ.commutes b) c,
    homEquiv_map]
  simp

/-- The trivial twist induces the identity of the Weil restriction. -/
@[simp]
theorem semilinearMap_one :
    semilinearMap (1 : B ≃ₐ[A] B) (RingHom.id C) (fun _ ↦ rfl) =
      AlgHom.id A (WeilRestriction A B C) :=
  (semilinearMap_refl (AlgHom.id B C)).trans map_id

-- `semilinearMap` depends on its semilinearity proof only through the twist data.
private theorem semilinearMap_congr {σ σ' : B ≃ₐ[A] B} {φ φ' : C →+* D}
    (hσ : σ = σ') (hφφ' : φ = φ') (hφ : ∀ b, φ (algebraMap B C b) = algebraMap B D (σ b)) :
    semilinearMap σ φ hφ = semilinearMap σ' φ' (hσ ▸ hφφ' ▸ hφ) := by
  subst hσ hφφ'
  rfl

/-- The semilinear functoriality of the Weil restriction respects composition: if {lean}`φ` is
semilinear over {lean}`σ₁` and {lean}`ψ` over {lean}`σ₂`, then $`\psi \circ \varphi` is semilinear
over $`\sigma_2 \circ \sigma_1` and induces the composite homomorphism. -/
theorem semilinearMap_comp (σ₁ σ₂ : B ≃ₐ[A] B) (φ : C →+* D) (ψ : D →+* E)
    (hφ : ∀ b, φ (algebraMap B C b) = algebraMap B D (σ₁ b))
    (hψ : ∀ b, ψ (algebraMap B D b) = algebraMap B E (σ₂ b)) :
    semilinearMap (σ₁.trans σ₂) (ψ.comp φ) (fun b ↦ by simp [hφ, hψ]) =
      (semilinearMap σ₂ ψ hψ).comp (semilinearMap σ₁ φ hφ) := by
  apply (homEquiv A B C _).injective
  ext c
  rw [homEquiv_comp_semilinearMap_apply, homEquiv_semilinearMap_apply,
    homEquiv_semilinearMap_apply, RingHom.comp_apply]
  -- `(σ₂ ∘ σ₁)⁻¹ ⊗ T` factors as `(σ₁⁻¹ ⊗ T) ∘ (σ₂⁻¹ ⊗ T)`.
  exact DFunLike.congr_fun (Algebra.TensorProduct.map_comp (σ₁.symm : B →ₐ[A] B)
    (σ₂.symm : B →ₐ[A] B) (AlgHom.id A _) (AlgHom.id A _)) _

/-- The *semilinear functoriality of the Weil restriction on isomorphisms*: a ring isomorphism
{lean}`φ : C ≃+* D` that is semilinear over an {lean}`A`-algebra automorphism {lean}`σ` of {lean}`B`
induces an {lean}`A`-algebra isomorphism of Weil restrictions, with underlying homomorphism
{lean}`WeilRestriction.semilinearMap σ (φ : C →+* D) hφ`. -/
def semilinearEquiv (σ : B ≃ₐ[A] B) (φ : C ≃+* D)
    (hφ : ∀ b, φ (algebraMap B C b) = algebraMap B D (σ b)) :
    WeilRestriction A B C ≃ₐ[A] WeilRestriction A B D :=
  have hφ' (b : B) : φ.symm (algebraMap B D b) = algebraMap B C (σ.symm b) := by
    rw [RingEquiv.symm_apply_eq, hφ, AlgEquiv.apply_symm_apply]
  AlgEquiv.ofAlgHom (semilinearMap σ φ hφ) (semilinearMap σ.symm φ.symm hφ')
    (by
      rw [← semilinearMap_comp σ.symm σ (φ.symm : D →+* C) (φ : C →+* D) hφ' hφ,
        ← semilinearMap_one]
      exact semilinearMap_congr (AlgEquiv.ext fun b ↦ σ.apply_symm_apply b)
        (RingHom.ext fun d ↦ φ.apply_symm_apply d) _)
    (by
      rw [← semilinearMap_comp σ σ.symm (φ : C →+* D) (φ.symm : D →+* C) hφ hφ',
        ← semilinearMap_one]
      exact semilinearMap_congr (AlgEquiv.ext fun b ↦ σ.symm_apply_apply b)
        (RingHom.ext fun c ↦ φ.symm_apply_apply c) _)

/-- The forward map of {name}`WeilRestriction.semilinearEquiv` is
{name}`WeilRestriction.semilinearMap`. -/
@[simp]
theorem semilinearEquiv_apply (σ : B ≃ₐ[A] B) (φ : C ≃+* D)
    (hφ : ∀ b, φ (algebraMap B C b) = algebraMap B D (σ b)) (x : WeilRestriction A B C) :
    semilinearEquiv σ φ hφ x = semilinearMap σ (φ : C →+* D) hφ x :=
  (rfl)

/-- The inverse of {lean}`WeilRestriction.semilinearEquiv σ φ hφ` is induced by $`\varphi^{-1}`,
which is semilinear over $`\sigma^{-1}`. -/
@[simp]
theorem semilinearEquiv_symm (σ : B ≃ₐ[A] B) (φ : C ≃+* D)
    (hφ : ∀ b, φ (algebraMap B C b) = algebraMap B D (σ b)) :
    (semilinearEquiv σ φ hφ).symm = semilinearEquiv σ.symm φ.symm
      (fun b ↦ by rw [RingEquiv.symm_apply_eq, hφ, AlgEquiv.apply_symm_apply]) :=
  AlgEquiv.ext fun _ ↦ rfl

end Semilinear

section Action

variable [Module.Finite A B] [Module.Projective A B]
  {Γ : Type*} [Monoid Γ] (ρB : Γ →* (B ≃ₐ[A] B)) (ρC : Γ →* RingAut C)
  (h : ∀ γ b, ρC γ (algebraMap B C b) = algebraMap B C (ρB γ b))

/-- The *action induced on the Weil restriction* by an action {lean}`ρB` of a monoid {lean}`Γ` on
{lean}`B` by {lean}`A`-algebra automorphisms and an action {lean}`ρC` of {lean}`Γ` on {lean}`C` by
ring automorphisms that is semilinear over {lean}`ρB`, in the sense that
$`\gamma (b \cdot c) = \gamma b \cdot \gamma c`. The automorphism attached to $`\gamma` is
{name}`WeilRestriction.semilinearEquiv` applied to {lean}`ρB` and {lean}`ρC` evaluated at γ; on
points, precomposition with it sends a point $`y`, a $`B`-algebra homomorphism
$`C \to B \otimes_A T`, to $`(\gamma^{-1} \otimes id) \circ y \circ \gamma`, see
{forward}`WeilRestriction.homEquiv_comp_inducedAction_apply`. -/
def inducedAction : Γ →* (WeilRestriction A B C ≃ₐ[A] WeilRestriction A B C) where
  toFun γ := semilinearEquiv (ρB γ) (ρC γ) (h γ)
  map_one' := AlgEquiv.ext fun x ↦ by
    rw [semilinearEquiv_apply, AlgEquiv.one_apply,
      semilinearMap_congr (φ' := RingHom.id C) (map_one ρB) (RingHom.ext fun c ↦ by simp) (h 1),
      semilinearMap_one, AlgHom.id_apply]
  map_mul' γ δ := AlgEquiv.ext fun x ↦ by
    rw [AlgEquiv.mul_apply, semilinearEquiv_apply, semilinearEquiv_apply, semilinearEquiv_apply,
      ← AlgHom.comp_apply, ← semilinearMap_comp (ρB δ) (ρB γ) (ρC δ : C →+* C) (ρC γ : C →+* C)
        (h δ) (h γ),
      semilinearMap_congr (σ' := (ρB δ).trans (ρB γ)) (φ' := (ρC γ : C →+* C).comp (ρC δ))
        (AlgEquiv.ext fun b ↦ by simp) (RingHom.ext fun c ↦ by simp) (h (γ * δ))]

/-- The automorphism of the Weil restriction attached to {lean}`γ` by the induced action is
{lean}`WeilRestriction.semilinearMap (ρB γ) (ρC γ : C →+* C)`. -/
@[simp]
theorem inducedAction_apply (γ : Γ) (x : WeilRestriction A B C) :
    inducedAction ρB ρC h γ x = semilinearMap (ρB γ) (ρC γ : C →+* C) (h γ) x :=
  (rfl)

/-- The *induced action on points*: precomposing a point {lean}`g` of the Weil restriction with the
action of {lean}`γ` twists the point $`y` of {lean}`C` it classifies to
$`(\gamma^{-1} \otimes id) \circ y \circ \gamma`. -/
theorem homEquiv_comp_inducedAction_apply (γ : Γ) (g : WeilRestriction A B C →ₐ[A] T) (c : C) :
    homEquiv A B C T (g.comp (inducedAction ρB ρC h γ : _ →ₐ[A] _)) c =
      Algebra.TensorProduct.rTensor T ((ρB γ).symm : B →ₐ[A] B) (homEquiv A B C T g (ρC γ c)) :=
  homEquiv_comp_semilinearMap_apply (ρB γ) (ρC γ : C →+* C) (h γ) g c

/-- *Fixed points of the induced action*: a point {lean}`g` of the Weil restriction is fixed by
{lean}`γ` if and only if the point of {lean}`C` it classifies is {lean}`γ`-equivariant, that is,
intertwines the action of {lean}`γ` on {lean}`C` with the action $`\gamma \otimes id` on
$`B \otimes_{A} T`. -/
theorem comp_inducedAction_eq_iff (γ : Γ) (g : WeilRestriction A B C →ₐ[A] T) :
    g.comp (inducedAction ρB ρC h γ : _ →ₐ[A] _) = g ↔
      ∀ c, homEquiv A B C T g (ρC γ c) =
        Algebra.TensorProduct.rTensor T ((ρB γ : B →ₐ[A] B)) (homEquiv A B C T g c) := by
  rw [← (homEquiv A B C T).injective.eq_iff, AlgHom.ext_iff]
  refine forall_congr' fun c ↦ ?_
  rw [homEquiv_comp_inducedAction_apply]
  -- `σ⁻¹ ⊗ T` is the inverse of the automorphism `σ ⊗ T` of `B ⊗[A] T`.
  exact (Algebra.TensorProduct.congr (ρB γ) (AlgEquiv.refl : T ≃ₐ[A] T)).symm_apply_eq

/-- If {lean}`Γ` acts trivially on {lean}`B` and on {lean}`C`, the induced action on the Weil
restriction is trivial. -/
theorem inducedAction_eq_one (hB : ρB = 1) (hC : ρC = 1) : inducedAction ρB ρC h = 1 := by
  subst hB hC
  ext γ x
  rw [inducedAction_apply,
    semilinearMap_congr (φ := ((1 : Γ →* RingAut C) γ : C →+* C)) (φ' := RingHom.id C)
      (MonoidHom.one_apply γ) (RingHom.ext fun _ ↦ rfl) (h γ), semilinearMap_one,
    AlgHom.id_apply, MonoidHom.one_apply, AlgEquiv.one_apply]

/-- The left {name}`MulSemiringAction` of {lean}`Γ` on {lean}`WeilRestriction A B C` attached to
{name}`inducedAction`. -/
@[instance_reducible]
def mulSemiringActionOfInduced : MulSemiringAction Γ (WeilRestriction A B C) :=
  MulSemiringAction.compHom (WeilRestriction A B C) (inducedAction ρB ρC h)

/-- Scalar multiplication in {name}`mulSemiringActionOfInduced` applies {name}`inducedAction`. -/
@[simp]
theorem smul_mulSemiringActionOfInduced (γ : Γ) (x : WeilRestriction A B C) :
    letI := mulSemiringActionOfInduced ρB ρC h
    γ • x = inducedAction ρB ρC h γ x :=
  (rfl)

/-- The action {name}`mulSemiringActionOfInduced` commutes with the {lean}`A`-module structure on
{lean}`WeilRestriction A B C`. -/
theorem smulCommClass_mulSemiringActionOfInduced :
    letI := mulSemiringActionOfInduced ρB ρC h
    SMulCommClass Γ A (WeilRestriction A B C) := by
  let _ := mulSemiringActionOfInduced ρB ρC h
  exact ⟨fun γ a x ↦ map_smul (inducedAction ρB ρC h γ) a x⟩

/-- Under {name}`mulSemiringActionOfInduced`, {name}`MulSemiringAction.toAlgHom` recovers
{name}`inducedAction`. -/
@[simp]
theorem toAlgHom_mulSemiringActionOfInduced (γ : Γ) :
    letI := mulSemiringActionOfInduced ρB ρC h
    haveI := smulCommClass_mulSemiringActionOfInduced ρB ρC h
    MulSemiringAction.toAlgHom A (WeilRestriction A B C) γ =
      (inducedAction ρB ρC h γ : WeilRestriction A B C →ₐ[A] WeilRestriction A B C) :=
  AlgHom.ext fun _ ↦ rfl

end Action

end TauCeti.Algebra.WeilRestriction
