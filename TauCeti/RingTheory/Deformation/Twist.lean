/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CharTwist
public import TauCeti.RingTheory.Deformation.FixedDeterminant
public import TauCeti.Topology.Algebra.Group.LocallyConstant

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroTrace
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting lifts and deformations by a character

Let $`\bar{\rho} : G \to \operatorname{GL}_n(k)` be a residual representation and $`A` an object of
the Artinian coefficient category $`C_{\Lambda}`. A character $`\mu : G \to A^{\times}`, continuous
for the discrete topology on $`A`, twists a lift $`\rho` of $`\bar{\rho}` to $`A` into the lift
$`g \mapsto \mu(g) \rho(g)` of the twist of $`\bar{\rho}` by the reduction $`\bar{\mu}` of $`\mu`
({name}`MonoidHom.charTwist`). Twisting by $`\mu^{-1}` undoes it, so twisting is a bijection between
the lifts of $`\bar{\rho}` and those of $`\bar{\mu} \otimes \bar{\rho}`. Scalar matrices are
central, so twisting commutes with conjugation by the strict kernel $`\hat{\Gamma}_n(A)` and
descends to a bijection of strict classes; it commutes with pushforward along morphisms of
$`C_{\Lambda}`. It multiplies determinants by $`\mu^n`, so it carries the lifts with determinant
$`\chi` exactly onto those with determinant $`\mu^n \chi`.

A character $`\mu : G \to \Lambda^{\times}` of the coefficient ring whose images $`\mu_A` in every
object $`A` of $`C_{\Lambda}` are continuous for the discrete topology twists over every $`A` at
once. This gives natural isomorphisms between the framed lifting functors, and between the
deformation functors, of $`\bar{\rho}` and of its twist by the reduction of $`\mu` to $`k`, matching
the fixed-determinant subfunctors for $`\chi` and $`\mu^n \chi`. These are the functor-level form of
the twisting isomorphisms between the corresponding representing rings. A residually trivial $`\mu`
gives automorphisms of the framed lifting functor and of the deformation functor of $`\bar{\rho}`,
carrying the subfunctors with determinant $`\chi` onto those with determinant $`\mu^n \chi`; in rank
two it changes a fixed determinant $`\chi` into $`\mu^2 \chi`.

The target residual representation is an explicit argument $`\bar{\rho}'` together with a proof that
it is the twist of $`\bar{\rho}`, so that twisting by a residually trivial character stays among the
lifts of $`\bar{\rho}` itself.

## Main definitions

* {forward}`TauCeti.Deformation.Lift.twist` applied to μ, hμ, h and ρ: the twist
  $`g \mapsto \mu(g) \rho(g)` of a lift by a locally constant character $`\mu : G \to A^{\times}`,
  and {forward}`TauCeti.Deformation.Lift.twistEquiv`: the bijection it gives between lifts.
* {forward}`TauCeti.Deformation.StrictClass.twist` and
  {forward}`TauCeti.Deformation.StrictClass.twistEquiv`: the same for strict classes.
* {forward}`TauCeti.Deformation.liftFunctorTwistIso` and
  {forward}`TauCeti.Deformation.strictClassFunctorTwistIso`, applied to Λ, μ, hμ and h: the
  natural isomorphisms of framed lifting functors and of deformation functors given by twisting by
  $`\mu : G \to \Lambda^{\times}`.

## Main results

* {forward}`TauCeti.Deformation.Lift.twist_one` and {forward}`TauCeti.Deformation.Lift.twist_twist`:
  twisting is an action of the characters.
* {forward}`TauCeti.Deformation.Lift.twist_smul` and {forward}`TauCeti.Deformation.Lift.map_twist`:
  twisting commutes with strict conjugation and with pushforward.
* {forward}`TauCeti.Deformation.Lift.twist_mem_fixedDetLifts_iff`: twisting by $`\mu` carries the
  lifts with determinant $`\chi` onto those with determinant $`\mu^n \chi`.
* {forward}`TauCeti.Deformation.preimage_fixedDetLiftFunctor_liftFunctorTwistIso` and
  {forward}`TauCeti.Deformation.preimage_fixedDetStrictClassFunctor_strictClassFunctorTwistIso`: the
  twisting isomorphisms match the functors with determinant $`\chi` and $`\mu^n \chi`.

* {forward}`TauCeti.Deformation.StrictClass.twist_eq_self_iff`: a twist fixing a rank-two strict
  class with nonsolvable residual image is trivial. The matrix-level input is
  {name}`MonoidHom.eq_one_of_forall_smul_eq_conj`.

## References

* T. Gee, _Modularity lifting theorems_, Essent. Number Theory 1 (2022), §3.
* C. Khare and J.-P. Wintenberger, _Serre's modularity conjecture (II)_, Invent. Math. 178 (2009),
  §5.1 and Lemmas 5.1 and 7.10.
-/

public section

open CategoryTheory Matrix

universe u v w x

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]

open ArtinLocalAlg

omit [TopologicalSpace G] in
/-- If twisting {lean}`ρbar` by the reduction of a character $`\mu : G \to A^{\times}` gives
{lean}`ρbar'`, then twisting {lean}`ρbar'` by the reduction of $`\mu^{-1}` gives back {lean}`ρbar`.
-/
theorem charTwist_comp_inv_eq {ρbar ρbar' : G →* GL n k} {A : ArtinLocalAlg Λ k}
    {μ : G →* A.obj.leftˣ}
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar') :
    ((Units.map (A.augmentation : A.obj.left →* k)).comp μ⁻¹).charTwist ρbar' = ρbar := by
  rw [MonoidHom.comp_inv]
  exact MonoidHom.charTwist_inv_of_charTwist_eq h

namespace Lift

variable {ρbar ρbar' ρbar'' : G →* GL n k} {A B : ArtinLocalAlg Λ k}

/-- The _twist_ of a lift {lean}`ρ` of {lean}`ρbar` to {lean}`A` by a character
$`\mu : G \to A^{\times}` continuous for the discrete topology on {lean}`A`: the lift
$`g \mapsto \mu(g) \rho(g)` of the twist {lean}`ρbar'` of {lean}`ρbar` by the reduction of {lean}`μ`
to {lean}`k`. -/
def twist (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (ρ : Lift ρbar A) : Lift ρbar' A where
  toMonoidHom := μ.charTwist ρ.toMonoidHom
  isLocallyConstant' := by
    rw [MonoidHom.coe_charTwist]
    exact (hμ.comp _).mul ρ.isLocallyConstant
  map_augmentation_comp' := by
    subst h
    conv_rhs => rw [← ρ.map_augmentation_comp']
    ext g i j
    simp [MonoidHom.charTwist_apply]

@[simp]
theorem twist_apply (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (ρ : Lift ρbar A) (g : G) :
    twist μ hμ h ρ g = GeneralLinearGroup.scalar n (μ g) * ρ g :=
  μ.charTwist_apply ρ.toMonoidHom g

/-- Twisting by the trivial character changes nothing. -/
@[simp]
theorem twist_one (hμ : IsLocallyConstant (1 : G →* A.obj.leftˣ))
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp 1).charTwist ρbar = ρbar)
    (ρ : Lift ρbar A) : twist 1 hμ h ρ = ρ :=
  ext fun g ↦ by simp

/-- Twisting by {lean}`μ` and then by {lean}`ν` is twisting by $`\nu \cdot \mu`. -/
theorem twist_twist (μ ν : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (hν : IsLocallyConstant ν) (hνμ : IsLocallyConstant (ν * μ))
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (h' : ((Units.map (A.augmentation : A.obj.left →* k)).comp ν).charTwist ρbar' = ρbar'')
    (h'' : ((Units.map (A.augmentation : A.obj.left →* k)).comp (ν * μ)).charTwist ρbar = ρbar'')
    (ρ : Lift ρbar A) : twist ν hν h' (twist μ hμ h ρ) = twist (ν * μ) hνμ h'' ρ :=
  ext fun g ↦ by simp [mul_assoc]

/-- Twisting commutes with conjugation by the strict kernel. -/
theorem twist_smul (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (a : A.strictKernel n) (ρ : Lift ρbar A) : twist μ hμ h (a • ρ) = a • twist μ hμ h ρ :=
  ext fun g ↦ by
    rw [twist_apply, smul_apply, smul_apply, twist_apply, ← coe_toMonoidHom ρ,
      ← MonoidHom.charTwist_apply, MonoidHom.conj_charTwist_apply, MonoidHom.charTwist_apply,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- Twisting commutes with pushforward along a morphism {lean}`f` of $`C_{\Lambda}`, the character
being pushed forward along {lean}`f` as well. -/
theorem map_twist (f : A ⟶ B) (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    {μ' : G →* B.obj.leftˣ} (hμ' : IsLocallyConstant μ')
    (h' : ((Units.map (B.augmentation : B.obj.left →* k)).comp μ').charTwist ρbar = ρbar')
    (hf : (Units.map (f.hom.left.hom : A.obj.left →* B.obj.left)).comp μ = μ')
    (ρ : Lift ρbar A) : map f (twist μ hμ h ρ) = twist μ' hμ' h' (map f ρ) := by
  subst hf
  exact ext fun g ↦ by simp [GeneralLinearGroup.map_scalar]

/-- Twisting by a locally constant character {lean}`μ` is a bijection from the lifts of {lean}`ρbar`
to the lifts of its twist {lean}`ρbar'`; its inverse is twisting by $`\mu^{-1}`. -/
def twistEquiv (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar') :
    Lift ρbar A ≃ Lift ρbar' A where
  toFun := twist μ hμ h
  invFun := twist μ⁻¹ hμ.monoidHom_inv (charTwist_comp_inv_eq h)
  left_inv ρ := ext fun g ↦ by simp [← mul_assoc]
  right_inv ρ := ext fun g ↦ by simp [← mul_assoc]

@[simp]
theorem twistEquiv_apply (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (ρ : Lift ρbar A) : twistEquiv μ hμ h ρ = twist μ hμ h ρ :=
  (rfl)

@[simp]
theorem twistEquiv_symm_apply (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (ρ : Lift ρbar' A) :
    (twistEquiv μ hμ h).symm ρ = twist μ⁻¹ hμ.monoidHom_inv (charTwist_comp_inv_eq h) ρ :=
  (rfl)

/-- *Twisting changes the determinant.* If $`\chi'_A = \mu^n \chi_A`, twisting by {lean}`μ` carries
the lifts of {lean}`ρbar` with determinant {lean}`χ` exactly onto the lifts of {lean}`ρbar'` with
determinant {lean}`χ'`. -/
theorem twist_mem_fixedDetLifts_iff (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    {χ χ' : G →* Λˣ}
    (hχ : ∀ g, Units.map (algebraMap Λ A.obj.left) (χ' g) =
      μ g ^ Fintype.card n * Units.map (algebraMap Λ A.obj.left) (χ g))
    {ρ : Lift ρbar A} :
    twist μ hμ h ρ ∈ fixedDetLifts ρbar' χ' A ↔ ρ ∈ fixedDetLifts ρbar χ A := by
  simp only [mem_fixedDetLifts_iff, hχ]
  refine forall_congr' fun g ↦ ?_
  rw [twist_apply, map_mul, GeneralLinearGroup.det_scalar, mul_right_inj]

end Lift

namespace StrictClass

variable {ρbar ρbar' ρbar'' : G →* GL n k} {A B : ArtinLocalAlg Λ k}

/-- The twist of strict classes by a locally constant character $`\mu : G \to A^{\times}`. -/
def twist (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar') :
    StrictClass ρbar A → StrictClass ρbar' A :=
  lift (fun ρ ↦ mk (Lift.twist μ hμ h ρ)) fun a ρ ↦ by
    rw [Lift.twist_smul, mk_eq_mk_iff]
    exact ⟨a⁻¹, inv_smul_smul a _⟩

@[simp]
theorem twist_mk (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (ρ : Lift ρbar A) : twist μ hμ h (mk ρ) = mk (Lift.twist μ hμ h ρ) :=
  lift_mk _ _ ρ

/-- Twisting strict classes by the trivial character changes nothing. -/
@[simp]
theorem twist_one (hμ : IsLocallyConstant (1 : G →* A.obj.leftˣ))
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp 1).charTwist ρbar = ρbar)
    (c : StrictClass ρbar A) : twist 1 hμ h c = c := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp

/-- Twisting strict classes by {lean}`μ` and then by {lean}`ν` is twisting by $`\nu \cdot \mu`. -/
theorem twist_twist (μ ν : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (hν : IsLocallyConstant ν) (hνμ : IsLocallyConstant (ν * μ))
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (h' : ((Units.map (A.augmentation : A.obj.left →* k)).comp ν).charTwist ρbar' = ρbar'')
    (h'' : ((Units.map (A.augmentation : A.obj.left →* k)).comp (ν * μ)).charTwist ρbar = ρbar'')
    (c : StrictClass ρbar A) : twist ν hν h' (twist μ hμ h c) = twist (ν * μ) hνμ h'' c := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp [Lift.twist_twist μ ν hμ hν hνμ h h' h'']

/-- Twisting strict classes commutes with pushforward along a morphism {lean}`f` of $`C_{\Lambda}`,
the character being pushed forward along {lean}`f` as well. -/
theorem map_twist (f : A ⟶ B) (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    {μ' : G →* B.obj.leftˣ} (hμ' : IsLocallyConstant μ')
    (h' : ((Units.map (B.augmentation : B.obj.left →* k)).comp μ').charTwist ρbar = ρbar')
    (hf : (Units.map (f.hom.left.hom : A.obj.left →* B.obj.left)).comp μ = μ')
    (c : StrictClass ρbar A) : map f (twist μ hμ h c) = twist μ' hμ' h' (map f c) := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  rw [twist_mk, map_mk, map_mk, twist_mk, Lift.map_twist f μ hμ h hμ' h' hf]

/-- Twisting by a locally constant character {lean}`μ` is a bijection from the strict classes of
lifts of {lean}`ρbar` to those of its twist {lean}`ρbar'`; its inverse is twisting by $`\mu^{-1}`.
-/
def twistEquiv (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar') :
    StrictClass ρbar A ≃ StrictClass ρbar' A where
  toFun := twist μ hμ h
  invFun := twist μ⁻¹ hμ.monoidHom_inv (charTwist_comp_inv_eq h)
  left_inv c := by
    obtain ⟨ρ, rfl⟩ := mk_surjective c
    rw [twist_mk, twist_mk, ← Lift.twistEquiv_symm_apply μ hμ h, ← Lift.twistEquiv_apply μ hμ h,
      Equiv.symm_apply_apply]
  right_inv c := by
    obtain ⟨ρ, rfl⟩ := mk_surjective c
    rw [twist_mk, twist_mk, ← Lift.twistEquiv_symm_apply μ hμ h, ← Lift.twistEquiv_apply μ hμ h,
      Equiv.apply_symm_apply]

@[simp]
theorem twistEquiv_apply (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (c : StrictClass ρbar A) : twistEquiv μ hμ h c = twist μ hμ h c :=
  (rfl)

@[simp]
theorem twistEquiv_symm_apply (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (c : StrictClass ρbar' A) :
    (twistEquiv μ hμ h).symm c = twist μ⁻¹ hμ.monoidHom_inv (charTwist_comp_inv_eq h) c :=
  (rfl)

end StrictClass

section Stabilizers

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {A : ArtinLocalAlg Λ k}
  {rbar : Γ →* GL (Fin 2) k}

/-- A twist fixing a rank-two strict deformation with nonsolvable residual image is trivial. -/
theorem StrictClass.twist_eq_self_iff {χ : Γ →* A.obj.leftˣ} (hc : IsLocallyConstant χ)
    (he : ((Units.map (A.augmentation : A.obj.left →* k)).comp χ).charTwist rbar = rbar)
    (hr : ¬ Group.IsSolvable rbar.range) (c : StrictClass rbar A) :
    StrictClass.twist χ hc he c = c ↔ χ = 1 := by
  constructor
  · obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
    rw [StrictClass.twist_mk]
    intro hfix
    obtain ⟨b, hb⟩ := StrictClass.mk_eq_mk_iff.mp hfix.symm
    apply χ.eq_one_of_forall_smul_eq_conj ρ.toMonoidHom (ρ.not_isSolvable_residue_range hr) b
    intro g
    have hg := congrArg (fun σ : Lift rbar A ↦ (σ g : Matrix (Fin 2) (Fin 2) A.obj.left)) hb
    rw [← χ.coe_charTwist_apply ρ.toMonoidHom g]
    simpa only [Lift.twist_apply, Lift.smul_apply, MonoidHom.charTwist_apply, Lift.coe_toMonoidHom]
      using hg.symm
  · rintro rfl
    exact StrictClass.twist_one hc he c

end Stabilizers

section Functors

variable {ρbar ρbar' : G →* GL n k} (μ : G →* Λˣ)
  (hμ : ∀ A : ArtinLocalAlg Λ k,
    IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp μ))
  (h : ((Units.map (algebraMap Λ k : Λ →* k)).comp μ).charTwist ρbar = ρbar')

omit [TopologicalSpace G] in
/-- Over an object {lean}`A` of $`C_{\Lambda}`, the image $`\mu_A` of a character
{lean}`μ : G →* Λˣ` reduces to the reduction of {lean}`μ` to {lean}`k`, so it twists {lean}`ρbar`
into the twist of {lean}`ρbar` by the reduction of {lean}`μ`. -/
theorem charTwist_comp_algebraMap_eq {μ : G →* Λˣ}
    (h : ((Units.map (algebraMap Λ k : Λ →* k)).comp μ).charTwist ρbar = ρbar')
    (A : ArtinLocalAlg Λ k) :
    ((Units.map (A.augmentation : A.obj.left →* k)).comp
      ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp μ)).charTwist ρbar =
      ρbar' := by
  rw [← h]
  congr 1
  ext g
  simp

variable (Λ) in
/-- Twisting by a character {lean}`μ : G →* Λˣ` whose images in all objects of $`C_{\Lambda}` are
continuous for their discrete topologies, as a natural isomorphism from the framed lifting functor
of {lean}`ρbar` to that of its twist {lean}`ρbar'` by the reduction of {lean}`μ`. -/
def liftFunctorTwistIso : liftFunctor Λ ρbar ≅ liftFunctor Λ ρbar' :=
  NatIso.ofComponents
    (fun A ↦ (Lift.twistEquiv _ (hμ A) (charTwist_comp_algebraMap_eq h A)).toIso) fun f ↦ by
      ext ρ : 3
      exact (Lift.map_twist f _ (hμ _) (charTwist_comp_algebraMap_eq h _) (hμ _)
        (charTwist_comp_algebraMap_eq h _) (by ext g; simp) ρ).symm

variable (Λ) in
@[simp]
theorem liftFunctorTwistIso_hom_app_apply (A : ArtinLocalAlg Λ k) (ρ : Lift ρbar A) :
    (liftFunctorTwistIso Λ μ hμ h).hom.app A ρ =
      Lift.twist _ (hμ A) (charTwist_comp_algebraMap_eq h A) ρ :=
  (rfl)

variable (Λ) in
@[simp]
theorem liftFunctorTwistIso_inv_app_apply (A : ArtinLocalAlg Λ k) (ρ : Lift ρbar' A) :
    (liftFunctorTwistIso Λ μ hμ h).inv.app A ρ =
      Lift.twist ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp μ)⁻¹
        (hμ A).monoidHom_inv (charTwist_comp_inv_eq (charTwist_comp_algebraMap_eq h A)) ρ :=
  -- Definitional: the `A`-component of the inverse is `Equiv.toIso` of the inverse of
  -- `Lift.twistEquiv`, which is the twist by `μ⁻¹` by construction. Rewriting with
  -- `NatIso.ofComponents_inv_app` fails: its motive only typechecks after unfolding the
  -- functor's objects.
  (rfl)

variable (Λ) in
/-- Twisting by a character {lean}`μ : G →* Λˣ` whose images in all objects of $`C_{\Lambda}` are
continuous for their discrete topologies, as a natural isomorphism from the deformation functor of
{lean}`ρbar` to that of its twist {lean}`ρbar'` by the reduction of {lean}`μ`. -/
def strictClassFunctorTwistIso : strictClassFunctor Λ ρbar ≅ strictClassFunctor Λ ρbar' :=
  NatIso.ofComponents
    (fun A ↦ (StrictClass.twistEquiv _ (hμ A) (charTwist_comp_algebraMap_eq h A)).toIso)
    fun f ↦ by
      ext c : 3
      exact (StrictClass.map_twist f _ (hμ _) (charTwist_comp_algebraMap_eq h _) (hμ _)
        (charTwist_comp_algebraMap_eq h _) (by ext g; simp) c).symm

variable (Λ) in
@[simp]
theorem strictClassFunctorTwistIso_hom_app_apply (A : ArtinLocalAlg Λ k)
    (c : StrictClass ρbar A) :
    (strictClassFunctorTwistIso Λ μ hμ h).hom.app A c =
      StrictClass.twist _ (hμ A) (charTwist_comp_algebraMap_eq h A) c :=
  (rfl)

variable (Λ) in
@[simp]
theorem strictClassFunctorTwistIso_inv_app_apply (A : ArtinLocalAlg Λ k)
    (c : StrictClass ρbar' A) :
    (strictClassFunctorTwistIso Λ μ hμ h).inv.app A c =
      StrictClass.twist ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp μ)⁻¹
        (hμ A).monoidHom_inv (charTwist_comp_inv_eq (charTwist_comp_algebraMap_eq h A)) c :=
  -- Definitional: the `A`-component of the inverse is `Equiv.toIso` of the inverse of
  -- `StrictClass.twistEquiv`, which is the twist by `μ⁻¹` by construction. Rewriting with
  -- `NatIso.ofComponents_inv_app` fails: its motive only typechecks after unfolding the
  -- functor's objects.
  (rfl)

variable (χ : G →* Λˣ)

/-- *Twisting changes the determinant.* Twisting by {lean}`μ` matches the lifts of {lean}`ρbar` with
determinant {lean}`χ` with the lifts of the twist {lean}`ρbar'` with determinant $`\mu^n \chi`. -/
theorem preimage_fixedDetLiftFunctor_liftFunctorTwistIso :
    (fixedDetLiftFunctor Λ ρbar' (μ ^ Fintype.card n * χ)).preimage
        (liftFunctorTwistIso Λ μ hμ h).hom =
      fixedDetLiftFunctor Λ ρbar χ := by
  refine Subfunctor.ext (funext fun A ↦ Set.ext fun ρ ↦ ?_)
  simp only [Subfunctor.preimage_obj, Set.mem_preimage]
  exact mem_fixedDetLiftFunctor_obj_iff.trans <|
    (Lift.twist_mem_fixedDetLifts_iff _ (hμ A) (charTwist_comp_algebraMap_eq h A)
      (fun g ↦ by ext; simp)).trans mem_fixedDetLiftFunctor_obj_iff.symm

/-- *Twisting changes the determinant of strict classes.* Twisting by {lean}`μ` matches the strict
classes of lifts of {lean}`ρbar` with determinant {lean}`χ` with those of the twist {lean}`ρbar'`
with determinant $`\mu^n \chi`. -/
theorem preimage_fixedDetStrictClassFunctor_strictClassFunctorTwistIso :
    (fixedDetStrictClassFunctor Λ ρbar' (μ ^ Fintype.card n * χ)).preimage
        (strictClassFunctorTwistIso Λ μ hμ h).hom =
      fixedDetStrictClassFunctor Λ ρbar χ := by
  refine Subfunctor.ext (funext fun A ↦ Set.ext fun c ↦ ?_)
  simp only [Subfunctor.preimage_obj, Set.mem_preimage]
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  rw [strictClassFunctorTwistIso_hom_app_apply, StrictClass.twist_mk]
  exact StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.trans <|
    (Lift.twist_mem_fixedDetLifts_iff _ (hμ A) (charTwist_comp_algebraMap_eq h A)
      (fun g ↦ by ext; simp)).trans StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.symm

end Functors

end TauCeti.Deformation
