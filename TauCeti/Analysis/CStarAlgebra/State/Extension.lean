/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.Space
public import Mathlib.Algebra.Order.Star.Unitization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.Analysis.CStarAlgebra.State.Unitization
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic

set_option doc.verso true

/-!
# Restriction and extension of states

Every state of a C⋆-subalgebra extends to a state of the ambient C⋆-algebra, with or without
units. Functoriality and norm bounds of restriction are in
{module}`TauCeti.Analysis.CStarAlgebra.State.Space`.

* {forward}`TauCeti.mem_extremePoints_stateSpace_of_pullbackFunctional_inr`: a state of the
  unitization restricting to a pure state of $`A` is pure, and
  {forward}`TauCeti.pullbackFunctional_inr_mem_extremePoints_stateSpace`: a pure state of the
  unitization restricting to a state of $`A` restricts to a pure state.
* {forward}`TauCeti.isExtreme_stateSpace_inter_preimage_pullbackFunctional`: the states of $`B`
  restricting along a star homomorphism $`f : A \to B` to a pure state of $`A` form a face of the
  state space of $`B`. When $`B` is unital this face is weak-\* compact, by
  {forward}`TauCeti.isCompact_stateSpace_inter_preimage`.
* {forward}`TauCeti.surjOn_pullbackFunctional_stateSpace`: along an injective star homomorphism
  $`f : A \to B`, restriction of states maps the state space of $`B` onto the state space of
  $`A`. {forward}`TauCeti.surjOn_pullbackFunctional_extremePoints_stateSpace`: every pure state
  of $`A` is the restriction of a pure state of $`B`. Neither $`A`, $`B` nor $`f` need be unital.
* {forward}`StarSubalgebra.exists_mem_stateSpace_forall_apply_coe_eq`,
  {forward}`NonUnitalStarSubalgebra.exists_mem_stateSpace_forall_apply_coe_eq` and their
  pure-state versions: every (pure) state of a closed star subalgebra $`S` of $`A` is the
  restriction of a (pure) state of $`A`. For a nonunital subalgebra neither $`S` nor $`A` need be
  unital.

For unital $`A` and $`B` and a unital $`f`, the extension is a norm-preserving Hahn–Banach
extension of the state along $`f`, by {name}`LinearIsometry.exists_extension_norm_eq`, which is a
state because it takes the value $`1` at the unit, by
{name}`TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one`. The extension applies because an
injective star homomorphism of C⋆-algebras is isometric. A pure state $`\varphi` of $`A` has a
pure extension because restriction is a continuous affine map sending the weak-\* compact state
space of $`B` onto that of $`A`, so by Mathlib's {name}`surjOn_extremePoints_image` (a
consequence of the Krein–Milman lemma) every extreme point of the image is the image of an
extreme point. An extension of a state need not be pure, multiplicative or unique.

The general case passes through the unitizations. A state $`\varphi` of $`A` is the restriction
of the state $`\lambda + a \mapsto \lambda + \varphi(a)` of {forward_lean}`Unitization ℂ A`
({name}`PositiveContinuousLinearMap.unitization`), which is pure when $`\varphi` is, since the
states of the unitization restricting to $`\varphi` form a face with one point. Extend it along
the injective unital star homomorphism {name}`Unitization.starMap` of $`f` and restrict the
extension to $`B`. The restriction is a state: it is positive with norm at most $`1`, and its
norm is at least $`\|\varphi\| = 1` because restricting it further to $`A` gives $`\varphi` and
restriction does not increase norms. It is pure when the extension is, because a convex
decomposition of it extends to one of the extension.

Pure states are the extreme points of the state space: {name}`Set.extremePoints` over
$`\mathbb{R}` of {name}`TauCeti.stateSpace` of $`A`.

Along a star homomorphism $`f : B \to A` of possibly nonunital C⋆-algebras, a positive functional
$`\gamma` of $`A` with $`\|\gamma\| \le \|\tau\|` restricting to a positive functional $`\tau` of
$`B` satisfies $`\gamma(a) = \lim_e \gamma(f(e)\, a\, f(e))` along every increasing approximate
unit $`e` of $`B` ({forward}`PositiveContinuousLinearMap.tendsto_apply_map_mul_mul_map`, with
{forward}`PositiveContinuousLinearMap.norm_eq_of_apply_map_eq` for $`\|\gamma\| = \|\tau\|`), by
the approximate unit estimate {name}`PositiveContinuousLinearMap.norm_apply_sub_apply_mul_mul_le`.
Such an extension is therefore unique when the range of $`f` absorbs $`f(b)\, a\, f(b)`
({forward}`PositiveContinuousLinearMap.eq_of_apply_map_eq`), and every positive functional
extends along an injective $`f` to one of the same norm
({forward}`PositiveContinuousLinearMap.exists_apply_map_eq`): a state extends by
{forward}`TauCeti.surjOn_pullbackFunctional_stateSpace`, and a nonzero $`\tau` is reduced to the
state $`\tau / \|\tau\|`.

For the ideal $`A` of {forward_lean}`Unitization ℂ A` this extension is the unitization extension
$`\tau^{+1}` ({forward}`PositiveContinuousLinearMap.eq_unitization_of_apply_inr_eq`), and
$`\tau^{+1}(x) = \lim_e \tau^{+1}(e x e)` along every increasing approximate unit $`e` of $`A`
({forward}`PositiveContinuousLinearMap.tendsto_unitization_apply_inr_mul_mul_inr`).

## References

* B. Blackadar, _Operator Algebras_, II.6.3.1 and II.6.3.2.
-/

public section

open Set WeakDual
open scoped ComplexOrder

namespace TauCeti

section Compact

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- The states of {lean}`B` restricting along {lean}`f` to a given functional {lean}`φ` of {lean}`A`
form a weak-\* compact set. -/
theorem isCompact_stateSpace_inter_preimage (f : F) (φ : WeakDual ℂ A) :
    IsCompact (stateSpace B ∩ pullbackFunctional A f ⁻¹' {φ}) :=
  isCompact_stateSpace.inter_right <|
    isClosed_singleton.preimage (pullbackFunctional A f).continuous

end Compact

section Face

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- *The extensions of a pure state form a face.* Along a star homomorphism $`f : A \to B` of
C⋆-algebras, the states of {lean}`B` restricting to a pure state {lean}`φ` of {lean}`A` form an
extreme subset of the state space of {lean}`B`. Neither {lean}`A`, {lean}`B` nor {lean}`f` need be
unital. -/
theorem isExtreme_stateSpace_inter_preimage_pullbackFunctional (f : F) {φ : WeakDual ℂ A}
    (hφ : φ ∈ extremePoints ℝ (stateSpace A)) :
    IsExtreme ℝ (stateSpace B) (stateSpace B ∩ pullbackFunctional A f ⁻¹' {φ}) := by
  refine ⟨inter_subset_left, fun ψ₁ hψ₁ ψ₂ hψ₂ ψ hψ hseg => ⟨hψ₁, ?_⟩⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have hcomb : a • pullbackFunctional A f ψ₁ + b • pullbackFunctional A f ψ₂ = φ := by
    rw [← (hψ.2 : pullbackFunctional A f (a • ψ₁ + b • ψ₂) = φ)]
    exact DFunLike.ext _ _ fun x => by simp
  have hle₁ := norm_toStrongDual_pullbackFunctional_le_one f hψ₁
  have hle₂ := norm_toStrongDual_pullbackFunctional_le_one f hψ₂
  -- the norms of the restrictions average to at least `‖φ‖ = 1`, so both are `1`
  have h1 : 1 ≤ a * ‖toStrongDual (pullbackFunctional A f ψ₁)‖ +
      b * ‖toStrongDual (pullbackFunctional A f ψ₂)‖ := by
    have hsplit : toStrongDual φ = (a : ℂ) • toStrongDual (pullbackFunctional A f ψ₁) +
        (b : ℂ) • toStrongDual (pullbackFunctional A f ψ₂) := by
      rw [← hcomb]
      exact ContinuousLinearMap.ext fun x => by simp
    calc (1 : ℝ) = ‖toStrongDual φ‖ := (norm_toStrongDual_of_mem_stateSpace hφ.1).symm
      _ ≤ _ := hsplit ▸ norm_add_le _ _
      _ = _ := by simp [norm_smul, abs_of_pos ha, abs_of_pos hb]
  exact hφ.2 ((pullbackFunctional_mem_stateSpace_iff f hψ₁).2 (by nlinarith))
    ((pullbackFunctional_mem_stateSpace_iff f hψ₂).2 (by nlinarith)) ⟨a, b, ha, hb, hab, hcomb⟩

end Face

section Unitization

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A state of {lean}`Unitization ℂ A` is determined by its restriction to {lean}`A`: it takes the
value $`\lambda + \psi(a)` at $`\lambda + a`. The restriction need not be a state (it may have norm
less than one), so this is not a case of
{name}`PositiveContinuousLinearMap.eq_unitization_of_mem_stateSpace`. -/
private theorem injOn_pullbackFunctional_inr_stateSpace_aux :
    InjOn (pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A))
      (stateSpace (Unitization ℂ A)) := by
  have key {ψ : WeakDual ℂ (Unitization ℂ A)} (hψ : ψ ∈ stateSpace (Unitization ℂ A))
      (x : Unitization ℂ A) :
      ψ x = x.fst + pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) ψ x.snd := by
    have hinl : (Unitization.inl x.fst : Unitization ℂ A) = x.fst • 1 := by ext <;> simp
    conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x, hinl]
    simp [map_one_of_mem_stateSpace hψ]
  intro ψ₁ hψ₁ ψ₂ hψ₂ h
  exact DFunLike.ext _ _ fun x => by rw [key hψ₁, key hψ₂, h]

/-- A state of {lean}`Unitization ℂ A` restricting to a pure state of {lean}`A` is pure. -/
theorem mem_extremePoints_stateSpace_of_pullbackFunctional_inr {φ : WeakDual ℂ A}
    (hφ : φ ∈ extremePoints ℝ (stateSpace A)) {ψ : WeakDual ℂ (Unitization ℂ A)}
    (hψ : ψ ∈ stateSpace (Unitization ℂ A))
    (h : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) ψ = φ) :
    ψ ∈ extremePoints ℝ (stateSpace (Unitization ℂ A)) := by
  have hface := isExtreme_stateSpace_inter_preimage_pullbackFunctional
    (B := Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A) hφ
  -- the face of states restricting to `φ` is the single point `ψ`
  have hE : stateSpace (Unitization ℂ A) ∩
      pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) ⁻¹' {φ} = {ψ} :=
    Subset.antisymm (fun χ ⟨hχ, hχφ⟩ =>
      injOn_pullbackFunctional_inr_stateSpace_aux hχ hψ (hχφ.trans h.symm))
      (singleton_subset_iff.2 ⟨hψ, h⟩)
  rw [hE] at hface
  exact hface.mem_extremePoints

/-- A pure state of {lean}`Unitization ℂ A` whose restriction to {lean}`A` is a state restricts to a
pure state of {lean}`A`. -/
theorem pullbackFunctional_inr_mem_extremePoints_stateSpace {ψ : WeakDual ℂ (Unitization ℂ A)}
    (hψ : ψ ∈ extremePoints ℝ (stateSpace (Unitization ℂ A)))
    (hψA : pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) ψ ∈ stateSpace A) :
    pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) ψ ∈
      extremePoints ℝ (stateSpace A) := by
  refine ⟨hψA, fun χ₁ hχ₁ χ₂ hχ₂ hseg => ?_⟩
  obtain ⟨χ₁', hχ₁', rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hχ₁
  obtain ⟨χ₂', hχ₂', rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hχ₂
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  -- the combination `a χ₁' + b χ₂'` is a state of the unitization restricting as `ψ` does
  have hψ' : a • χ₁' + b • χ₂' = ψ := by
    refine injOn_pullbackFunctional_inr_stateSpace_aux
      (convex_stateSpace hχ₁' hχ₂' ha.le hb.le hab) hψ.1 ?_
    rw [← hcomb]
    exact DFunLike.ext _ _ fun x => by simp
  rw [hψ.2 hχ₁' hχ₂' ⟨a, b, ha, hb, hab, hψ'⟩]

end Unitization

section Unital

variable {A B F : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [AlgHomClass F ℂ A B] [StarHomClass F A B]

/-- Extension of states along an injective unital star homomorphism of unital C⋆-algebras. -/
private theorem surjOn_pullbackFunctional_stateSpace_of_unital (f : F)
    (hf : Function.Injective f) :
    SurjOn (pullbackFunctional A f) (stateSpace B) (stateSpace A) := by
  intro φ hφ
  let i : A →ₗᵢ[ℂ] B := ⟨(f : A →ₗ[ℂ] B), NonUnitalStarAlgHom.norm_map f hf⟩
  obtain ⟨ψ, hψ, hnorm⟩ := i.exists_extension_norm_eq (toStrongDual φ)
  have hrestrict (a : A) : ψ (f a) = φ a := DFunLike.congr_fun hψ a
  have h1 : ψ 1 = 1 := by
    simpa [map_one f] using (hrestrict 1).trans (map_one_of_mem_stateSpace hφ)
  refine ⟨StrongDual.toWeakDual ψ, mem_stateSpace_iff_norm_eq_one_and_map_one.2
    ⟨hnorm.trans (norm_toStrongDual_of_mem_stateSpace hφ), by simpa⟩,
    DFunLike.ext _ _ fun a => by simpa using hrestrict a⟩

/-- Extension of pure states along an injective unital star homomorphism of unital
C⋆-algebras. -/
private theorem surjOn_pullbackFunctional_extremePoints_stateSpace_of_unital (f : F)
    (hf : Function.Injective f) :
    SurjOn (pullbackFunctional A f) (extremePoints ℝ (stateSpace B))
      (extremePoints ℝ (stateSpace A)) := by
  have h := surjOn_extremePoints_image
    ((pullbackFunctional A f).restrictScalars ℝ).toContinuousAffineMap
    (isCompact_stateSpace (A := B))
  rwa [ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_restrictScalars',
    (surjOn_pullbackFunctional_stateSpace_of_unital f hf).image_eq_of_mapsTo
      (mapsTo_pullbackFunctional_stateSpace f)] at h

end Unital

section Extension

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- Restricting a state of {lean}`Unitization ℂ B` to {lean}`B` and then along {lean}`f` is
restricting it along {lean}`Unitization.starMap (NonUnitalStarAlgHom.ofClass f : A →⋆ₙₐ[ℂ] B)` and
then to {lean}`A`. -/
private theorem pullbackFunctional_pullbackFunctional_inr (f : F)
    (ψ : WeakDual ℂ (Unitization ℂ B)) :
    pullbackFunctional A f (pullbackFunctional B (Unitization.inrNonUnitalStarAlgHom ℂ B) ψ) =
      pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A)
        (pullbackFunctional (Unitization ℂ A) (Unitization.starMap (.ofClass f : A →⋆ₙₐ[ℂ] B)) ψ) :=
  DFunLike.ext _ _ fun a => by simp

/-- *Extension of states.* Along an injective star homomorphism $`f : A \to B` of C⋆-algebras, every
state of {lean}`A` is the restriction $`\varphi \circ f` of a state $`\varphi` of {lean}`B`. Neither
{lean}`A`, {lean}`B` nor {lean}`f` need be unital. -/
theorem surjOn_pullbackFunctional_stateSpace (f : F) (hf : Function.Injective f) :
    SurjOn (pullbackFunctional A f) (stateSpace B) (stateSpace A) := by
  intro φ hφ
  obtain ⟨φ', hφ', rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hφ
  obtain ⟨ψ', hψ', rfl⟩ := surjOn_pullbackFunctional_stateSpace_of_unital
    (Unitization.starMap (.ofClass f : A →⋆ₙₐ[ℂ] B)) (Unitization.starMap_injective hf) hφ'
  rw [← pullbackFunctional_pullbackFunctional_inr] at hφ ⊢
  exact ⟨_,
    pullbackFunctional_mem_stateSpace_of_pullbackFunctional_pullbackFunctional_mem_stateSpace f _
      hψ' hφ, rfl⟩

/-- *Extension of pure states.* Along an injective star homomorphism $`f : A \to B` of C⋆-algebras,
every pure state of {lean}`A` is the restriction $`\varphi \circ f` of a pure state $`\varphi` of
{lean}`B`. Neither {lean}`A`, {lean}`B` nor {lean}`f` need be unital. -/
theorem surjOn_pullbackFunctional_extremePoints_stateSpace (f : F) (hf : Function.Injective f) :
    SurjOn (pullbackFunctional A f) (extremePoints ℝ (stateSpace B))
      (extremePoints ℝ (stateSpace A)) := by
  intro φ hφ
  obtain ⟨φ', hφ', rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hφ.1
  obtain ⟨ψ', hψ', rfl⟩ := surjOn_pullbackFunctional_extremePoints_stateSpace_of_unital
    (Unitization.starMap (.ofClass f : A →⋆ₙₐ[ℂ] B)) (Unitization.starMap_injective hf)
    (mem_extremePoints_stateSpace_of_pullbackFunctional_inr hφ hφ' rfl)
  rw [← pullbackFunctional_pullbackFunctional_inr] at hφ ⊢
  exact ⟨_, pullbackFunctional_inr_mem_extremePoints_stateSpace hψ'
    (pullbackFunctional_mem_stateSpace_of_pullbackFunctional_pullbackFunctional_mem_stateSpace f _
      hψ'.1 hφ.1), rfl⟩

end Extension

end TauCeti

namespace StarSubalgebra

open TauCeti

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- *Extension of states from a C⋆-subalgebra.* Every state of a closed star subalgebra {lean}`S` of
a unital C⋆-algebra {lean}`A`, containing the unit of {lean}`A`, is the restriction of a state of
{lean}`A`. -/
theorem exists_mem_stateSpace_forall_apply_coe_eq (S : StarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {φ : WeakDual ℂ S} (hφ : φ ∈ stateSpace S) :
    ∃ ψ ∈ stateSpace A, ∀ s : S, ψ s = φ s := by
  obtain ⟨ψ, hψ, rfl⟩ := surjOn_pullbackFunctional_stateSpace S.subtype Subtype.val_injective hφ
  exact ⟨ψ, hψ, fun s => (pullbackFunctional_apply S.subtype ψ s).symm⟩

/-- *Extension of pure states from a C⋆-subalgebra.* Every pure state of a closed star subalgebra
{lean}`S` of a unital C⋆-algebra {lean}`A`, containing the unit of {lean}`A`, is the restriction of
a pure state of {lean}`A`. -/
theorem exists_mem_extremePoints_stateSpace_forall_apply_coe_eq (S : StarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {φ : WeakDual ℂ S} (hφ : φ ∈ extremePoints ℝ (stateSpace S)) :
    ∃ ψ ∈ extremePoints ℝ (stateSpace A), ∀ s : S, ψ s = φ s := by
  obtain ⟨ψ, hψ, rfl⟩ :=
    surjOn_pullbackFunctional_extremePoints_stateSpace S.subtype Subtype.val_injective hφ
  exact ⟨ψ, hψ, fun s => (pullbackFunctional_apply S.subtype ψ s).symm⟩

end StarSubalgebra

namespace NonUnitalStarSubalgebra

open TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- *Extension of states from a nonunital C⋆-subalgebra.* Every state of a closed star subalgebra
{lean}`S` of a C⋆-algebra {lean}`A` is the restriction of a state of {lean}`A`. Neither {lean}`S`
nor {lean}`A` need be unital. -/
theorem exists_mem_stateSpace_forall_apply_coe_eq (S : NonUnitalStarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {φ : WeakDual ℂ S} (hφ : φ ∈ stateSpace S) :
    ∃ ψ ∈ stateSpace A, ∀ s : S, ψ s = φ s := by
  obtain ⟨ψ, hψ, rfl⟩ := surjOn_pullbackFunctional_stateSpace
    (NonUnitalStarSubalgebraClass.subtype S) Subtype.val_injective hφ
  exact ⟨ψ, hψ, fun s => by simp⟩

/-- *Extension of pure states from a nonunital C⋆-subalgebra.* Every pure state of a closed star
subalgebra {lean}`S` of a C⋆-algebra {lean}`A` is the restriction of a pure state of {lean}`A`.
Neither {lean}`S` nor {lean}`A` need be unital. -/
theorem exists_mem_extremePoints_stateSpace_forall_apply_coe_eq (S : NonUnitalStarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {φ : WeakDual ℂ S} (hφ : φ ∈ extremePoints ℝ (stateSpace S)) :
    ∃ ψ ∈ extremePoints ℝ (stateSpace A), ∀ s : S, ψ s = φ s := by
  obtain ⟨ψ, hψ, rfl⟩ := surjOn_pullbackFunctional_extremePoints_stateSpace
    (NonUnitalStarSubalgebraClass.subtype S) Subtype.val_injective hφ
  exact ⟨ψ, hψ, fun s => by simp⟩

end NonUnitalStarSubalgebra

open Filter Topology
open scoped NNReal

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section Hom

variable {B F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F B A] [NonUnitalAlgHomClass F ℂ B A] [StarHomClass F B A]

omit [StarOrderedRing A] [StarOrderedRing B] in
/-- A positive functional {lean}`γ` on {lean}`A` with $`\|\gamma\| \le \|\tau\|` that restricts
along a star homomorphism $`f : B \to A` to a positive functional {lean}`τ` of {lean}`B` has
$`\|\gamma\| = \|\tau\|`. -/
theorem norm_eq_of_apply_map_eq (f : F) {τ : B →P[ℂ] ℂ} {γ : A →P[ℂ] ℂ}
    (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : B →L[ℂ] ℂ)‖) (h : ∀ b, γ (f b) = τ b) :
    ‖(γ : A →L[ℂ] ℂ)‖ = ‖(τ : B →L[ℂ] ℂ)‖ := by
  refine le_antisymm hγ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b ↦ ?_)
  rw [coe_toContinuousLinearMap, ← h b]
  exact ((γ : A →L[ℂ] ℂ).le_opNorm (f b)).trans
    (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le f b) (norm_nonneg _))

/-- *The extension formula.* If a positive functional {lean}`γ` on {lean}`A` with
$`\|\gamma\| \le \|\tau\|` restricts along a star homomorphism $`f : B \to A` to a positive
functional {lean}`τ` of {lean}`B`, then $`\gamma(a) = \lim_e \gamma(f(e) a f(e))` along every
increasing approximate unit $`e` of {lean}`B`. -/
theorem tendsto_apply_map_mul_mul_map (f : F) {τ : B →P[ℂ] ℂ} {γ : A →P[ℂ] ℂ}
    (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : B →L[ℂ] ℂ)‖) (h : ∀ b, γ (f b) = τ b) {l : Filter B}
    (hl : l.IsIncreasingApproximateUnit) (a : A) :
    Tendsto (fun e : B ↦ γ (f e * a * f e)) l (𝓝 (γ a)) := by
  have hN := norm_eq_of_apply_map_eq f hγ h
  set N := ‖(τ : B →L[ℂ] ℂ)‖
  have hlim : Tendsto (fun e : B ↦ 2 * Real.sqrt (N * (N - (τ e).re)) * ‖a‖) l (𝓝 0) := by
    have hre : Tendsto (fun e : B ↦ (τ e).re) l (𝓝 N) := by
      simpa [Function.comp_def] using
        (Complex.continuous_re.tendsto _).comp (τ.tendsto_nhds_opNorm hl)
    have := ((((hre.const_sub N).const_mul N).sqrt).const_mul 2).mul_const ‖a‖
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he he1
  rw [norm_sub_rev, ← hN, ← h e]
  exact norm_apply_sub_apply_mul_mul_le γ (map_nonneg f he)
    ((NonUnitalStarAlgHom.norm_apply_le f e).trans he1) a

/-- *Uniqueness of the extension.* Let $`f : B \to A` be a star homomorphism whose range absorbs
$`f(b)\, a\, f(b)` for all $`b` and $`a` (as for the inclusion of a closed ideal, or of a hereditary
subalgebra). Two positive functionals {lean}`γ₁`, {lean}`γ₂` on {lean}`A` of norm at most
$`\|\tau\|` that restrict along {lean}`f` to the same positive functional {lean}`τ` of {lean}`B` are
equal. -/
theorem eq_of_apply_map_eq (f : F) (hf : ∀ (b : B) (a : A), ∃ c, f c = f b * a * f b)
    {τ : B →P[ℂ] ℂ} {γ₁ γ₂ : A →P[ℂ] ℂ} (hγ₁ : ‖(γ₁ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : B →L[ℂ] ℂ)‖)
    (hγ₂ : ‖(γ₂ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : B →L[ℂ] ℂ)‖) (h₁ : ∀ b, γ₁ (f b) = τ b)
    (h₂ : ∀ b, γ₂ (f b) = τ b) : γ₁ = γ₂ := by
  have hl := CStarAlgebra.increasingApproximateUnit (A := B)
  have := hl.neBot
  refine ext fun a ↦ tendsto_nhds_unique (tendsto_apply_map_mul_mul_map f hγ₁ h₁ hl a) ?_
  refine (tendsto_apply_map_mul_mul_map f hγ₂ h₂ hl a).congr fun e ↦ ?_
  obtain ⟨c, hc⟩ := hf e a
  rw [← hc, h₁, h₂]

/-- A positive functional of norm one on {lean}`B` is the restriction, along an injective star
homomorphism $`f : B \to A`, of a positive functional of norm one on {lean}`A`. -/
private theorem exists_apply_map_eq_of_norm_eq_one (f : F) (hf : Function.Injective f)
    {τ : B →P[ℂ] ℂ} (hτ : ‖(τ : B →L[ℂ] ℂ)‖ = 1) :
    ∃ γ : A →P[ℂ] ℂ, ‖(γ : A →L[ℂ] ℂ)‖ = 1 ∧ ∀ b, γ (f b) = τ b := by
  have hτ' : StrongDual.toWeakDual (τ : B →L[ℂ] ℂ) ∈ TauCeti.stateSpace B := by
    rwa [toWeakDual_mem_stateSpace_iff]
  obtain ⟨φ, hφ, hφτ⟩ := TauCeti.surjOn_pullbackFunctional_stateSpace f hf hτ'
  obtain ⟨ω, hω1, hωφ⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  refine ⟨PositiveContinuousLinearMap.ofClass ω, hω1, fun b ↦ ?_⟩
  have h1 := DFunLike.congr_fun hφτ b
  have h2 := DFunLike.congr_fun hωφ (f b)
  simp only [TauCeti.pullbackFunctional_apply, StrongDual.toWeakDual_apply] at h1 h2
  rw [← h2] at h1
  simpa using h1

/-- *Existence of the extension.* Every positive functional {lean}`τ` on {lean}`B` is the
restriction, along an injective star homomorphism $`f : B \to A`, of a positive functional on
{lean}`A` of the same norm. -/
theorem exists_apply_map_eq (f : F) (hf : Function.Injective f) (τ : B →P[ℂ] ℂ) :
    ∃ γ : A →P[ℂ] ℂ, ‖(γ : A →L[ℂ] ℂ)‖ = ‖(τ : B →L[ℂ] ℂ)‖ ∧ ∀ b, γ (f b) = τ b := by
  -- for `τ ≠ 0`, extend the state `τ / ‖τ‖` and rescale
  set c := ‖(τ : B →L[ℂ] ℂ)‖₊ with hc
  rcases eq_zero_or_pos c with h0 | hc0
  · have hτ : (τ : B →L[ℂ] ℂ) = 0 := nnNorm_eq_zero.mp h0
    refine ⟨0, by simp [hτ], fun b ↦ ?_⟩
    simpa using (DFunLike.congr_fun hτ b).symm
  obtain ⟨γ, hγ, h⟩ := exists_apply_map_eq_of_norm_eq_one f hf (τ := c⁻¹ • τ) (by
    rw [opNorm_smul, ← coe_nnNorm, ← hc, ← NNReal.coe_mul, inv_mul_cancel₀ hc0.ne',
      NNReal.coe_one])
  refine ⟨c • γ, by rw [opNorm_smul, hγ, mul_one, hc, coe_nnNorm], fun b ↦ ?_⟩
  rw [smul_apply, h, smul_apply, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]

end Hom

section Unitization

/-- *The unitization extension is the extension from $`A \subseteq A^{+1}`.* A positive functional
of norm at most $`\|\tau\|` on {lean}`Unitization ℂ A` that restricts to {lean}`τ` on {lean}`A` is
the unitization extension $`\tau^{+1}`. -/
theorem eq_unitization_of_apply_inr_eq {τ : A →P[ℂ] ℂ} {γ : Unitization ℂ A →P[ℂ] ℂ}
    (hγ : ‖(γ : Unitization ℂ A →L[ℂ] ℂ)‖ ≤ ‖(τ : A →L[ℂ] ℂ)‖) (h : ∀ a : A, γ a = τ a) :
    γ = τ.unitization :=
  eq_of_apply_map_eq (Unitization.inrNonUnitalStarAlgHom ℂ A)
    (fun b x ↦ ⟨x.fst • b * b + b * x.snd * b, by ext <;> simp [add_mul, smul_mul_assoc]⟩) hγ
    (norm_unitization τ).le (fun a ↦ by rw [Unitization.inrNonUnitalStarAlgHom_apply, h])
    (fun a ↦ by rw [Unitization.inrNonUnitalStarAlgHom_apply, unitization_apply_inr])

/-- *The extension formula for the unitization.* For a positive functional {lean}`τ` of {lean}`A`,
$`\tau^{+1}(x) = \lim_e \tau^{+1}(e x e)` along every increasing approximate unit $`e` of {lean}`A`;
here $`e x e` lies in {lean}`A`, where $`\tau^{+1}` is {lean}`τ`. -/
theorem tendsto_unitization_apply_inr_mul_mul_inr (τ : A →P[ℂ] ℂ) {l : Filter A}
    (hl : l.IsIncreasingApproximateUnit) (x : Unitization ℂ A) :
    Tendsto (fun e : A ↦ τ.unitization ((e : Unitization ℂ A) * x * e)) l
      (𝓝 (τ.unitization x)) := by
  simpa only [Unitization.inrNonUnitalStarAlgHom_apply] using
    tendsto_apply_map_mul_mul_map (Unitization.inrNonUnitalStarAlgHom ℂ A) (norm_unitization τ).le
      (fun a ↦ by rw [Unitization.inrNonUnitalStarAlgHom_apply, unitization_apply_inr]) hl x

end Unitization

end PositiveContinuousLinearMap
