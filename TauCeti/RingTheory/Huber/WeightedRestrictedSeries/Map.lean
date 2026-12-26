/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of $`A\langle X\rangle_T` in the coefficient ring

A continuous ring homomorphism $`\varphi : A \to B` carrying each source weight $`T(i)` into a
target weight $`S(i)` carries $`T`-restricted power series to $`S`-restricted ones, and therefore
induces a continuous ring homomorphism {forward (full := TauCeti.Huber.weightedMap)}`weightedMap`
from $`A\langle X\rangle_T` to $`B\langle X\rangle_S` acting coefficientwise.

This is functoriality in the coefficient ring (keeping the variables fixed); changing the variables
is in {module -checked}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Rename`, and the behaviour
of {name}`TauCeti.Huber.weightMul` and {name}`TauCeti.Huber.IsWeightFamily` under $`\varphi` is in
{module}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Weight`.

## Main definitions

* {forward}`TauCeti.Huber.weightedMap`: the induced morphism the ring homomorphism from
  $`A\langle X\rangle_T` to $`B\langle X\rangle_S`.

## Main results

* {forward}`TauCeti.Huber.IsWeightedRestricted.map`: restrictedness is preserved by continuous ring
  maps compatible with the weights.
* {forward}`TauCeti.Huber.coe_weightedMap`,
  {forward (full := TauCeti.Huber.weightedMap_weightedC)}`weightedMap_weightedC`, and
  {forward (full := TauCeti.Huber.weightedMap_weightedX)}`weightedMap_weightedX`: action on
  coefficients, constants, and variables.
* {forward}`TauCeti.Huber.continuous_weightedMap`: the induced map is continuous.
* {forward}`TauCeti.Huber.weightedMap_id` and
  {forward (full := TauCeti.Huber.weightedMap_comp)}`weightedMap_comp`: identity and composition
  laws.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_], Remark and Definition 5.48 and equation (5.6.1).
-/

open Filter Topology

namespace TauCeti.Huber

public section

variable {k : ℕ} {A : Type*} [CommRing A] {B : Type*} [CommRing B]
  [TopologicalSpace A] [TopologicalSpace B]

/-- *Restrictedness is functorial*: a continuous ring map carrying each $`T(i)` into $`S(i)`
carries {lean}`T`-restricted series to {lean}`S`-restricted ones. -/
theorem IsWeightedRestricted.map {φ : A →+* B} (hφ : Continuous φ) {T : Fin k → Set A}
    {S : Fin k → Set B} (hTS : ∀ i, φ '' T i ⊆ S i) {f : MvPowerSeries (Fin k) A}
    (hf : IsWeightedRestricted T f) :
    IsWeightedRestricted S (MvPowerSeries.map φ f) := by
  -- continuity is used exactly once: `φ ⁻¹' V` is the *open* subgroup `hf` gets applied to
  rw [isWeightedRestricted_iff]
  intro V
  filter_upwards
    [isWeightedRestricted_iff.mp hf (OpenAddSubgroup.comap (φ : A →+ B) hφ V)] with ν hν
  rw [MvPowerSeries.coeff_map]
  exact φ.map_weightMul_le hTS ν le_rfl ⟨_, hν, rfl⟩

/-- *The induced morphism $`A\langle X\rangle_T \to B\langle X\rangle_S`*: a continuous ring map
$`\varphi : A \to B` carrying each weight $`T(i)` into $`S(i)` induces one, acting coefficientwise.

The two weight families are given independently rather than taking $`S(i) := \varphi(T(i))` (the
image of $`T(i)` under $`\varphi`), because the image of a weight family need not be one. -/
noncomputable def weightedMap [NonarchimedeanRing A] [NonarchimedeanRing B] {φ : A →+* B}
    (hφ : Continuous φ) {T : Fin k → Set A} {S : Fin k → Set B} (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) :
    weightedRestrictedSubring T hT →+* weightedRestrictedSubring S hS :=
  (MvPowerSeries.map φ).restrict _ _ fun _ hf ↦
    mem_weightedRestrictedSubring.mpr ((mem_weightedRestrictedSubring.mp hf).map hφ hTS)

/-- {name}`weightedMap` is {name}`MvPowerSeries.map` with its codomain cut down, so its values
coerce back to the coefficientwise map. -/
@[simp]
theorem coe_weightedMap [NonarchimedeanRing A] [NonarchimedeanRing B] {φ : A →+* B}
    (hφ : Continuous φ) {T : Fin k → Set A} {S : Fin k → Set B} {hT : IsWeightFamily T}
    {hS : IsWeightFamily S} (hTS : ∀ i, φ '' T i ⊆ S i) (f : weightedRestrictedSubring T hT) :
    (weightedMap hφ hT hS hTS f : MvPowerSeries (Fin k) B) =
      MvPowerSeries.map φ (f : MvPowerSeries (Fin k) A) := (rfl)

/-- {name}`weightedMap` is compatible with the constant-series embeddings. -/
@[simp]
theorem weightedMap_weightedC [NonarchimedeanRing A] [NonarchimedeanRing B] {φ : A →+* B}
    (hφ : Continuous φ) {T : Fin k → Set A} {S : Fin k → Set B} {hT : IsWeightFamily T}
    {hS : IsWeightFamily S} (hTS : ∀ i, φ '' T i ⊆ S i) (a : A) :
    weightedMap hφ hT hS hTS (weightedC T hT a) = weightedC S hS (φ a) :=
  Subtype.ext (by simp [MvPowerSeries.map_C])

/-- *{name}`weightedMap` is continuous*, so the induced morphism is one of _topological_ rings
rather than of the underlying rings only. -/
theorem continuous_weightedMap [NonarchimedeanRing A] [NonarchimedeanRing B] {φ : A →+* B}
    (hφ : Continuous φ) {T : Fin k → Set A} {S : Fin k → Set B} (hT : IsWeightFamily T)
    (hS : IsWeightFamily S) (hTS : ∀ i, φ '' T i ⊆ S i) :
    Continuous (weightedMap hφ hT hS hTS) := by
  -- the basic neighbourhood at `U = φ ⁻¹' V`, open by `hφ`, lands inside `V⟨X⟩`
  refine continuous_of_continuousAt_zero (weightedMap hφ hT hS hTS) ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_weightedTopology hS).tendsto_right_iff]
  intro V _
  refine Filter.mem_of_superset
    ((hasBasis_nhds_zero_weightedTopology hT).mem_of_mem (i := OpenAddSubgroup.comap
      (φ : A →+ B) hφ V) trivial) fun f hf ↦ ?_
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_weightedNhd] at hf ⊢
  intro ν
  rw [coe_weightedMap, MvPowerSeries.coeff_map]
  exact φ.map_weightMul_le hTS ν le_rfl ⟨_, hf ν, rfl⟩

/-- *The identity law*: the map induced by {name}`RingHom.id` is the identity. -/
@[simp]
theorem weightedMap_id [NonarchimedeanRing A] {T : Fin k → Set A} (hT : IsWeightFamily T) :
    weightedMap (φ := RingHom.id A) (by simpa only [RingHom.coe_id] using continuous_id) hT hT
        (fun _ ↦ by simpa only [RingHom.coe_id] using (Set.image_id _).subset)
      = RingHom.id (weightedRestrictedSubring T hT) := by
  refine RingHom.ext fun f ↦ Subtype.ext ?_
  rw [coe_weightedMap, MvPowerSeries.map_id]
  rfl

/-- *The composition law*: the map induced by a composite is the composite of the induced maps. With
{name}`weightedMap_id` this is what makes $`A\langle X\rangle_T` functorial in the pair $`(A, T)`.
-/
theorem weightedMap_comp [NonarchimedeanRing A] [NonarchimedeanRing B] {C : Type*} [CommRing C]
    [TopologicalSpace C] [NonarchimedeanRing C] {φ : A →+* B} {ψ : B →+* C} (hφ : Continuous φ)
    (hψ : Continuous ψ) {T : Fin k → Set A} {S : Fin k → Set B} {R : Fin k → Set C}
    (hT : IsWeightFamily T) (hS : IsWeightFamily S) (hR : IsWeightFamily R)
    (hTS : ∀ i, φ '' T i ⊆ S i) (hSR : ∀ i, ψ '' S i ⊆ R i) :
    weightedMap (φ := ψ.comp φ) (by simpa only [RingHom.coe_comp] using hψ.comp hφ) hT hR
        (fun i ↦ by
          simpa only [RingHom.coe_comp, Set.image_comp] using
            (Set.image_mono (hTS i)).trans (hSR i))
      = (weightedMap hψ hS hR hSR).comp (weightedMap hφ hT hS hTS) := by
  refine RingHom.ext fun f ↦ Subtype.ext ?_
  rw [coe_weightedMap, MvPowerSeries.map_comp]
  rfl

/-- {name}`weightedMap` fixes the variables. -/
@[simp]
theorem weightedMap_weightedX [NonarchimedeanRing A] [NonarchimedeanRing B] {φ : A →+* B}
    (hφ : Continuous φ) {T : Fin k → Set A} {S : Fin k → Set B} {hT : IsWeightFamily T}
    {hS : IsWeightFamily S} (hTS : ∀ i, φ '' T i ⊆ S i) (i : Fin k) :
    weightedMap hφ hT hS hTS (weightedX T hT i) = weightedX S hS i :=
  Subtype.ext (by simp [MvPowerSeries.map_X])

end

end TauCeti.Huber
