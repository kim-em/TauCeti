/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.Comparison.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Quotient

import TauCeti.Logic.Equiv.Basic
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Kernel
import TauCeti.Topology.Algebra.GroupCompletion
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels and bounded lifts across the Huber–Gauss restricted-series comparison

Under the unit-radius Gauss comparisons
{name (full := TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv)}`restrictedMvPowerSeriesGaussEquiv`
and
{name (full := TauCeti.Huber.restrictedMvPowerSeriesCompletionGaussEquiv)}`restrictedMvPowerSeriesCompletionGaussEquiv`,
coefficientwise kernels, continuous additive lifts, and norm-controlled preimages of restricted
power series transport directly between Mathlib's Gauss-normed subring
{name}`MvPowerSeries.IsRestricted.subring` and the Huber carriers
{name (full := TauCeti.Huber.weightedRestrictedSubring)}`weightedRestrictedSubring` and
{forward_lean (ns := TauCeti.Huber)}`restrictedMvPowerSeriesCompletion`:

* *Coefficientwise kernels under the Gauss comparison:* over a complete ultrametric normed
  commutative ring $`R` (without requiring completeness of $`S`),
  {name (full := TauCeti.Huber.weightedMapCompletion)}`weightedMapCompletion` kills an element of
  $`R\langle X_1, \ldots, X_k\rangle` if and only if every coefficient of its compared series lies
  in the kernel {name}`RingHom.ker` of $`\varphi`
  ({forward (full := TauCeti.Huber.mem_ker_weightedMapCompletion_iff_restrictedMvPowerSeriesCompletionGaussEquiv)}`mem_ker_weightedMapCompletion_iff_restrictedMvPowerSeriesCompletionGaussEquiv`),
  matching the general-weight kernel and injectivity results in
  {module}`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Kernel`.
* *Continuous additive lifts:* a bounded additive map $`\psi` from $`S` to $`R` induces continuous
  additive maps {forward (full := TauCeti.Huber.weightedAddMap)}`weightedAddMap` on
  {name (full := TauCeti.Huber.weightedRestrictedSubring)}`weightedRestrictedSubring` and
  {forward (full := TauCeti.Huber.weightedAddMapCompletion)}`weightedAddMapCompletion` on
  {forward_lean (ns := TauCeti.Huber)}`restrictedMvPowerSeriesCompletion` (defined without
  completeness hypotheses via {name}`AddMonoidHom.completion`). Both are functorial
  ({forward (full := TauCeti.Huber.weightedAddMap_id)}`weightedAddMap_id`,
  {forward (full := TauCeti.Huber.weightedAddMap_comp)}`weightedAddMap_comp`,
  {forward (full := TauCeti.Huber.weightedAddMapCompletion_id)}`weightedAddMapCompletion_id`,
  {forward (full := TauCeti.Huber.weightedAddMapCompletion_comp)}`weightedAddMapCompletion_comp`),
  agree with {name (full := TauCeti.Huber.weightedMap)}`weightedMap` and
  {name (full := TauCeti.Huber.weightedMapCompletion)}`weightedMapCompletion` on bounded ring
  homomorphisms, commute with the Gauss comparisons
  ({forward (full := TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv_weightedAddMap)}`restrictedMvPowerSeriesGaussEquiv_weightedAddMap`,
  {forward (full := TauCeti.Huber.restrictedMvPowerSeriesCompletionGaussEquiv_weightedAddMapCompletion)}`restrictedMvPowerSeriesCompletionGaussEquiv_weightedAddMapCompletion`),
  obey the same norm bound $`L`, are continuous
  ({forward (full := TauCeti.Huber.continuous_weightedAddMap)}`continuous_weightedAddMap`,
  {forward (full := TauCeti.Huber.continuous_weightedAddMapCompletion)}`continuous_weightedAddMapCompletion`),
  and satisfy the additive right-inverse property when $`\psi` is a right inverse to $`\varphi`
  ({forward (full := TauCeti.Huber.rightInverse_weightedAddMap)}`rightInverse_weightedAddMap`,
  {forward (full := TauCeti.Huber.rightInverse_weightedAddMapCompletion)}`rightInverse_weightedAddMapCompletion`).
* *Bounded, sharp approximate, and exact Gauss-norm lifts:* uniformly $`L`-bounded, sharp
  approximate ($`\|b\| + \varepsilon`), and exact norm-attaining coefficient lifts transfer across
  both Huber carriers with the same compared Gauss-norm bounds.

## Main definitions

* {forward}`TauCeti.Huber.weightedAddMap`: the continuous additive map on trivial-weight Huber
  restricted series induced by a bounded additive map $`\psi` from $`S` to $`R`.
* {forward}`TauCeti.Huber.weightedAddMapCompletion`: its continuous extension to completed Huber
  restricted-series algebras an additive map from $`S\langle X_1, \ldots, X_k\rangle` to
  $`R\langle X_1, \ldots, X_k\rangle`.

## Main results

* {forward}`TauCeti.Huber.ker_weightedMapCompletion_eq_comap_restrictedMvPowerSeriesCompletionGaussEquiv`
  and
  {forward}`TauCeti.Huber.mem_ker_weightedMapCompletion_iff_restrictedMvPowerSeriesCompletionGaussEquiv`:
  coefficientwise kernel of
  {name (full := TauCeti.Huber.weightedMapCompletion)}`weightedMapCompletion` under the completed
  Gauss comparison over a complete ultrametric base $`R`.
* {forward}`TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv_weightedAddMap` and
  {forward}`TauCeti.Huber.restrictedMvPowerSeriesCompletionGaussEquiv_weightedAddMapCompletion`:
  naturality of {forward (full := TauCeti.Huber.weightedAddMap)}`weightedAddMap` and
  {forward (full := TauCeti.Huber.weightedAddMapCompletion)}`weightedAddMapCompletion` under the
  Gauss comparisons.
* {forward}`TauCeti.Huber.continuous_weightedAddMap`,
  {forward}`TauCeti.Huber.continuous_weightedAddMapCompletion`,
  {forward}`TauCeti.Huber.rightInverse_weightedAddMap`, and
  {forward}`TauCeti.Huber.rightInverse_weightedAddMapCompletion`: continuity and additive
  right-inverse properties for {forward (full := TauCeti.Huber.weightedAddMap)}`weightedAddMap` and
  {forward (full := TauCeti.Huber.weightedAddMapCompletion)}`weightedAddMapCompletion`.
* {forward}`TauCeti.Huber.exists_weightedMapCompletion_eq_and_norm_le`,
  {forward}`TauCeti.Huber.exists_weightedMapCompletion_eq_and_norm_lt_add`, and
  {forward}`TauCeti.Huber.exists_weightedMapCompletion_eq_and_norm_eq`: bounded, sharp approximate,
  and exact Gauss-norm lifts on completed Huber restricted-series algebras.
-/

public section

namespace TauCeti.Huber

open _root_.MvPowerSeries TauCeti.MvPowerSeries
open scoped Topology

variable {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]

section Kernels

variable {φ : R →+* S} (hφc : Continuous φ)

/-- The kernel of {name}`weightedMap` at trivial weights is the preimage under the Gauss comparison
of the kernel of {name}`restrictedMap`. -/
theorem ker_weightedMap_eq_comap_restrictedMvPowerSeriesGaussEquiv {C : ℝ}
    (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖) :
    RingHom.ker (weightedMap (k := k) hφc isWeightFamily_one_weight
      isWeightFamily_one_weight (fun _ ↦ by simp)) =
      (RingHom.ker (restrictedMap (c := fun _ : Fin k ↦ (1 : ℝ)) φ hφ)).comap
        (restrictedMvPowerSeriesGaussEquiv (n := k) (R := R)) := by
  ext f
  simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe,
    ← restrictedMvPowerSeriesGaussEquiv_weightedMap hφc hφ]
  exact (restrictedMvPowerSeriesGaussEquiv (n := k) (R := S)).map_eq_zero_iff.symm

variable [CompleteSpace R]

/-- *Coefficientwise kernel of {name}`weightedMapCompletion` under the Gauss comparison.* Over a
complete ultrametric normed commutative ring {lean}`R`, an element of
$`R\langle X_1, \ldots, X_k\rangle` lies in
{lean}`RingHom.ker (weightedMapCompletion hφc isWeightFamily_one_weight isWeightFamily_one_weight (fun _ ↦ by simp))`
if and only if every coefficient of its compared series lies in {lean}`RingHom.ker φ`. -/
theorem mem_ker_weightedMapCompletion_iff_restrictedMvPowerSeriesCompletionGaussEquiv
    (f : restrictedMvPowerSeriesCompletion k R) :
    f ∈ RingHom.ker (weightedMapCompletion hφc isWeightFamily_one_weight
      isWeightFamily_one_weight (fun _ ↦ by simp)) ↔
      ∀ ν, coeff ν (restrictedMvPowerSeriesCompletionGaussEquiv f :
        MvPowerSeries (Fin k) R) ∈ RingHom.ker φ := by
  rw [mem_ker_weightedMapCompletion_iff hφc f]
  have hcoe :
      ((UniformSpace.Completion.completeRingEquivSelf
        (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set R)) isWeightFamily_one_weight) f :
        weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set R)) isWeightFamily_one_weight) :
        MvPowerSeries (Fin k) R) =
      (restrictedMvPowerSeriesCompletionGaussEquiv f : MvPowerSeries (Fin k) R) := by
    conv_lhs => rw [← restrictedMvPowerSeriesCompletionGaussEquiv.symm_apply_apply f]
    rw [restrictedMvPowerSeriesCompletionGaussEquiv_symm_apply,
      UniformSpace.Completion.completeRingEquivSelf_coe, coe_restrictedMvPowerSeriesGaussEquiv_symm]
  rw [hcoe]

/-- Over a complete ultrametric normed commutative ring {lean}`R`, the kernel of
{name}`weightedMapCompletion` at trivial weights is the preimage under the completed Gauss
comparison of the kernel of {name}`restrictedMap`. -/
theorem ker_weightedMapCompletion_eq_comap_restrictedMvPowerSeriesCompletionGaussEquiv {C : ℝ}
    (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖) :
    RingHom.ker (weightedMapCompletion (k := k) hφc isWeightFamily_one_weight
      isWeightFamily_one_weight (fun _ ↦ by simp)) =
      (RingHom.ker (restrictedMap (c := fun _ : Fin k ↦ (1 : ℝ)) φ hφ)).comap
        (restrictedMvPowerSeriesCompletionGaussEquiv (n := k) (R := R)) := by
  ext f
  rw [Ideal.mem_comap, mem_ker_restrictedMap_iff,
    mem_ker_weightedMapCompletion_iff_restrictedMvPowerSeriesCompletionGaussEquiv hφc f,
    RingHom.coe_coe]

end Kernels

section AdditiveLift

variable (ψ : S →+ R) {L : ℝ} (hψ : ∀ b, ‖ψ b‖ ≤ L * ‖b‖)

/-- *Continuous additive lift on Huber restricted series.* A bounded additive map {lean}`ψ : S →+ R`
acts coefficientwise on the trivial-weight Huber restricted-series subring, transported from
{name}`TauCeti.MvPowerSeries.restrictedAddMap` across the identity Gauss comparison. -/
noncomputable def weightedAddMap :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set S)) isWeightFamily_one_weight →+
      weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set R)) isWeightFamily_one_weight :=
  (restrictedMvPowerSeriesGaussEquiv (n := k) (R := R)).symm.toAddMonoidHom.comp
    ((restrictedAddMap (c := fun _ : Fin k ↦ (1 : ℝ)) ψ hψ).comp
      (restrictedMvPowerSeriesGaussEquiv (n := k) (R := S)).toAddMonoidHom)

/-- The Gauss comparison intertwines {name}`weightedAddMap` with {name}`restrictedAddMap`. -/
@[simp]
theorem restrictedMvPowerSeriesGaussEquiv_weightedAddMap
    (g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set S)) isWeightFamily_one_weight) :
    restrictedMvPowerSeriesGaussEquiv (weightedAddMap ψ hψ g) =
      restrictedAddMap ψ hψ (restrictedMvPowerSeriesGaussEquiv g) :=
  (restrictedMvPowerSeriesGaussEquiv (n := k) (R := R)).apply_symm_apply _

/-- {name}`weightedAddMap` applies {lean}`ψ` to each power-series coefficient. -/
@[simp]
theorem coeff_weightedAddMap
    (g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set S)) isWeightFamily_one_weight)
    (ν : Fin k →₀ ℕ) :
    coeff ν (weightedAddMap ψ hψ g : MvPowerSeries (Fin k) R) =
      ψ (coeff ν (g : MvPowerSeries (Fin k) S)) := by
  rw [← coe_restrictedMvPowerSeriesGaussEquiv, restrictedMvPowerSeriesGaussEquiv_weightedAddMap,
    coeff_restrictedAddMap, coe_restrictedMvPowerSeriesGaussEquiv]

/-- {name}`weightedAddMap` sends the constant series $`\operatorname{weightedC}(b)` to
$`\operatorname{weightedC}(\psi(b))`. -/
@[simp]
theorem weightedAddMap_weightedC (b : S) :
    weightedAddMap (k := k) ψ hψ (weightedC _ isWeightFamily_one_weight b) =
      weightedC _ isWeightFamily_one_weight (ψ b) :=
  Subtype.ext <| MvPowerSeries.ext fun ν ↦ by
    simp only [coeff_weightedAddMap, coe_weightedC, coeff_C]
    split_ifs <;> simp

/-- An injective bounded additive map induces an injective additive map on trivial-weight Huber
restricted series. -/
theorem weightedAddMap_injective (hψinj : Function.Injective ψ) :
    Function.Injective (weightedAddMap (k := k) ψ hψ) := fun _ _ h ↦
  Subtype.ext <| MvPowerSeries.ext fun ν ↦ hψinj <| by
    simpa only [coeff_weightedAddMap] using congrArg
      (fun f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set R))
        isWeightFamily_one_weight ↦ coeff ν (f : MvPowerSeries (Fin k) R)) h

/-- The identity additive homomorphism induces the identity on trivial-weight Huber restricted
series. -/
@[simp]
theorem weightedAddMap_id {L : ℝ} (hL : ∀ r : R, ‖AddMonoidHom.id R r‖ ≤ L * ‖r‖) :
    weightedAddMap (k := k) (AddMonoidHom.id R) hL = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- The additive map on Huber restricted series induced by a composite is the composite of the
induced additive maps. -/
theorem weightedAddMap_comp {T : Type*} [NormedCommRing T] [IsUltrametricDist T] (χ : R →+ T)
    {L₂ L₃ : ℝ} (hχ : ∀ r, ‖χ r‖ ≤ L₂ * ‖r‖) (hχψ : ∀ s, ‖χ.comp ψ s‖ ≤ L₃ * ‖s‖) :
    weightedAddMap (k := k) (χ.comp ψ) hχψ =
      (weightedAddMap χ hχ).comp (weightedAddMap ψ hψ) :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- On the underlying additive homomorphism of a bounded ring homomorphism, {name}`weightedAddMap`
agrees with {name}`weightedMap`. -/
@[simp]
theorem weightedAddMap_toAddMonoidHom {φ : R →+* S} {C : ℝ} (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖) :
    weightedAddMap (k := k) (φ : R →+ S) hφ =
      (weightedMap (k := k) (AddMonoidHomClass.lipschitz_of_bound φ C hφ).continuous
        isWeightFamily_one_weight isWeightFamily_one_weight (fun _ ↦ by simp) : _ →+ _) :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext <| MvPowerSeries.ext fun _ ↦ by simp

/-- {name}`weightedAddMap` is continuous for the Huber restricted-series topologies. -/
@[continuity]
theorem continuous_weightedAddMap :
    Continuous (weightedAddMap (k := k) ψ hψ) :=
  continuous_restrictedMvPowerSeriesGaussEquiv_symm.comp
    ((continuous_restrictedAddMap ψ hψ).comp continuous_restrictedMvPowerSeriesGaussEquiv)

/-- {name}`weightedAddMap` obeys the same Gauss-norm bound {lean}`L` as {lean}`ψ`. -/
theorem norm_restrictedMvPowerSeriesGaussEquiv_weightedAddMap_le
    (g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set S)) isWeightFamily_one_weight) :
    ‖restrictedMvPowerSeriesGaussEquiv (weightedAddMap ψ hψ g)‖ ≤
      L * ‖restrictedMvPowerSeriesGaussEquiv g‖ := by
  rw [restrictedMvPowerSeriesGaussEquiv_weightedAddMap]
  exact norm_restrictedAddMap_le ψ hψ _

/-- A bounded additive right inverse {lean}`ψ` to a continuous ring homomorphism {lean}`φ` induces
an additive right inverse to {name}`weightedMap`. -/
theorem rightInverse_weightedAddMap {φ : R →+* S} (hφc : Continuous φ)
    (hinv : Function.RightInverse ψ φ) :
    Function.RightInverse (weightedAddMap (k := k) ψ hψ)
      (weightedMap hφc isWeightFamily_one_weight isWeightFamily_one_weight (fun _ ↦ by simp)) :=
  fun g ↦ Subtype.ext <| MvPowerSeries.ext fun ν ↦ by
    rw [coe_weightedMap, coeff_map, coeff_weightedAddMap, hinv]

/-- *Continuous additive lift on completed Huber restricted-series algebras.* The continuous
extension of {lean}`weightedAddMap ψ hψ` to an additive homomorphism
$`S\langle X_1, \ldots, X_k\rangle \to R\langle X_1, \ldots, X_k\rangle`, defined without
requiring completeness of {lean}`R` or {lean}`S`. -/
noncomputable def weightedAddMapCompletion :
    restrictedMvPowerSeriesCompletion k S →+ restrictedMvPowerSeriesCompletion k R :=
  (weightedAddMap (k := k) ψ hψ).completion (continuous_weightedAddMap ψ hψ)

/-- On the canonical image of an uncompleted restricted series, {name}`weightedAddMapCompletion`
agrees with {name}`weightedAddMap`. -/
@[simp]
theorem weightedAddMapCompletion_coe
    (g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set S)) isWeightFamily_one_weight) :
    weightedAddMapCompletion ψ hψ (g : restrictedMvPowerSeriesCompletion k S) =
      (weightedAddMap ψ hψ g : restrictedMvPowerSeriesCompletion k R) :=
  AddMonoidHom.completion_coe _ _ g

/-- {name}`weightedAddMapCompletion` is continuous on the completed Huber restricted-series
algebras. -/
@[continuity]
theorem continuous_weightedAddMapCompletion :
    Continuous (weightedAddMapCompletion (k := k) ψ hψ) :=
  AddMonoidHom.continuous_completion _ _

/-- The identity additive homomorphism induces the identity on completed Huber restricted-series
algebras. -/
@[simp]
theorem weightedAddMapCompletion_id {L : ℝ} (hL : ∀ r : R, ‖AddMonoidHom.id R r‖ ≤ L * ‖r‖) :
    weightedAddMapCompletion (k := k) (AddMonoidHom.id R) hL = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun g ↦ UniformSpace.Completion.induction_on g
    (isClosed_eq (continuous_weightedAddMapCompletion _ _) continuous_id) fun _ ↦ by simp

/-- The completed additive map induced by a composite is the composite of the completed induced
additive maps. -/
theorem weightedAddMapCompletion_comp {T : Type*} [NormedCommRing T] [IsUltrametricDist T]
    (χ : R →+ T) {L₂ L₃ : ℝ} (hχ : ∀ r, ‖χ r‖ ≤ L₂ * ‖r‖)
    (hχψ : ∀ s, ‖χ.comp ψ s‖ ≤ L₃ * ‖s‖) :
    weightedAddMapCompletion (k := k) (χ.comp ψ) hχψ =
      (weightedAddMapCompletion χ hχ).comp (weightedAddMapCompletion ψ hψ) := by
  simp only [weightedAddMapCompletion, AddMonoidHom.completion_comp,
    weightedAddMap_comp ψ hψ χ hχ hχψ]

/-- On the underlying additive homomorphism of a bounded ring homomorphism,
{name}`weightedAddMapCompletion` agrees with {name}`weightedMapCompletion`. -/
@[simp]
theorem weightedAddMapCompletion_toAddMonoidHom {φ : R →+* S} {C : ℝ}
    (hφ : ∀ r, ‖φ r‖ ≤ C * ‖r‖) :
    weightedAddMapCompletion (k := k) (φ : R →+ S) hφ =
      (weightedMapCompletion (k := k) (AddMonoidHomClass.lipschitz_of_bound φ C hφ).continuous
        isWeightFamily_one_weight isWeightFamily_one_weight (fun _ ↦ by simp) : _ →+ _) := by
  ext g
  refine UniformSpace.Completion.induction_on g
    (isClosed_eq (continuous_weightedAddMapCompletion _ _) ?_) fun f ↦ ?_
  · rw [AddMonoidHom.coe_ofClass]
    exact continuous_weightedMapCompletion ..
  · rw [weightedAddMapCompletion_coe, AddMonoidHom.coe_ofClass, weightedMapCompletion_coe,
      weightedAddMap_toAddMonoidHom (k := k) hφ, AddMonoidHom.coe_ofClass]

/-- Over a complete source ring {lean}`S`, an injective bounded additive map induces an injective
additive map on completed Huber restricted-series algebras (without requiring completeness of
{lean}`R`). -/
theorem weightedAddMapCompletion_injective [CompleteSpace S] (hψinj : Function.Injective ψ) :
    Function.Injective (weightedAddMapCompletion (k := k) ψ hψ) := by
  intro g₁ g₂ h
  have hg₁ : g₁ = (restrictedMvPowerSeriesCompletionEquiv k S g₁ :
      restrictedMvPowerSeriesCompletion k S) := by
    rw [← restrictedMvPowerSeriesCompletionEquiv_symm_apply, RingEquiv.symm_apply_apply]
  have hg₂ : g₂ = (restrictedMvPowerSeriesCompletionEquiv k S g₂ :
      restrictedMvPowerSeriesCompletion k S) := by
    rw [← restrictedMvPowerSeriesCompletionEquiv_symm_apply, RingEquiv.symm_apply_apply]
  rw [hg₁, hg₂, weightedAddMapCompletion_coe, weightedAddMapCompletion_coe,
    UniformSpace.Completion.coe_inj] at h
  exact (restrictedMvPowerSeriesCompletionEquiv k S).injective
    (weightedAddMap_injective ψ hψ hψinj h)

/-- A bounded additive right inverse {lean}`ψ` to a continuous ring homomorphism {lean}`φ` induces
an additive right inverse to {name}`weightedMapCompletion`, without completeness assumptions on
{lean}`R` or {lean}`S`. -/
theorem rightInverse_weightedAddMapCompletion {φ : R →+* S} (hφc : Continuous φ)
    (hinv : Function.RightInverse ψ φ) :
    Function.RightInverse (weightedAddMapCompletion (k := k) ψ hψ)
      (weightedMapCompletion hφc isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ by simp)) := by
  intro g
  refine UniformSpace.Completion.induction_on g (isClosed_eq
    ((continuous_weightedMapCompletion ..).comp (continuous_weightedAddMapCompletion ψ hψ))
    continuous_id) fun f ↦ ?_
  rw [weightedAddMapCompletion_coe, weightedMapCompletion_coe,
    rightInverse_weightedAddMap ψ hψ hφc hinv]

variable [CompleteSpace R] [CompleteSpace S]

/-- Over complete ultrametric normed commutative rings, the completed Gauss comparison intertwines
{name}`weightedAddMapCompletion` with {name}`restrictedAddMap`. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionGaussEquiv_weightedAddMapCompletion
    (g : restrictedMvPowerSeriesCompletion k S) :
    restrictedMvPowerSeriesCompletionGaussEquiv (weightedAddMapCompletion ψ hψ g) =
      restrictedAddMap ψ hψ (restrictedMvPowerSeriesCompletionGaussEquiv g) := by
  refine UniformSpace.Completion.induction_on g (isClosed_eq
    (continuous_restrictedMvPowerSeriesCompletionGaussEquiv.comp
      (continuous_weightedAddMapCompletion ψ hψ))
    ((continuous_restrictedAddMap ψ hψ).comp
      continuous_restrictedMvPowerSeriesCompletionGaussEquiv)) fun f ↦ ?_
  rw [weightedAddMapCompletion_coe, restrictedMvPowerSeriesCompletionGaussEquiv_coe,
    restrictedMvPowerSeriesCompletionGaussEquiv_coe,
    restrictedMvPowerSeriesGaussEquiv_weightedAddMap]

/-- Over complete ultrametric normed commutative rings, {name}`weightedAddMapCompletion` obeys the
same bound {lean}`L` in the compared Gauss norms as {lean}`ψ`. -/
theorem norm_restrictedMvPowerSeriesCompletionGaussEquiv_weightedAddMapCompletion_le
    (g : restrictedMvPowerSeriesCompletion k S) :
    ‖restrictedMvPowerSeriesCompletionGaussEquiv (weightedAddMapCompletion ψ hψ g)‖ ≤
      L * ‖restrictedMvPowerSeriesCompletionGaussEquiv g‖ := by
  rw [restrictedMvPowerSeriesCompletionGaussEquiv_weightedAddMapCompletion]
  exact norm_restrictedAddMap_le ψ hψ _

end AdditiveLift

section BoundedAndSharpLifts

variable {φ : R →+* S} (hφc : Continuous φ)

/-- Uniformly {lean}`L`-bounded coefficient lifts produce Huber restricted-series preimages with the
same bound {lean}`L` in the compared Gauss norms. -/
theorem exists_weightedMap_eq_and_norm_le {L : ℝ}
    (hlift : ∀ b, ∃ a, φ a = b ∧ ‖a‖ ≤ L * ‖b‖)
    (g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set S)) isWeightFamily_one_weight) :
    ∃ f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set R)) isWeightFamily_one_weight,
      weightedMap hφc isWeightFamily_one_weight isWeightFamily_one_weight (fun _ ↦ by simp) f = g ∧
      ‖restrictedMvPowerSeriesGaussEquiv f‖ ≤ L * ‖restrictedMvPowerSeriesGaussEquiv g‖ :=
  (restrictedMvPowerSeriesGaussEquiv.toEquiv.exists_eq_and_iff_of_injective
    Subtype.val_injective
    (fun f ↦ (coe_weightedMap _ _ f).trans <|
      congrArg (MvPowerSeries.map φ) (coe_restrictedMvPowerSeriesGaussEquiv f).symm)).mpr
    (coe_restrictedMvPowerSeriesGaussEquiv g ▸
      exists_map_eq_and_norm_le φ hlift (restrictedMvPowerSeriesGaussEquiv g))

/-- Sharp approximate coefficient lifts produce Huber restricted-series preimages of compared Gauss
norm strictly below {lean}`‖restrictedMvPowerSeriesGaussEquiv g‖ + ε`. -/
theorem exists_weightedMap_eq_and_norm_lt_add
    (hlift : ∀ b, ∀ ε > 0, ∃ a, φ a = b ∧ ‖a‖ ≤ ‖b‖ + ε)
    (g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set S)) isWeightFamily_one_weight)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set R)) isWeightFamily_one_weight,
      weightedMap hφc isWeightFamily_one_weight isWeightFamily_one_weight (fun _ ↦ by simp) f = g ∧
      ‖restrictedMvPowerSeriesGaussEquiv f‖ < ‖restrictedMvPowerSeriesGaussEquiv g‖ + ε :=
  (restrictedMvPowerSeriesGaussEquiv.toEquiv.exists_eq_and_iff_of_injective
    Subtype.val_injective
    (fun f ↦ (coe_weightedMap _ _ f).trans <|
      congrArg (MvPowerSeries.map φ) (coe_restrictedMvPowerSeriesGaussEquiv f).symm)).mpr
    (coe_restrictedMvPowerSeriesGaussEquiv g ▸
      exists_map_eq_and_norm_lt_add φ (g := restrictedMvPowerSeriesGaussEquiv g)
        (fun _ _ hδ ↦ hlift _ _ hδ) hε)

/-- Exact norm-attaining lifts for a contractive {lean}`φ` produce Huber restricted-series preimages
of the exact same compared Gauss norm. -/
theorem exists_weightedMap_eq_and_norm_eq (hφ1 : ∀ r, ‖φ r‖ ≤ ‖r‖)
    (hlift : ∀ b, ∃ a, φ a = b ∧ ‖a‖ ≤ ‖b‖)
    (g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set S)) isWeightFamily_one_weight) :
    ∃ f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set R)) isWeightFamily_one_weight,
      weightedMap hφc isWeightFamily_one_weight isWeightFamily_one_weight (fun _ ↦ by simp) f = g ∧
      ‖restrictedMvPowerSeriesGaussEquiv f‖ = ‖restrictedMvPowerSeriesGaussEquiv g‖ :=
  let hφ1' : ∀ r, ‖φ r‖ ≤ 1 * ‖r‖ := fun r ↦ (one_mul ‖r‖).symm ▸ hφ1 r
  (restrictedMvPowerSeriesGaussEquiv.toEquiv.exists_eq_and_iff_of_injective
    restrictedMvPowerSeriesGaussEquiv.injective
    (restrictedMvPowerSeriesGaussEquiv_weightedMap hφc hφ1')).mpr
    (exists_restrictedMap_eq_and_norm_eq φ hφ1' hφ1 hlift (restrictedMvPowerSeriesGaussEquiv g))

variable [CompleteSpace R] [CompleteSpace S]

/-- Over complete ultrametric normed commutative rings, uniformly {lean}`L`-bounded coefficient
lifts produce preimages in $`R\langle X_1, \ldots, X_k\rangle` along {name}`weightedMapCompletion`
with the same bound {lean}`L` in the compared Gauss norms. -/
theorem exists_weightedMapCompletion_eq_and_norm_le {L : ℝ}
    (hlift : ∀ b, ∃ a, φ a = b ∧ ‖a‖ ≤ L * ‖b‖)
    (g : restrictedMvPowerSeriesCompletion k S) :
    ∃ f : restrictedMvPowerSeriesCompletion k R,
      weightedMapCompletion hφc isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ by simp) f = g ∧
      ‖restrictedMvPowerSeriesCompletionGaussEquiv f‖ ≤
        L * ‖restrictedMvPowerSeriesCompletionGaussEquiv g‖ := by
  obtain ⟨f, hf, hle⟩ := exists_weightedMap_eq_and_norm_le hφc hlift
    (restrictedMvPowerSeriesCompletionEquiv k S g)
  refine ⟨f, ?_, ?_⟩
  · rw [weightedMapCompletion_coe, hf, ← restrictedMvPowerSeriesCompletionEquiv_symm_apply,
      RingEquiv.symm_apply_apply]
  · rw [restrictedMvPowerSeriesCompletionGaussEquiv_coe]
    conv_rhs at hle =>
      rw [← restrictedMvPowerSeriesCompletionGaussEquiv_coe,
        ← restrictedMvPowerSeriesCompletionEquiv_symm_apply, RingEquiv.symm_apply_apply]
    exact hle

/-- Over complete ultrametric normed commutative rings, sharp approximate coefficient lifts produce
preimages in $`R\langle X_1, \ldots, X_k\rangle` along {name}`weightedMapCompletion` of compared
Gauss norm strictly below {lean}`‖restrictedMvPowerSeriesCompletionGaussEquiv g‖ + ε`. -/
theorem exists_weightedMapCompletion_eq_and_norm_lt_add
    (hlift : ∀ b, ∀ ε > 0, ∃ a, φ a = b ∧ ‖a‖ ≤ ‖b‖ + ε)
    (g : restrictedMvPowerSeriesCompletion k S) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : restrictedMvPowerSeriesCompletion k R,
      weightedMapCompletion hφc isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ by simp) f = g ∧
      ‖restrictedMvPowerSeriesCompletionGaussEquiv f‖ <
        ‖restrictedMvPowerSeriesCompletionGaussEquiv g‖ + ε := by
  obtain ⟨f, hf, hlt⟩ := exists_weightedMap_eq_and_norm_lt_add hφc hlift
    (restrictedMvPowerSeriesCompletionEquiv k S g) hε
  refine ⟨f, ?_, ?_⟩
  · rw [weightedMapCompletion_coe, hf, ← restrictedMvPowerSeriesCompletionEquiv_symm_apply,
      RingEquiv.symm_apply_apply]
  · rw [restrictedMvPowerSeriesCompletionGaussEquiv_coe]
    conv_rhs at hlt =>
      rw [← restrictedMvPowerSeriesCompletionGaussEquiv_coe,
        ← restrictedMvPowerSeriesCompletionEquiv_symm_apply, RingEquiv.symm_apply_apply]
    exact hlt

/-- Over complete ultrametric normed commutative rings, exact norm-attaining coefficient lifts for a
contractive {lean}`φ` produce preimages in $`R\langle X_1, \ldots, X_k\rangle` along
{name}`weightedMapCompletion` of the exact same compared Gauss norm. -/
theorem exists_weightedMapCompletion_eq_and_norm_eq (hφ1 : ∀ r, ‖φ r‖ ≤ ‖r‖)
    (hlift : ∀ b, ∃ a, φ a = b ∧ ‖a‖ ≤ ‖b‖)
    (g : restrictedMvPowerSeriesCompletion k S) :
    ∃ f : restrictedMvPowerSeriesCompletion k R,
      weightedMapCompletion hφc isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ by simp) f = g ∧
      ‖restrictedMvPowerSeriesCompletionGaussEquiv f‖ =
        ‖restrictedMvPowerSeriesCompletionGaussEquiv g‖ := by
  obtain ⟨f, hf, heq⟩ := exists_weightedMap_eq_and_norm_eq hφc hφ1 hlift
    (restrictedMvPowerSeriesCompletionEquiv k S g)
  refine ⟨f, ?_, ?_⟩
  · rw [weightedMapCompletion_coe, hf, ← restrictedMvPowerSeriesCompletionEquiv_symm_apply,
      RingEquiv.symm_apply_apply]
  · rw [restrictedMvPowerSeriesCompletionGaussEquiv_coe]
    conv_rhs at heq =>
      rw [← restrictedMvPowerSeriesCompletionGaussEquiv_coe,
        ← restrictedMvPowerSeriesCompletionEquiv_symm_apply, RingEquiv.symm_apply_apply]
    exact heq

end BoundedAndSharpLifts

end TauCeti.Huber
