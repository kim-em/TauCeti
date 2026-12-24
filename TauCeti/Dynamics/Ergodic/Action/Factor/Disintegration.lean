/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Dynamics.Ergodic.Action.Factor

import TauCeti.Probability.Kernel.CondDistrib
import TauCeti.Probability.Kernel.Disintegration.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Disintegration of a measure over a factor

Let $`\pi : X \to Z` be a measurable map from a standard Borel space carrying a finite measure
$`\mu`. The _factor disintegration_ of $`\mu` over $`\pi`, the kernel from $`Z` to $`X` given by
{forward}`TauCeti.factorDisintegration`, is Mathlib's conditional distribution
{name (full := ProbabilityTheory.condDistrib)}`condDistrib` of the identity given $`\pi`, so that
$`\mu = \int \mu_z \, d(\pi_* \mu)(z)` with
$`\mu_z = \operatorname{factorDisintegration}(\pi, \mu, z)`. The kernel is concentrated on the
fibres of $`\pi` ($`\pi x = z` for $`\mu_z`-almost every $`x`, for almost every $`z`), and it is the
unique such kernel averaging to $`\mu`, up to null sets of the base.

For a measure-preserving action of a group $`G` and a factor map $`\pi` of actions onto
$`(Z, \rho)`, the uniqueness of the disintegration and the group inverse give equivariance: for
every $`g`, $`(g \cdot {-})_* \mu_z = \mu_{g \cdot z}` for $`\rho`-almost every $`z`. These are the
inputs of the relatively independent product of two systems over a common factor.

## Main definitions

* {forward}`TauCeti.factorDisintegration`: the disintegration of $`\mu` over $`\pi`.

## Main results

* {forward}`TauCeti.compProd_factorDisintegration`:
  $`\rho \otimes_m \operatorname{factorDisintegration}(\pi, \mu)` is the law of
  $`x \mapsto (\pi x, x)` under $`\mu`, where $`\rho` is the law of $`\pi`.
* {forward}`TauCeti.factorDisintegration_comp`: averaging the disintegration over $`\rho` returns
  $`\mu`.
* {forward}`TauCeti.ae_ae_factorDisintegration`: the disintegration is concentrated on the fibres.
* {forward}`TauCeti.ae_eq_factorDisintegration`: uniqueness among finite kernels concentrated on the
  fibres and averaging to $`\mu`.
* {forward}`TauCeti.factorDisintegration_map_ae_eq`: disintegrations are transported along maps over
  the base.
* {forward}`TauCeti.factorDisintegration_id_ae_eq`,
  {forward}`TauCeti.factorDisintegration_const_apply`: over the identity factor the fibre measures
  are Dirac masses, and over a one-point factor the fibre measure is $`\mu`.
* {forward}`TauCeti.IsFactorMapSMul.ae_map_smul_factorDisintegration`: equivariance of the
  disintegration under a measure-preserving group action.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] {μ : Measure X} [IsFiniteMeasure μ] {ρ : Measure Z} {π : X → Z}

/-- The *disintegration of {lean}`μ` over the factor {lean}`π`*: the conditional distribution of a
point of {lean}`X` given its image under {lean}`π`, Mathlib's {lean}`condDistrib id π μ`. -/
noncomputable def factorDisintegration (π : X → Z) (μ : Measure X) [IsFiniteMeasure μ] :
    Kernel Z X :=
  condDistrib id π μ

theorem factorDisintegration_def (π : X → Z) (μ : Measure X) [IsFiniteMeasure μ] :
    factorDisintegration π μ = condDistrib id π μ :=
  (rfl)

instance isMarkovKernel_factorDisintegration (π : X → Z) (μ : Measure X) [IsFiniteMeasure μ] :
    IsMarkovKernel (factorDisintegration π μ) := by
  rw [factorDisintegration_def]
  infer_instance

/-- *Disintegration.* If {lean}`π` carries {lean}`μ` to {lean}`ρ`, then
{lean}`ρ ⊗ₘ factorDisintegration π μ` is the law of $`x \mapsto (\pi x, x)` under {lean}`μ`. -/
theorem compProd_factorDisintegration (hπ : MeasurePreserving π μ ρ) :
    ρ ⊗ₘ factorDisintegration π μ = μ.map fun x ↦ (π x, x) := by
  rw [← hπ.map_eq, factorDisintegration_def]
  exact compProd_map_condDistrib hπ.measurable.aemeasurable aemeasurable_id

/-- *Averaging the disintegration.* If {lean}`π` carries {lean}`μ` to {lean}`ρ`, then averaging the
fibre measures {lean}`factorDisintegration π μ` at $`z` over {lean}`ρ` returns {lean}`μ`. -/
theorem factorDisintegration_comp (hπ : MeasurePreserving π μ ρ) :
    factorDisintegration π μ ∘ₘ ρ = μ := by
  rw [← hπ.map_eq, factorDisintegration_def,
    condDistrib_comp_map hπ.measurable.aemeasurable aemeasurable_id, Measure.map_id]

/-- Over the identity factor, the fibre measure over $`x` is the Dirac mass at $`x`, for
{lean}`μ`-almost every $`x`. -/
theorem factorDisintegration_id_ae_eq :
    factorDisintegration (id : X → X) μ =ᵐ[μ] Kernel.id := by
  simpa [factorDisintegration_def] using condDistrib_self (μ := μ) aemeasurable_id

/-- Over a one-point factor, the fibre measure is the probability measure {lean}`μ` itself. -/
theorem factorDisintegration_const_apply [MeasurableSingletonClass Z] [IsProbabilityMeasure μ]
    (c : Z) : factorDisintegration (fun _ : X ↦ c) μ c = μ := by
  rw [factorDisintegration_def, condDistrib_const_right_apply aemeasurable_id c]
  simp

/-- *Transport of disintegrations.* If {lean}`e` is a measurable map over the base,
$`\pi' \circ e = \pi`, and {lean}`π` carries {lean}`μ` to {lean}`ρ`, then the disintegration of
{lean}`μ.map e` over {lean}`π'` is, {lean}`ρ`-almost everywhere, the image under {lean}`e` of the
disintegration of {lean}`μ` over {lean}`π`. -/
theorem factorDisintegration_map_ae_eq {X' : Type*} [MeasurableSpace X'] [StandardBorelSpace X']
    [Nonempty X'] {π' : X' → Z} (hπ : MeasurePreserving π μ ρ) {e : X → X'}
    (he : Measurable e) (hπ' : Measurable π') (hcomp : π' ∘ e = π) :
    factorDisintegration π' (μ.map e) =ᵐ[ρ] (factorDisintegration π μ).map e := by
  rw [factorDisintegration_def, factorDisintegration_def, ← hπ.map_eq, ← hcomp]
  exact (condDistrib_map hπ'.aemeasurable aemeasurable_id he.aemeasurable).trans
    (condDistrib_comp (hπ'.comp he).aemeasurable aemeasurable_id he)

variable [MeasurableEq Z]

/-- *Concentration on the fibres.* If {lean}`π` carries {lean}`μ` to {lean}`ρ`, then for
{lean}`ρ`-almost every $`z`, the fibre measure {lean}`factorDisintegration π μ` at $`z` is
concentrated on the fibre {forward_lean}`π ⁻¹' {z}`. -/
theorem ae_ae_factorDisintegration (hπ : MeasurePreserving π μ ρ) :
    ∀ᵐ z ∂ρ, ∀ᵐ x ∂factorDisintegration π μ z, π x = z := by
  have := hπ.sfinite
  exact ae_ae_of_map_prodMk_eq_compProd hπ.measurable (compProd_factorDisintegration hπ).symm

/-- *Uniqueness of the disintegration.* If {lean}`π` carries {lean}`μ` to {lean}`ρ` and a finite
kernel {lean}`η` is concentrated on the fibres of {lean}`π` for {lean}`ρ`-almost every point and
averages to {lean}`μ` over {lean}`ρ`, then {lean}`η` agrees with {lean}`factorDisintegration π μ` at
{lean}`ρ`-almost every point. -/
theorem ae_eq_factorDisintegration (hπ : MeasurePreserving π μ ρ) {η : Kernel Z X}
    [IsFiniteKernel η] (hfib : ∀ᵐ z ∂ρ, ∀ᵐ x ∂η z, π x = z) (hcomp : η ∘ₘ ρ = μ) :
    η =ᵐ[ρ] factorDisintegration π μ := by
  obtain ⟨hm, rfl⟩ := hπ
  rw [factorDisintegration_def]
  exact (condDistrib_id_ae_eq_of_ae_ae hm hfib hcomp).symm

section Action

variable {G : Type*} [Group G] [MulAction G X] [MulAction G Z] [MeasurableConstSMul G X]
  [MeasurableConstSMul G Z]

/-- *Equivariance of the disintegration.* Let a group {lean}`G` act measurably on {lean}`X` and
{lean}`Z`, let {lean}`μ` be invariant and let {lean}`π` be a factor map of the actions from
$`(X, \mu)` to $`(Z, \rho)`. Then for every {lean}`g`, pushing the fibre measure over $`z` forward
along $`(g \cdot \cdot)` gives the fibre measure over $`g \cdot z`, for {lean}`ρ`-almost every $`z`.
-/
@[to_additive /-- *Equivariance of the disintegration.* Let an additive group {lean}`G` act
measurably on {lean}`X` and {lean}`Z`, let {lean}`μ` be invariant and let {lean}`π` be a factor map
of the actions from $`(X, \mu)` to $`(Z, \rho)`. Then for every {lean}`g`, pushing the fibre measure
over $`z` forward along $`(g +_{v} {\cdot})` gives the fibre measure over $`g +_{v} z`, for
{lean}`ρ`-almost every $`z`. -/]
theorem IsFactorMapSMul.ae_map_smul_factorDisintegration [SMulInvariantMeasure G X μ]
    (hπ : IsFactorMapSMul G π μ ρ) (g : G) :
    ∀ᵐ z ∂ρ, (factorDisintegration π μ z).map (g • ·) = factorDisintegration π μ (g • z) := by
  have hmp := hπ.measurePreserving
  have : SMulInvariantMeasure G Z ρ := hπ.smulInvariantMeasure
  set κ := factorDisintegration π μ
  have hg : Measurable (g • · : X → X) := measurable_const_smul g
  have hgi : Measurable (g⁻¹ • · : Z → Z) := measurable_const_smul g⁻¹
  let η : Kernel Z X := (κ.comap (g⁻¹ • ·) hgi).map (g • ·)
  have hη : ∀ z, η z = (κ (g⁻¹ • z)).map (g • ·) := fun z ↦ by
    simp [η, Kernel.map_apply _ hg, Kernel.comap_apply]
  -- `ρ` is invariant under `g⁻¹` and `μ` under `g`, so `η` averages to `μ`.
  have hcomp : η ∘ₘ ρ = μ := calc
    η ∘ₘ ρ = (κ ∘ₘ ρ.map (g⁻¹ • ·)).map (g • ·) := by
      rw [← Measure.map_comp _ _ hg, ← Kernel.comp_deterministic_eq_comap _ hgi,
        ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
    _ = (κ ∘ₘ ρ).map (g • ·) := by rw [(measurePreserving_smul g⁻¹ ρ).map_eq]
    _ = μ.map (g • ·) := by rw [factorDisintegration_comp hmp]
    _ = μ := (measurePreserving_smul g μ).map_eq
  have hfib : ∀ᵐ z ∂ρ, ∀ᵐ x ∂η z, π x = z := by
    have h₂ : ∀ᵐ z ∂ρ, ∀ᵐ x ∂κ z, π (g • x) = g • π x := by
      have h := hπ.comp_smul_ae_eq g
      rw [← factorDisintegration_comp hmp] at h
      exact Measure.ae_ae_of_ae_comp h
    have h₃ : ∀ᵐ z ∂ρ, ∀ᵐ x ∂κ z, π (g • x) = g • z := by
      filter_upwards [ae_ae_factorDisintegration hmp, h₂] with z hz₁ hz₂
      filter_upwards [hz₁, hz₂] with x hx₁ hx₂
      rw [hx₂, hx₁]
    filter_upwards [(measurePreserving_smul g⁻¹ ρ).quasiMeasurePreserving.ae h₃] with z hz
    rw [hη, ae_map_iff hg.aemeasurable (measurableSet_eq_fun hmp.measurable measurable_const)]
    simpa only [smul_inv_smul] using hz
  filter_upwards [(measurePreserving_smul g ρ).quasiMeasurePreserving.ae
    (ae_eq_factorDisintegration hmp hfib hcomp)] with z hz
  rw [← hz, hη, inv_smul_smul]

end Action

end TauCeti
