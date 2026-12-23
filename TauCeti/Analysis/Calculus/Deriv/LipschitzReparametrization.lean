/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Deriv.SignChange
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally bi-Lipschitz changes of parameter

A change of parameter $`\varphi` from a set $`s \subseteq \mathbb{R}` to a set
$`t \subseteq \mathbb{R}` is _locally bi-Lipschitz_ when $`\varphi` is locally Lipschitz on $`s` and
it has a left inverse $`\psi` on $`s`, mapping $`t` back, that is locally Lipschitz on $`t`. Such
changes of parameter respect the almost-everywhere velocities of curves:

* *chain rule*: if a curve $`\gamma` has velocity $`\gamma' u` at almost every $`u \in t`, then for
  $`s` open $`\gamma \circ \varphi` has velocity $`\varphi'(\tau) \cdot \gamma'(\varphi \tau)` at
  almost every $`\tau \in s` ({forward}`TauCeti.ae_hasDerivAt_comp_of_leftInvOn`);
* $`\varphi'(\tau) \ne 0` wherever $`\varphi` is differentiable and $`s` is a neighbourhood of
  $`\tau` ({forward}`TauCeti.deriv_ne_zero_of_leftInvOn`), so the reparametrized curve has nonzero
  velocity almost everywhere when the original one does
  ({forward}`TauCeti.ae_smul_ne_zero_of_leftInvOn`); if moreover $`s` and $`t` are open,
  $`\psi'(\varphi \tau) \varphi'(\tau) = 1` for almost every $`\tau \in s`
  ({forward}`TauCeti.ae_deriv_mul_deriv_eq_one_of_leftInvOn`).

The underlying transfer of exceptional null sets, between finite-dimensional real normed spaces with
additive Haar measures, is in {module}`TauCeti.MeasureTheory.Measure.Haar.Lipschitz`: preimages of
null sets are null when the target has dimension at most that of the source
({name}`LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_of_leftInvOn`,
{name}`LocallyLipschitzOn.ae_comp_of_leftInvOn`), and for mutually inverse maps between spaces of
equal dimension the exceptional sets correspond in both directions
({name}`LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_iff_of_leftInvOn`).

No monotonicity is needed for these statements. These are the inputs for reparametrization
invariance of locally Lipschitz curves with nonzero velocity almost everywhere.
-/

public section

open MeasureTheory Module Set Filter Asymptotics
open scoped NNReal Topology

namespace TauCeti

variable {s t : Set ℝ} {φ ψ : ℝ → ℝ} {τ : ℝ}

/-- *Chain rule for locally bi-Lipschitz changes of parameter.* Let {lean}`φ` be locally Lipschitz
on an open set {lean}`s`, with a locally Lipschitz left inverse on $`t \supseteq \varphi '' s`. If a
curve {lean}`γ` has velocity $`\gamma' u` at almost every $`u \in t`, then $`\gamma \circ \varphi`
has velocity $`\varphi'(\tau) \cdot \gamma'(\varphi \tau)` at almost every $`\tau \in s`. -/
theorem ae_hasDerivAt_comp_of_leftInvOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ γ' : ℝ → F} (hs : IsOpen s) (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hγ : ∀ᵐ u, u ∈ t → HasDerivAt γ (γ' u) u) :
    ∀ᵐ τ, τ ∈ s → HasDerivAt (γ ∘ φ) (deriv φ τ • γ' (φ τ)) τ := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs,
    hψ.ae_comp_of_leftInvOn volume volume le_rfl hst hinv hγ] with τ h₁ h₂ hτ
  exact (h₂ hτ).scomp τ (h₁ hτ).hasDerivAt

/-- A change of parameter {lean}`φ` on a neighbourhood {lean}`s` of {lean}`τ` with a locally
Lipschitz left inverse on $`t \supseteq \varphi '' s` has nonzero derivative at {lean}`τ` when it is
differentiable there. -/
theorem deriv_ne_zero_of_leftInvOn (hs : s ∈ 𝓝 τ) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hd : DifferentiableAt ℝ φ τ) :
    deriv φ τ ≠ 0 := by
  have hτ := mem_of_mem_nhds hs
  obtain ⟨K, v, hv, hψv⟩ := hψ (hst hτ)
  have hφt : Tendsto φ (𝓝 τ) (𝓝[t] (φ τ)) := tendsto_nhdsWithin_iff.2
    ⟨hd.continuousAt.tendsto, eventually_of_mem hs fun _ hσ ↦ hst hσ⟩
  have hO : (fun σ ↦ σ - τ) =O[𝓝 τ] fun σ ↦ φ σ - φ τ := by
    refine IsBigO.of_bound K ?_
    filter_upwards [hs, hφt hv] with σ hσ hσv
    have := hψv.dist_le_mul (φ σ) hσv (φ τ) (mem_of_mem_nhdsWithin (hst hτ) hv)
    rwa [hinv hσ, hinv hτ, Real.dist_eq, Real.dist_eq] at this
  exact deriv_ne_zero_of_isBigO_sub_rev hd hO

/-- For {lean}`φ` locally Lipschitz on an open set {lean}`s` with a locally Lipschitz left inverse
{lean}`ψ` on an open $`t \supseteq \varphi '' s`, $`\psi'(\varphi \tau) \varphi'(\tau) = 1` at
almost every $`\tau \in s`. -/
theorem ae_deriv_mul_deriv_eq_one_of_leftInvOn (hs : IsOpen s) (ht : IsOpen t)
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t)
    (hinv : LeftInvOn ψ φ s) : ∀ᵐ τ, τ ∈ s → deriv ψ (φ τ) * deriv φ τ = 1 := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs,
    hψ.ae_comp_of_leftInvOn volume volume le_rfl hst hinv (hψ.ae_differentiableAt_of_mem ht)]
    with τ h₁ h₂ hτ
  have hcomp : HasDerivAt (ψ ∘ φ) (deriv ψ (φ τ) * deriv φ τ) τ :=
    (h₂ hτ).hasDerivAt.comp τ (h₁ hτ).hasDerivAt
  have hid : HasDerivAt (ψ ∘ φ) 1 τ :=
    (hasDerivAt_id τ).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.mem_nhds hτ) fun σ hσ ↦ hinv hσ)
  exact hcomp.unique hid

/-- *Nonzero velocity is preserved.* Let {lean}`φ` be locally Lipschitz on an open set {lean}`s`,
with a locally Lipschitz left inverse on $`t \supseteq \varphi '' s`. If $`\gamma' u \ne 0` for
almost every $`u \in t`, then
$`\operatorname{deriv}(\varphi, \tau) \cdot \gamma'(\varphi(\tau)) \ne 0` for almost every
$`\tau \in s`. With the chain rule {name}`ae_hasDerivAt_comp_of_leftInvOn`, this gives nonzero
velocity of $`\gamma \circ \varphi` almost everywhere. -/
theorem ae_smul_ne_zero_of_leftInvOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ' : ℝ → F} (hs : IsOpen s) (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hγ' : ∀ᵐ u, u ∈ t → γ' u ≠ 0) :
    ∀ᵐ τ, τ ∈ s → deriv φ τ • γ' (φ τ) ≠ 0 := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs,
    hψ.ae_comp_of_leftInvOn volume volume le_rfl hst hinv hγ'] with τ h₁ h₂ hτ
  exact smul_ne_zero (deriv_ne_zero_of_leftInvOn (hs.mem_nhds hτ) hψ hst hinv (h₁ hτ)) (h₂ hτ)

end TauCeti
