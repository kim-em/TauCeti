/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements of a Bochner space of $`L^r` functions with integrable $`L^s`-valued representatives

An element $`\Phi` of the Bochner space $`L^p(\rho; L^r(\mu))` is a class of functions
$`\alpha \to L^r(\mu)`. A family $`G : \alpha \to L^s(\mu)` for a second exponent $`s` represents
$`\Phi` when $`\Phi(b) = G(b)` almost everywhere for almost every $`b`. Such representatives are
unique almost everywhere ({forward}`MeasureTheory.Lp.ae_eq_of_ae_ae_eq`) and are compatible with
addition and scalar multiplication ({forward}`MeasureTheory.Lp.ae_ae_eq_add`,
{forward}`MeasureTheory.Lp.ae_ae_eq_smul`).

The elements with a representative integrable for $`\rho` form the submodule
{forward}`MeasureTheory.Lp.integrableRepSubmodule` applied to 𝕜, F, r, μ, p, ρ and s. For finite
$`p` and $`r` and Lebesgue-type measures $`\mu` on a finite-dimensional space it is dense
({forward}`MeasureTheory.Lp.dense_integrableRepSubmodule`): the indicators $`1_A c` of sets of
finite measure span a dense subspace of $`L^p(\rho; L^r(\mu))`, and every $`c \in L^r(\mu)` is a
limit of Schwartz functions, which lie in every $`L^s(\mu)`. For $`s = 2` this lets operators
defined on $`L^2`-valued forcings, such as Duhamel integrals of dispersive equations, extend by
continuity to the whole Bochner space.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

namespace Lp

variable {𝕜 α X F : Type*} [NormedRing 𝕜] {mX : MeasurableSpace X} [NormedAddCommGroup F]
  [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {r : ℝ≥0∞} {μ : Measure X} {p : ℝ≥0∞} {mα : MeasurableSpace α}
  {ρ : Measure α} {s : ℝ≥0∞} [Fact (1 ≤ r)]

/-- Two $`L^s`-valued representatives of the same element of $`L^p(\rho; L^r(\mu))` agree almost
everywhere. -/
theorem ae_eq_of_ae_ae_eq {Φ : Lp (Lp F r μ) p ρ} {G H : α → Lp F s μ}
    (hG : ∀ᵐ b ∂ρ, (Φ b : X → F) =ᵐ[μ] G b) (hH : ∀ᵐ b ∂ρ, (Φ b : X → F) =ᵐ[μ] H b) :
    G =ᵐ[ρ] H := by
  filter_upwards [hG, hH] with b h₁ h₂
  exact Lp.ext (h₁.symm.trans h₂)

/-- If {lean}`G` and {lean}`H` represent $`\Phi, \Psi \in L^p(\rho; L^r(\mu))`, then $`G + H`
represents $`\Phi + \Psi`. -/
theorem ae_ae_eq_add {Φ Ψ : Lp (Lp F r μ) p ρ} {G H : α → Lp F s μ}
    (hG : ∀ᵐ b ∂ρ, (Φ b : X → F) =ᵐ[μ] G b) (hH : ∀ᵐ b ∂ρ, (Ψ b : X → F) =ᵐ[μ] H b) :
    ∀ᵐ b ∂ρ, ((Φ + Ψ) b : X → F) =ᵐ[μ] (G + H) b := by
  filter_upwards [Lp.coeFn_add Φ Ψ, hG, hH] with b hb h₁ h₂
  rw [hb]
  exact (Lp.coeFn_add_ae_eq_of_ae_eq h₁ h₂).trans (Lp.coeFn_add (G b) (H b)).symm

/-- If {lean}`G` represents $`\Phi \in L^p(\rho; L^r(\mu))`, then $`c \cdot G` represents
$`c \cdot \Phi`. -/
theorem ae_ae_eq_smul {Φ : Lp (Lp F r μ) p ρ} {G : α → Lp F s μ}
    (hG : ∀ᵐ b ∂ρ, (Φ b : X → F) =ᵐ[μ] G b) (c : 𝕜) :
    ∀ᵐ b ∂ρ, ((c • Φ) b : X → F) =ᵐ[μ] (c • G) b := by
  filter_upwards [Lp.coeFn_smul c Φ, hG] with b hb h
  rw [hb]
  exact (Lp.coeFn_smul_ae_eq_of_ae_eq c h).trans (Lp.coeFn_smul c (G b)).symm

variable [Fact (1 ≤ s)]

variable (𝕜 F r μ p ρ s) in
/-- The elements $`\Phi` of the Bochner space $`L^p(\rho; L^r(\mu))` with a representative
$`G : \alpha \to L^s(\mu)` integrable for {lean}`ρ`: $`\Phi(b) = G(b)` almost everywhere for almost
every $`b`. -/
def integrableRepSubmodule : Submodule 𝕜 (Lp (Lp F r μ) p ρ) where
  carrier := {Φ | ∃ G : α → Lp F s μ, Integrable G ρ ∧ ∀ᵐ b ∂ρ, (Φ b : X → F) =ᵐ[μ] G b}
  add_mem' := by
    rintro Φ Ψ ⟨G, hG, hΦ⟩ ⟨H, hH, hΨ⟩
    exact ⟨G + H, hG.add hH, ae_ae_eq_add hΦ hΨ⟩
  zero_mem' := ⟨0, integrable_zero _ _ _, by
    filter_upwards [Lp.coeFn_zero (Lp F r μ) p ρ] with b hb
    rw [hb]
    filter_upwards [Lp.coeFn_zero F r μ, Lp.coeFn_zero F s μ] with x h₁ h₂
    simp only [Pi.zero_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]⟩
  smul_mem' := by
    rintro c Φ ⟨G, hG, hΦ⟩
    exact ⟨c • G, hG.smul c, ae_ae_eq_smul hΦ c⟩

/-- {lean}`Φ` lies in {lean}`integrableRepSubmodule 𝕜 F r μ p ρ s` when it has an $`L^s`-valued
representative integrable for {lean}`ρ`. -/
theorem mem_integrableRepSubmodule_iff {Φ : Lp (Lp F r μ) p ρ} :
    Φ ∈ integrableRepSubmodule 𝕜 F r μ p ρ s ↔
      ∃ G : α → Lp F s μ, Integrable G ρ ∧ ∀ᵐ b ∂ρ, (Φ b : X → F) =ᵐ[μ] G b :=
  Iff.rfl

/-- For finite {lean}`p` and {lean}`r`, the elements of $`L^p(\rho; L^r(\mu))` with an integrable
$`L^s`-valued representative are dense, when {lean}`μ` is a measure of temperate growth, finite on
compact sets, on a finite-dimensional real normed space: the indicators $`1_A c` of sets of finite
measure span a dense subspace, and $`c \in L^r(\mu)` is a limit of Schwartz functions, which lie in
$`L^s(\mu)`. -/
theorem dense_integrableRepSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.HasTemperateGrowth] [IsFiniteMeasureOnCompacts μ] [NormedSpace ℝ F] [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hr : r ≠ ∞) :
    Dense (integrableRepSubmodule 𝕜 F r μ p ρ s : Set (Lp (Lp F r μ) p ρ)) := by
  intro Φ
  induction Φ using Lp.induction hp with
  | @indicatorConst c A hA hρA =>
    rw [Lp.simpleFunc.coe_indicatorConst, ← TauCeti.indicatorConstLpL_apply (𝕜 := ℝ)]
    refine map_mem_closure (TauCeti.indicatorConstLpL ℝ p hA hρA.ne).continuous
      (SchwartzMap.denseRange_toLpCLM (F := F) (μ := μ) hr c) ?_
    rintro _ ⟨φ, rfl⟩
    rw [TauCeti.indicatorConstLpL_apply]
    refine ⟨A.indicator fun _ ↦ φ.toLp s μ,
      (integrable_indicator_iff hA).2 (integrableOn_const hρA.ne eNorm_ne_top), ?_⟩
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hρA.ne)
      (c := SchwartzMap.toLpCLM ℝ F r μ φ)] with b hb
    rw [hb]
    by_cases hbA : b ∈ A
    · simp only [indicator_of_mem hbA, SchwartzMap.toLpCLM_apply]
      exact (φ.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' μ).trans
        (φ.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne' μ).symm
    · simp only [indicator_of_notMem hbA]
      exact (Lp.coeFn_zero F r μ).trans (Lp.coeFn_zero F s μ).symm
  | add _ _ _ hf hg =>
    rw [← Submodule.topologicalClosure_coe] at hf hg ⊢
    exact Submodule.add_mem _ hf hg
  | isClosed => exact isClosed_closure

end Lp

end MeasureTheory
