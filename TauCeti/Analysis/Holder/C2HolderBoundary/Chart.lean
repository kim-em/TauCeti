/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Holder.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Graph charts of a domain with $`C^{2,\alpha}` boundary

A set $`\Omega` with $`C^{2,\alpha}` boundary ({name}`Set.HasC2HolderBoundary`) is, near each
frontier point $`x`, the region above the graph of a $`C^2` function over a hyperplane of the
ambient space. The global Schauder theory for divergence-form equations
({name (scope := "TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global")}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_forall_graph`
and its quasilinear form
{name (scope := "TauCeti.Analysis.PDE.Quasilinear.GlobalSchauder")}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_forall_energyFormH1_quasilinear_eq`)
takes its boundary instead in coordinates: an affine isometry $`e` onto
$`\mathbb{R} \times \mathbb{R}^n` sending $`x` to $`0`, and a function $`\gamma` on $`\mathbb{R}^n`
with $`\gamma 0 = 0`, $`C^1` with $`\beta`-Hölder derivative on the whole of $`\mathbb{R}^n`, such
that on a cylinder around $`0` the image of $`\Omega` is the region $`\{(t, y) \mid \gamma(y) < t\}`
above its graph.

This file supplies these charts for every $`\beta \le 1`
({forward}`Set.HasC2HolderBoundary.exists_chart_of_mem_frontier`). The coordinates are those of the
graph patch ({name}`TauCeti.exists_chart_of_ball_inter_eq_of_differentiable`), and the graph is the
given $`C^2` function read along the hyperplane, whose derivative is bounded and Lipschitz, hence
$`\beta`-Hölder ({name}`TauCeti.holderWith_of_norm_le_of_norm_fderiv_le`). The exponent of the
boundary plays no role: the bound on the second derivative is what is used.
-/

public section

open Metric Module TauCeti
open scoped InnerProductSpace NNReal

namespace Set

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- *Graph charts of a domain with $`C^{2,\alpha}` boundary.* Let {lean}`F` be a real inner product
space of dimension $`n + 1` and let $`\Omega \subseteq F` have $`C^{2,\alpha}` boundary. For every
$`\beta \le 1` and every frontier point {lean}`x` there are an affine isometry
$`e : F \simeq \mathbb{R} \times \mathbb{R}^n` with $`e(x) = 0`, a function $`\gamma` on
$`\mathbb{R}^n` with $`\gamma 0 = 0` which is $`C^1` with {lean}`β`-Hölder derivative, and a
cylinder of half-height $`h_0 > 0` and radius $`r_0 > 0` around $`0` on which $`e` maps {lean}`Ω`
onto the region above the graph of $`\gamma`. These are the boundary charts of the global Schauder
estimates for divergence-form equations. -/
theorem HasC2HolderBoundary.exists_chart_of_mem_frontier {n : ℕ} (hF : finrank ℝ F = n + 1)
    {Ω : Set F} {α β : ℝ≥0} (h : Ω.HasC2HolderBoundary α) (hβ : β ≤ 1) {x : F}
    (hx : x ∈ frontier Ω) :
    ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
      (γ : EuclideanSpace ℝ (Fin n) → ℝ) (h₀ r₀ : ℝ) (K : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧
        γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧ HolderWith K β (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst) := by
  obtain ⟨ν, γ, G, r, hν, hγ, hγν, hG1, hG2, -, hr, hpatch⟩ := hasC2HolderBoundary_iff.1 h x hx
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hγL : LipschitzWith G γ := lipschitzWith_of_nnNorm_fderiv_le hγd fun y => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hG1 y
  have hball : ball x r ∩ Ω = ball x r ∩ {z | γ z < ⟪z, ν⟫_ℝ} := by
    rw [inter_comm, hpatch, inter_comm]
  obtain ⟨e, L, hex, hx0, hTL, hφ, hmem⟩ :=
    exists_chart_of_ball_inter_eq_of_differentiable hF hx hν hγd hγL hγν hr hball
  -- `Dγ` is bounded by `G` and `G`-Lipschitz, hence `β`-Hölder.
  have hDγ : HolderWith (G + 2 * G) β (fderiv ℝ γ) :=
    holderWith_of_norm_le_of_norm_fderiv_le hβ
      ((hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
      (fun y => by exact_mod_cast hG1 y) (fun y => by exact_mod_cast hG2 y)
  have hH : HolderWith (‖(ContinuousLinearMap.compL ℝ _ F ℝ).flip L‖₊ * (G + 2 * G)) β
      (fderiv ℝ fun w => γ (x + L w) - ⟪x, ν⟫_ℝ) := by
    rw [show fderiv ℝ (fun w => γ (x + L w) - ⟪x, ν⟫_ℝ) =
        (fun M : F →L[ℝ] ℝ => M.comp L) ∘ (fderiv ℝ γ ∘ fun w => x + L w) from
      funext fun w => (hφ w).fderiv]
    exact ((ContinuousLinearMap.compL ℝ _ F ℝ).flip L).lipschitzWith.comp_holderWith
      (by simpa using hDγ.comp (holderWith_one.2 hTL))
  exact ⟨e, fun w => γ (x + L w) - ⟪x, ν⟫_ℝ, r / 2, r / 2, _, hex, half_pos hr, half_pos hr,
    by simp [hx0], ((hγ.of_le (by norm_num)).comp (contDiff_const.add L.contDiff)).sub
      contDiff_const, hH, hmem⟩

end Set
