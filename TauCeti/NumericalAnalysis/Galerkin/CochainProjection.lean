/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The discrete Poincaré inequality from a cochain projection

Let $`d : V_0 \to V_1` be a linear map out of an inner product space, the differential of one
segment of a Hilbert complex with the graph norm on its domain, and suppose that it satisfies a
*Poincaré inequality* $`\|z\| \le c_P \|d z\|` on the orthogonal complement of its kernel. A
discretization takes subspaces $`V_h^0 \le V_0` and $`V_h^1 \le V_1` with
$`d V_h^0 \subseteq V_h^1`, and a *cochain projection*: a bounded operator $`\pi_0` with values in
$`V_h^0` and a map $`\pi_1` fixing $`V_h^1`, which commute with the differential,
$`d \circ \pi_0 = \pi_1 \circ d`. For finite element spaces of differential forms these are the
bounded commuting projections onto the Lagrange, Nédélec and Raviart–Thomas spaces, and $`d` is the
gradient, curl or divergence.

This file shows that the cochain projection transfers the Poincaré inequality to the subspaces,
with the constant multiplied by $`\|\pi_0\|`. Such a constant is uniform in the mesh as soon as the
projections are uniformly bounded, which is how the stability of mixed finite element methods
(the discrete inf-sup condition) is derived from the continuous Poincaré inequality.

## Main results

* {forward}`TauCeti.exists_mem_apply_eq_and_norm_le_of_cochainProjection`: *discrete lifting*. Every
  $`q \in V_h^1` in the range of $`d` is $`d v` for some $`v \in V_h^0` with
  $`\|v\| \le c_P \|\pi_0\| \|q\|`.
* {forward}`TauCeti.norm_le_of_cochainProjection`: *the discrete Poincaré inequality*.
  $`\|v\| \le c_P \|\pi_0\| \|d v\|` for every $`v \in V_h^0` orthogonal to the discrete kernel
  $`\ker d \sqcap V_h^0`.
* {forward}`TauCeti.infSup_flip_restrict_of_cochainProjection`: *the discrete inf-sup condition*.
  Over $`\mathbb{R}`, if $`V_h^1 \le \operatorname{range} d`, the bilinear form
  $`b(v, q) = \langle d v, q \rangle` satisfies
  $`(c_P \|\pi_0\|)^{-1} \|q\| \le \|b(\cdot, q)|_{V_h^0}\|` for $`q \in V_h^1`, the hypothesis on
  $`b` in the error bounds
  {name (scope := "TauCeti.NumericalAnalysis.Galerkin.Mixed.Basic")}`TauCeti.norm_sub_le_of_isDiscreteMixedSolution`
  for mixed Galerkin methods. Applied to the divergence on $`H(\operatorname{div})`, with
  Raviart–Thomas and piecewise polynomial spaces and bounded commuting projections onto them, it
  gives the discrete inf-sup condition of the mixed method for a diffusion problem.

None of these statements needs $`V_h^0` or $`V_h^1` to be closed or finite-dimensional, nor $`\pi_1`
to be linear or bounded: it enters only through its fixing $`V_h^1` and the commuting relation
on the range of $`d`.

## References

* D. N. Arnold, _Finite Element Exterior Calculus_, CBMS-NSF Regional Conference Series in
  Applied Mathematics 93, SIAM, 2018: Theorem 5.3 (the discrete Poincaré inequality).
* A. Ern and J.-L. Guermond, _Finite Elements I: Approximation and Interpolation_, Springer,
  2021: Theorem 23.12 (bounded commuting projections onto finite element spaces).
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Lemma 51.10 (the discrete inf-sup condition for Raviart–Thomas
  elements, by the same lifting argument).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 V₀ V₁ : Type*} [RCLike 𝕜] [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀]
  [SeminormedAddCommGroup V₁] [Module 𝕜 V₁] {d : V₀ →ₗ[𝕜] V₁}
  [(LinearMap.ker d).HasOrthogonalProjection] {Vh₀ : Submodule 𝕜 V₀} {Vh₁ : Submodule 𝕜 V₁}
  {π₀ : V₀ →L[𝕜] V₀} {π₁ : V₁ → V₁} {cP : ℝ}

/-- *Discrete lifting.* Let {lean}`d` satisfy the Poincaré inequality $`\|z\| \le c_P \|d z\|` on
{lean}`(LinearMap.ker d)ᗮ`, and let {lean}`π₀` take values in $`V_h^0`, {lean}`π₁` fix $`V_h^1`, and
$`d \circ \pi_0 = \pi_1 \circ d`. Then every $`q \in V_h^1` in the range of {lean}`d` is $`d v` for
some $`v \in V_h^0` with $`\|v\| \le c_P \|\pi_0\| \|q\|`. -/
theorem exists_mem_apply_eq_and_norm_le_of_cochainProjection
    (hP : ∀ z ∈ (LinearMap.ker d)ᗮ, ‖z‖ ≤ cP * ‖d z‖) (hπ₀ : ∀ v, π₀ v ∈ Vh₀)
    (hπ₁ : ∀ w ∈ Vh₁, π₁ w = w) (hcomm : ∀ v, d (π₀ v) = π₁ (d v)) {q : V₁} (hq : q ∈ Vh₁)
    (hqd : q ∈ LinearMap.range d) :
    ∃ v ∈ Vh₀, d v = q ∧ ‖v‖ ≤ cP * ‖π₀‖ * ‖q‖ := by
  obtain ⟨w, rfl⟩ := hqd
  -- The component `z` of `w` orthogonal to `ker d` has `d z = d w` and `‖z‖ ≤ c_P ‖d w‖`;
  -- its projection `π₀ z` is the lift.
  set z := w - (LinearMap.ker d).starProjection w
  have hdz : d z = d w := by
    rw [map_sub, LinearMap.mem_ker.1 ((LinearMap.ker d).starProjection_apply_mem w), sub_zero]
  refine ⟨π₀ z, hπ₀ z, by rw [hcomm, hdz, hπ₁ _ hq], ?_⟩
  calc ‖π₀ z‖ ≤ ‖π₀‖ * ‖z‖ := π₀.le_opNorm z
    _ ≤ ‖π₀‖ * (cP * ‖d z‖) := by
      gcongr
      exact hP z ((LinearMap.ker d).sub_starProjection_mem_orthogonal w)
    _ = cP * ‖π₀‖ * ‖d w‖ := by rw [hdz]; ring

/-- *The discrete Poincaré inequality.* Let {lean}`d` satisfy the Poincaré inequality
$`\|z\| \le c_P \|d z\|` on {lean}`(LinearMap.ker d)ᗮ`, let $`d V_h^0 \subseteq V_h^1`, and let
{lean}`π₀` take values in $`V_h^0`, {lean}`π₁` fix $`V_h^1`, and $`d \circ \pi_0 = \pi_1 \circ d`.
Then $`\|v\| \le c_P \|\pi_0\| \|d v\|` for every $`v \in V_h^0` orthogonal to the discrete kernel
$`\ker d \sqcap V_h^0`. -/
theorem norm_le_of_cochainProjection (hP : ∀ z ∈ (LinearMap.ker d)ᗮ, ‖z‖ ≤ cP * ‖d z‖)
    (hd : Vh₀.map d ≤ Vh₁) (hπ₀ : ∀ v, π₀ v ∈ Vh₀) (hπ₁ : ∀ w ∈ Vh₁, π₁ w = w)
    (hcomm : ∀ v, d (π₀ v) = π₁ (d v)) {v : V₀} (hv : v ∈ Vh₀)
    (hvK : v ∈ (LinearMap.ker d ⊓ Vh₀)ᗮ) :
    ‖v‖ ≤ cP * ‖π₀‖ * ‖d v‖ := by
  obtain ⟨w, hw, hdw, hnorm⟩ := exists_mem_apply_eq_and_norm_le_of_cochainProjection hP hπ₀
    hπ₁ hcomm (hd (Submodule.mem_map_of_mem hv)) (LinearMap.mem_range_self d v)
  refine le_trans ?_ hnorm
  -- `w - v` lies in the discrete kernel, so `‖w‖² = ‖v‖² + ‖w - v‖²` by Pythagoras.
  have hwv : w - v ∈ LinearMap.ker d ⊓ Vh₀ :=
    Submodule.mem_inf.2 ⟨by simp [hdw], Vh₀.sub_mem hw hv⟩
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v (w - v)
    (Submodule.inner_left_of_mem_orthogonal hwv hvK)
  rw [add_sub_cancel] at hpyth
  nlinarith [norm_nonneg v, norm_nonneg w, mul_self_nonneg ‖w - v‖]

section Real

variable {V₀ V₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] {d : V₀ →ₗ[ℝ] V₁}
  [(LinearMap.ker d).HasOrthogonalProjection] {Vh₀ : Submodule ℝ V₀} {Vh₁ : Submodule ℝ V₁}
  {π₀ : V₀ →L[ℝ] V₀} {π₁ : V₁ → V₁} {cP : ℝ}

/-- *The discrete inf-sup condition from a cochain projection.* Let {lean}`B` bundle the bilinear
form $`b(v, q) = \langle d v, q \rangle`, let {lean}`d` satisfy the Poincaré inequality
$`\|z\| \le c_P \|d z\|` on {lean}`(LinearMap.ker d)ᗮ`, and let {lean}`π₀` take values in $`V_h^0`,
{lean}`π₁` fix $`V_h^1`, and $`d \circ \pi_0 = \pi_1 \circ d`. If every member of $`V_h^1` lies in
the range of {lean}`d`, then $`b` satisfies the discrete inf-sup condition on $`V_h^0 \times V_h^1`
with constant $`(c_P \|\pi_0\|)^{-1}`. -/
theorem infSup_flip_restrict_of_cochainProjection {B : V₀ →L[ℝ] StrongDual ℝ V₁}
    (hB : ∀ v q, B v q = ⟪d v, q⟫_ℝ) (hP : ∀ z ∈ (LinearMap.ker d)ᗮ, ‖z‖ ≤ cP * ‖d z‖)
    (hπ₀ : ∀ v, π₀ v ∈ Vh₀) (hπ₁ : ∀ w ∈ Vh₁, π₁ w = w) (hcomm : ∀ v, d (π₀ v) = π₁ (d v))
    (hrange : Vh₁ ≤ LinearMap.range d) (q : Vh₁) :
    (cP * ‖π₀‖)⁻¹ * ‖q‖ ≤ ‖(B.flip q).comp Vh₀.subtypeL‖ := by
  obtain ⟨v, hv, hdv, hnorm⟩ := exists_mem_apply_eq_and_norm_le_of_cochainProjection hP hπ₀ hπ₁
    hcomm q.property (hrange q.property)
  set F := (B.flip q).comp Vh₀.subtypeL
  -- Testing with the lift `v` of `q`: `‖q‖² = b(v, q) ≤ ‖F‖ ‖v‖ ≤ ‖F‖ c_P ‖π₀‖ ‖q‖`.
  have hsq : ‖(q : V₁)‖ ^ 2 ≤ ‖F‖ * (cP * ‖π₀‖ * ‖(q : V₁)‖) :=
    calc ‖(q : V₁)‖ ^ 2 = F ⟨v, hv⟩ := by simp [F, hB, hdv]
      _ ≤ ‖F ⟨v, hv⟩‖ := Real.le_norm_self _
      _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (cP * ‖π₀‖ * ‖(q : V₁)‖) := by gcongr
  rw [← Submodule.norm_coe]
  rcases (norm_nonneg (q : V₁)).eq_or_lt with hq | hq
  · rw [← hq, mul_zero]
    exact norm_nonneg F
  rcases le_or_gt (cP * ‖π₀‖) 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hc) hq.le).trans (norm_nonneg F)
  rw [inv_mul_le_iff₀ hc]
  nlinarith

end Real

end TauCeti
