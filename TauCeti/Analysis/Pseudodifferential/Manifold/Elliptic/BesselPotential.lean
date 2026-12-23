/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Estimate
public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.KernelProjection
import TauCeti.Geometry.Manifold.Sobolev.BesselPotential
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic estimate on $`H^{s,p}` without lower-order term

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), and $`P` an elliptic classical
pseudodifferential operator of order $`m` on $`M`. Its kernel $`\ker P` is a finite-dimensional
space of smooth functions
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Rellich")}`TauCeti.IsClassicalElliptic.finiteDimensional_ker`).
For $`1 < p < \infty` read the $`H^{s,p}` norm of a smooth function $`u` through finitely many
cutoffs $`\psi_i` in charts $`e'_i` whose readings on $`M` add up to $`1`, as
$`\sum_i \|\psi_i \cdot (u \circ {e'_i}^{-1})\|_{H^{s,p}}`. The elliptic estimate in these norms
({name}`TauCeti.IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_add`) carries a
lower-order term $`\|u\|_{H^{r,p}}`, which cannot be dropped on all smooth functions: on the circle
the Laplacian kills the constant function $`1`. This file shows that it can be dropped on the
functions $`L^2(\mu)`-orthogonal to the kernel: there is $`C` with

$`\|u\|_{H^{s + m,p}} \le C \|P u\|_{H^{s,p}}` if $`\int \langle v, u \rangle \, d\mu = 0` for every
smooth $`v` with $`P v = 0`

({forward (full := TauCeti.IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero)}`IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`,
in the namespace TauCeti). The $`L^2(\mu)`-orthogonal projection of a smooth $`u` onto $`\ker P` is
the smooth $`w \in \ker P` with $`u - w` orthogonal to the kernel, and it is bounded in every
$`H^{\sigma,p}` norm: $`\|w\|_{H^{\sigma,p}} \le C \|u\|_{H^{\sigma,p}}`
({forward}`TauCeti.IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`).
By density it would therefore extend to the $`H^{\sigma,p}` completions, with the estimate above
holding on its kernel; this file proves only the bounds on smooth functions. For $`W^{k,p}`, $`k` a
natural number, these are the case $`\sigma = k`.

The orthogonality is an $`L^2` condition, and the estimate without lower-order term is already known
on the $`L^2` Sobolev scale, where $`P` is Fredholm
({name (full := TauCeti.IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero)}`IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`,
in the namespace TauCeti). It is transferred to the $`L^p` scale with a loss of orders, which the
lower-order term absorbs. The chart readings are supported in the fixed compact supports of the
cutoffs, and for such functions the $`H^{\sigma,p}` norm controls the $`H^{\tau,q}` norm whenever
$`\tau \le \sigma` and $`\tau + n (1 / p - 1 / q) \le \sigma`
({name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.CompactlySupported")}`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset`),
which compares the $`H^{\sigma,p}` norms of the readings with the $`L^2` Sobolev norms
({name}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace`,
{name}`TauCeti.exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM`). Let $`u` be
orthogonal to the kernel and put $`t = s + m - n`, $`r = t - n`. Then

$`\|u\|_{H^{r,p}} \lesssim \|u\|_{H^t} \lesssim \|P u\|_{H^{t - m}} = \|P u\|_{H^{s - n}} \lesssim \|P u\|_{H^{s,p}}`,

where $`H^t` is the $`L^2` Sobolev space of the chart readings ({name}`TauCeti.chartSobolevSpace`);
inserted into the elliptic estimate with lower-order term of order $`r`, this gives the estimate.
The bound on the projection is proved in the same way: $`w` lies in the kernel, so its
$`H^{\sigma,p}` norm is bounded by its $`H^{\sigma - 2n,p}` norm, hence by its $`L^2` Sobolev norm
of order $`\sigma - n`, where the projection is bounded
({name}`TauCeti.IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension`).

## Main results

* {forward (full := TauCeti.IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero)}`IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`,
  in the namespace TauCeti: the estimate $`\|u\|_{H^{s + m,p}} \le C \|P u\|_{H^{s,p}}` for smooth
  $`u` orthogonal to the kernel.
* {forward}`TauCeti.IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`:
  the $`L^2(\mu)`-orthogonal projection onto the kernel is bounded in every $`H^{\sigma,p}` norm.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture II, (3.1)–(3.8)
  (the $`H^{s,p}` elliptic estimates).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate on the orthogonal complement of the kernel on a compact manifold).
-/

public section

noncomputable section

open MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal
  InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ))

/-- *The elliptic estimate on $`H^{s,p}` on the orthogonal complement of the kernel.* On a compact
manifold with a finite measure {lean}`μ` having a smooth positive density, let {lean}`P` be an
elliptic classical pseudodifferential operator of order {lean}`m`, and $`\psi_i` finitely many
cutoffs in charts $`e'_i` whose readings on {lean}`M` add up to $`1`. For finitely many cutoffs
$`\varphi_j` in charts $`e_j`, $`1 < p < \infty` and real {lean}`s` there is a constant $`C` such
that every smooth $`u` with $`\int \langle v, u \rangle \, d\mu = 0` for every smooth solution $`v`
of $`P v = 0` satisfies

$`\sum_j \|\varphi_j \cdot (u \circ e_j^{-1})\|_{H^{s + m,p}} \le C \sum_i \|\psi_i \cdot ((P u) \circ {e'_i}^{-1})\|_{H^{s,p}}`.
-/
theorem IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hPe : IsClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      (∀ v, P v = 0 → ∫ x, ⟪v x, u x⟫_ℂ ∂μ = 0) →
      ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
          ((e j).cutoffPushforwardSchwartz (he j) (φ j) u)‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) (P u))‖ := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' ψ hψ
  obtain ⟨h₁, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp.le
  -- The elliptic estimate with lower-order term of order `r = s + m - 2n`.
  obtain ⟨A, hA⟩ := hPe.exists_sum_norm_toBesselPotentialSpaceCLM_le_add he φ he' ψ hψ hp hp_top
    s (s + m - n - n)
  -- `‖u‖_{H^{r,p}} ≲ ‖u‖_{H^{s + m - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace he' ψ hp
    hp_top (t := s + m - n) (τ := s + m - n - n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)
  -- `‖u‖_{H^{s + m - n}} ≲ ‖P u‖_{H^{s - n}}` for `u` orthogonal to the kernel.
  obtain ⟨D, hD0, hD⟩ :=
    hPe.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero (c' := e') (φ := ψ)
      hμ hψ hψ (s + m - n)
  -- `‖P u‖_{H^{s - n}} ≲ ‖P u‖_{H^{s,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM he' ψ hp
    hp_top (σ := s) (τ := s + m - n - m) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  refine ⟨|A| * (1 + |B| * D * |G|), fun u hu ↦ ?_⟩
  set X := ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
    ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) (P u))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m - n - n) p
      ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ ≤ |B| * D * |G| * X := calc
    _ ≤ |B| * ‖toChartSobolevSpace he' ψ (s + m - n) u‖ :=
        (hB u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))
    _ ≤ |B| * (D * (|G| * X)) := by
        gcongr
        exact (hD u hu).trans (mul_le_mul_of_nonneg_left
          ((hG (P u)).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) hD0.le)
    _ = |B| * D * |G| * X := by ring
  calc _ ≤ A * (X + _) := hA u
    _ ≤ |A| * (X + |B| * D * |G| * X) :=
        mul_le_mul (le_abs_self A) (add_le_add_right hR X)
          (add_nonneg hX (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (abs_nonneg A)
    _ = |A| * (1 + |B| * D * |G|) * X := by ring

/-- *The kernel projection is bounded on $`H^{\sigma,p}`.* On a compact manifold with a finite
measure {lean}`μ` having a smooth positive density, let {lean}`P` be an elliptic classical
pseudodifferential operator, and $`\psi_i` finitely many cutoffs in charts $`e'_i` whose readings on
{lean}`M` add up to $`1`. For finitely many cutoffs $`\varphi_j` in charts $`e_j`, $`1 < p < \infty`
and real {lean}`σ` there is a constant $`C` such that the $`L^2(\mu)`-orthogonal projection $`w` of
every smooth $`u` onto the kernel of {lean}`P`, the smooth solution of $`P w = 0` with
$`\int \langle v, u - w \rangle \, d\mu = 0` for every smooth solution $`v` of $`P v = 0`, satisfies

$`\sum_j \|\varphi_j \cdot (w \circ e_j^{-1})\|_{H^{\sigma,p}} \le C \sum_i \|\psi_i \cdot (u \circ {e'_i}^{-1})\|_{H^{\sigma,p}}`.

The projection $`w` is unique: the difference of two such is a solution of $`P v = 0` orthogonal to
itself. -/
theorem IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hPe : IsClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, ∃ w, P w = 0 ∧
      (∀ v, P v = 0 → ∫ x, ⟪v x, u x - w x⟫_ℂ ∂μ = 0) ∧
      ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e j).cutoffPushforwardSchwartz (he j) (φ j) w)‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' ψ hψ
  obtain ⟨h₁, h₂⟩ := natCast_mul_inv_sub_inv_le_natCast (n := n) hp.le
  -- On the kernel the elliptic estimate bounds the `H^{σ,p}` norm by the `H^{σ - 2n,p}` norm.
  obtain ⟨A, hA⟩ := hPe.exists_sum_norm_toBesselPotentialSpaceCLM_le_add he φ he' ψ hψ hp hp_top
    (σ - m) (σ - n - n)
  rw [sub_add_cancel] at hA
  -- `‖w‖_{H^{σ - 2n,p}} ≲ ‖w‖_{H^{σ - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace he' ψ hp
    hp_top (t := σ - n) (τ := σ - n - n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- `‖u‖_{H^{σ - n}} ≲ ‖u‖_{H^{σ,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM he' ψ hp
    hp_top (σ := σ) (τ := σ - n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- The projection onto the kernel along the orthogonal complement in `H^{σ - n}`.
  set π := (chartSobolevExtension he' ψ he' ψ P (σ - n) (σ - n - m)).ker.projectionL _
    (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hψ (σ - n))
  refine ⟨|A| * |B| * ‖π‖ * |G|, fun u ↦ ?_⟩
  obtain ⟨w, hw, hwu, hπ⟩ := hPe.exists_projectionL_toChartSobolevSpace_eq (c' := e') (φ := ψ)
    hμ hψ hψ (σ - n) u
  refine ⟨w, hw, hwu, ?_⟩
  set X := ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
    ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hπw : ‖toChartSobolevSpace he' ψ (σ - n) w‖ ≤ ‖π‖ * (|G| * X) := by
    rw [← hπ]
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hG u).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) (norm_nonneg _))
  have hAw := hA w
  simp only [hw, map_zero, norm_zero, Finset.sum_const_zero, zero_add] at hAw
  calc _ ≤ A * _ := hAw
    _ ≤ |A| * (|B| * (‖π‖ * (|G| * X))) :=
        mul_le_mul (le_abs_self A)
          ((hB w).trans (mul_le_mul (le_abs_self B) hπw (norm_nonneg _) (abs_nonneg B)))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (abs_nonneg A)
    _ = |A| * |B| * ‖π‖ * |G| * X := by ring

end TauCeti
