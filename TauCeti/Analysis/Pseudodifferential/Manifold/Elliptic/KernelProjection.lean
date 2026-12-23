/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
public import TauCeti.Geometry.Manifold.Sobolev.Pairing
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Pseudodifferential.Manifold.Rellich
import TauCeti.LinearAlgebra.Projection
import TauCeti.MeasureTheory.Integral.ContinuousMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel projection of an elliptic operator on the Sobolev scale

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, with the Sobolev spaces $`H^s(M)` of a
chart partition ({name}`TauCeti.chartSobolevSpace`), and $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume. Let
$`P` be an elliptic classical pseudodifferential operator of order $`m` on $`M` and
$`P_s : H^s(M) \to H^{s - m}(M)` its extension ({name}`TauCeti.chartSobolevExtension`). The kernel
of $`P_s` is the finite-dimensional space $`\ker P` of smooth solutions of $`P u = 0`, for every
real $`s` ({name}`TauCeti.IsClassicalElliptic.ker_chartSobolevExtension`).

Every smooth $`v` pairs with $`H^s(M)` through the continuous extension $`\langle v, x\rangle` of
the $`L^2` pairing $`\int \langle\!\langle v, u\rangle\!\rangle \, d\mu`
({name}`TauCeti.chartSobolevPairing`), also when $`s` is negative and the elements of $`H^s(M)` are
not functions. This file shows that the elements $`L^2`-orthogonal to the kernel,

$`\ker P^\perp = \{x \in H^s(M) \mid \langle v, x\rangle = 0 \text{ for every smooth } v \text{ with } P v = 0\}`,

form a *topological complement of the kernel* of $`P_s` in $`H^s(M)`, for every real $`s`
({forward}`TauCeti.IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension`). Indeed, for a basis
$`b_j` of $`\ker P`, the pairings $`x \mapsto \langle b_j, x\rangle` restrict to an isomorphism of
$`\ker P_s` onto $`\mathbb{C}^d`, since a smooth $`u` with
$`\int \langle\!\langle u, u\rangle\!\rangle \, d\mu = 0` vanishes
({name}`Continuous.eq_zero_of_integral_inner_self_eq_zero`); so the image of $`\ker P` and the
common kernel of these pairings are topological complements
({name}`TauCeti.isTopCompl_map_iInf_ker`).

So the $`L^2`-orthogonal projection onto the kernel extends to a continuous projection of every
$`H^s(M)` onto $`\ker P_s` along $`\ker P^\perp` ({name}`Submodule.projectionL` of that complement):
on a smooth $`u` it is the smooth $`w` with $`P w = 0` and
$`\int \langle\!\langle v, u - w\rangle\!\rangle \, d\mu = 0` for every smooth $`v` with $`P v = 0`
({forward}`TauCeti.IsClassicalElliptic.exists_projectionL_toChartSobolevSpace_eq`). These
projections agree along the inclusions $`H^s(M) \subseteq H^r(M)`
({forward}`TauCeti.IsClassicalElliptic.chartSobolevInclusion_projectionL`). On the complement the
elliptic estimate holds without lower-order term:

$`\|x\|_{H^s} \le C \|P_s x\|_{H^{s - m}}` whenever $`\langle v, x\rangle = 0` for every smooth $`v`
with $`P v = 0`

({forward (full := TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero)}`IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero`,
in the namespace TauCeti), because $`P_s` has closed range
({name}`TauCeti.IsClassicalElliptic.isFredholm_chartSobolevExtension`) and is therefore bounded
below on every topological complement of its kernel
({name}`ContinuousLinearMap.exists_norm_le_mul_norm_of_mem`). In particular
$`\|x - \pi x\|_{H^s} \le C \|P_s x\|_{H^{s - m}}` for the projection $`\pi`. For smooth $`u` the
condition reads $`\int \langle\!\langle v, u\rangle\!\rangle \, d\mu = 0`
({forward (full := TauCeti.IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero)}`IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`,
in the namespace TauCeti). Without the orthogonality the estimate fails as soon as the kernel is
nonzero: on the circle the Laplacian kills the constant function $`1`.

The orthogonality is read through the pairing with the smooth kernel rather than through an
injection of $`H^s(M)` into a Hilbert space, as in
{name}`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension`; for $`s < 0`
there is no injection into $`L^2(M, \mu)` to read the $`L^2` orthogonality through.

## Main results

* {forward}`TauCeti.IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension`: the kernel of $`P_s`
  and the elements of $`H^s(M)` orthogonal to the smooth kernel are topological complements.
* {forward}`TauCeti.IsClassicalElliptic.exists_projectionL_toChartSobolevSpace_eq`: on smooth
  functions the resulting kernel projection is the $`L^2`-orthogonal projection onto the smooth
  kernel.
* {forward}`TauCeti.IsClassicalElliptic.chartSobolevInclusion_projectionL`: the resulting kernel
  projections commute with the inclusions $`H^s(M) \subseteq H^r(M)`.
* {forward (full := TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero)}`IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero`:
  the elliptic estimate without lower-order term on the orthogonal complement of the kernel.
* {forward (full := TauCeti.IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero)}`IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`:
  the same estimate for smooth functions.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate and the orthogonal complement of the kernel on a compact manifold).
* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519.
-/

public section

noncomputable section

open MeasureTheory OpenPartialHomeomorph ComplexConjugate
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {c' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
  (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1)

include hμ hψ hφ

/-- *The kernel of an elliptic operator and its orthogonal complement.* On a compact manifold with a
finite measure {lean}`μ` having a smooth positive density, let {lean}`P` be an elliptic classical
pseudodifferential operator of order {lean}`m` and $`P_s : H^s(M) \to H^{s - m}(M)` its extension.
For every real {lean}`s`, the kernel of $`P_s` and the elements $`x` of $`H^s(M)` with
$`\langle v, x\rangle = 0` for every smooth solution $`v` of $`P v = 0` are topological complements
in $`H^s(M)`. So there is a continuous projection of $`H^s(M)` onto the kernel of $`P_s`
({name}`Submodule.projectionL`) vanishing exactly on the elements orthogonal to the smooth kernel;
on smooth functions it is the $`L^2`-orthogonal projection onto the smooth kernel
({forward}`TauCeti.IsClassicalElliptic.exists_projectionL_toChartSobolevSpace_eq`).
-/
theorem IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension (hPe : IsClassicalElliptic m P)
    (s : ℝ) :
    (chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.IsTopCompl
      (⨅ v : LinearMap.ker P, (chartSobolevPairing μ hc ψ v s).ker) := by
  -- The kernel of `P_s` is the image of the finite-dimensional smooth kernel, on which the pairing
  -- of a function with itself vanishes only at zero.
  have := hPe.finiteDimensional_ker
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [hPe.ker_chartSobolevExtension hψ hφ s]
  simpa using isTopCompl_map_iInf_ker (D := toChartSobolevSpace hc ψ s)
    (B := chartSobolevPairingₛₗ hμ hψ s) fun u _ hu ↦ by
      rw [chartSobolevPairingₛₗ_apply, chartSobolevPairing_toChartSobolevSpace hμ hψ] at hu
      exact DFunLike.coe_injective
        (u.contMDiff.continuous.eq_zero_of_integral_inner_self_eq_zero hu)

/-- *The kernel projection on smooth functions is the $`L^2`-orthogonal projection.* On a compact
manifold with a finite measure {lean}`μ` having a smooth positive density, let {lean}`P` be an
elliptic classical pseudodifferential operator of order {lean}`m`. For every real {lean}`s` and
smooth {lean}`u`, the projection of $`u \in H^s(M)` onto the kernel of $`P_s` along the elements
orthogonal to the smooth kernel is a smooth $`w` with $`P w = 0` and
$`\int \langle\!\langle v, u - w\rangle\!\rangle \, d\mu = 0` for every smooth solution $`v` of
$`P v = 0`. -/
theorem IsClassicalElliptic.exists_projectionL_toChartSobolevSpace_eq
    (hPe : IsClassicalElliptic m P) (s : ℝ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ w, P w = 0 ∧ (∀ v, P v = 0 → ∫ x, ⟪v x, u x - w x⟫_ℂ ∂μ = 0) ∧
      (chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.projectionL _
          (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hφ s) (toChartSobolevSpace hc ψ s u) =
        toChartSobolevSpace hc ψ s w := by
  set hs := hPe.isTopCompl_ker_chartSobolevExtension (hc' := hc') (φ := φ) hμ hψ hφ s
  set k := (chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.projectionL _ hs
    (toChartSobolevSpace hc ψ s u)
  -- `k` lies in the kernel of `P_s`, which consists of smooth solutions.
  have hk : k ∈ (LinearMap.ker P).map (toChartSobolevSpace hc ψ s) := by
    rw [← hPe.ker_chartSobolevExtension hψ hφ s]
    exact Submodule.projectionL_apply_mem hs _
  obtain ⟨w, hw, hkw⟩ := hk
  -- `u - k` is orthogonal to the smooth kernel.
  have huk : toChartSobolevSpace hc ψ s u - k ∈
      ⨅ v : LinearMap.ker P, (chartSobolevPairing μ hc ψ v s).ker :=
    Submodule.sub_projection_mem hs.isCompl _
  refine ⟨w, hw, fun v hv ↦ ?_, hkw.symm⟩
  have h := (Submodule.mem_iInf _).1 huk ⟨v, hv⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hkw, ← map_sub,
    chartSobolevPairing_toChartSobolevSpace hμ hψ] at h
  simpa using h

/-- *The kernel projections agree along the Sobolev scale.* On a compact manifold, let {lean}`P` be
an elliptic classical pseudodifferential operator of order {lean}`m` and $`r \le s`. The projection
of $`H^s(M)` onto the kernel of $`P_s` along the elements orthogonal to the smooth kernel, followed
by the inclusion $`H^s(M) \subseteq H^r(M)`, is the inclusion followed by the corresponding
projection of $`H^r(M)`. -/
theorem IsClassicalElliptic.chartSobolevInclusion_projectionL (hPe : IsClassicalElliptic m P)
    {r s : ℝ} (hrs : r ≤ s) (x : chartSobolevSpace hc ψ s) :
    chartSobolevInclusion hc ψ hrs
        ((chartSobolevExtension hc ψ hc' φ P s (s - m)).ker.projectionL _
          (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hφ s) x) =
      (chartSobolevExtension hc ψ hc' φ P r (r - m)).ker.projectionL _
        (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hφ r)
        (chartSobolevInclusion hc ψ hrs x) := by
  set hs := hPe.isTopCompl_ker_chartSobolevExtension (hc' := hc') (φ := φ) hμ hψ hφ s
  set hr := hPe.isTopCompl_ker_chartSobolevExtension (hc' := hc') (φ := φ) hμ hψ hφ r
  -- The inclusion maps the kernel into the kernel, and the orthogonal elements to orthogonal ones.
  refine (Submodule.projection_map_apply_of_mem hs.isCompl hr.isCompl
    (chartSobolevInclusion hc ψ hrs).toLinearMap.toAddMonoidHom (fun k hk ↦ ?_) (fun y hy ↦ ?_)
    x).symm
  · rw [hPe.ker_chartSobolevExtension hψ hφ s] at hk
    obtain ⟨u, hu, hku⟩ := hk
    rw [← hku, LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe,
      hPe.ker_chartSobolevExtension hψ hφ r, LinearMap.rangeClosureMap_toRangeClosure]
    exact ⟨u, hu, rfl⟩
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      LinearMap.toAddMonoidHom_coe] at hy ⊢
    intro v
    rw [← ContinuousLinearMap.comp_apply, chartSobolevPairing_comp_chartSobolevInclusion hμ hψ,
      hy v]

/-- *The elliptic estimate on the orthogonal complement of the kernel, in every Sobolev order.* On a
compact manifold with a finite measure {lean}`μ` having a smooth positive density, let {lean}`P` be
an elliptic classical pseudodifferential operator of order {lean}`m`, and {lean}`s` real. There is
$`C > 0` with $`\|x\|_{H^s} \le C \|P_s x\|_{H^{s - m}}` for every $`x \in H^s(M)` such that
$`\langle v, x\rangle = 0` for every smooth solution $`v` of $`P v = 0`. -/
theorem IsClassicalElliptic.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero
    (hPe : IsClassicalElliptic m P) (s : ℝ) :
    ∃ C > 0, ∀ x, (∀ v, P v = 0 → chartSobolevPairing μ hc ψ v s x = 0) →
      ‖x‖ ≤ C * ‖chartSobolevExtension hc ψ hc' φ P s (s - m) x‖ := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  obtain ⟨C, hC, h⟩ := (chartSobolevExtension hc ψ hc' φ P s (s - m)).exists_norm_le_mul_norm_of_mem
    (hPe.isFredholm_chartSobolevExtension hP hψ hφ s).isClosed_range
    (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hφ s)
  exact ⟨C, hC, fun x hx ↦ h x (Submodule.mem_iInf _ |>.2 fun v ↦ hx v v.property)⟩

/-- *The elliptic estimate on the orthogonal complement of the kernel, for smooth functions.* On a
compact manifold with a finite measure {lean}`μ` having a smooth positive density, let {lean}`P` be
an elliptic classical pseudodifferential operator of order {lean}`m`, and {lean}`s` real. There is
$`C > 0` with $`\|u\|_{H^s} \le C \|P u\|_{H^{s - m}}`, in the norms of the chart readings, for
every smooth $`u` with $`\int \langle\!\langle v, u\rangle\!\rangle \, d\mu = 0` for every smooth
solution $`v` of $`P v = 0`. -/
theorem IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero
    (hPe : IsClassicalElliptic m P) (s : ℝ) :
    ∃ C > 0, ∀ u, (∀ v, P v = 0 → ∫ x, ⟪v x, u x⟫_ℂ ∂μ = 0) →
      ‖toChartSobolevSpace hc ψ s u‖ ≤ C * ‖toChartSobolevSpace hc' φ (s - m) (P u)‖ := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  obtain ⟨C, hC, h⟩ :=
    hPe.exists_norm_le_mul_norm_chartSobolevExtension_of_pairing_eq_zero
      (hc' := hc') (φ := φ) hμ hψ hφ s
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  rw [← chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ le_rfl u]
  exact h _ fun v hv ↦ by rw [chartSobolevPairing_toChartSobolevSpace hμ hψ, hu v hv]

end TauCeti
