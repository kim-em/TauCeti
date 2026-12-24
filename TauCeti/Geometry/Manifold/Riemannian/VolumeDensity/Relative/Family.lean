/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Deriv.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative volume of a family of metrics

For a family of metrics $`g_t` whose inner products depend $`C^k` jointly on $`(t, x)`, and a
reference metric $`g` whose inner products are $`C^k`, the relative density
$`(t, x) \mapsto J(g, g_t)(x)` is $`C^k`; this applies in particular to $`g = g_{t_0}`. On a compact
manifold, the relative volume $`V(t) = V(g_0, g_t)` with respect to any fixed metric $`g_0` is then
$`C^k` in $`t`. For $`k = 1` and $`k = 2` its first two derivatives at $`t_0` are computed by
differentiation under the integral sign, with the density and the volume taken relative to
$`g_{t_0}`:

$`V'(t_0) = \int \partial_t J(g_{t_0}, g_t) \, dV_{g_{t_0}}` and
$`V''(t_0) = \int \partial_t^2 J(g_{t_0}, g_t) \, dV_{g_{t_0}}`,

the derivatives of $`J` being taken at $`t = t_0`. Changing the reference metric $`g_0` changes $`V`
by a constant. Pointwise, if the inner products of $`g_t` at $`x` have parameter derivative $`k` at
$`t_0`, then $`\partial_t J(g_{t_0}, g_t)(x) = \frac{1}{2} \sum_i k(e_i, e_i)` in a
$`g_{t_0}`-orthonormal basis $`(e_i)`, by Jacobi's formula for the Gram determinant.

## Main results

* {forward}`Bundle.ContMDiffRiemannianMetric.contDiffAt_relativeVolume`,
  {forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume` and
  {forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_deriv_relativeVolume`: regularity and the
  first two derivatives of the relative volume of a family of metrics on a compact manifold.
* {forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolumeDensity`: the variation of the
  relative volume density of a family of metrics.
-/

public section

open Bundle MeasureTheory Set Function TauCeti
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n n' : ℕ∞ω}

section Family

/-! ### Families of metrics -/

variable {g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
  {g : ℝ → ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)} {t₀ : ℝ}

/-- *The variation of the relative volume density.* Let $`g_t` be a family of metrics whose inner
products at {lean}`x` have parameter derivative {lean}`h` at {lean}`t₀`. Then the relative volume
density of $`g_t` with respect to $`g_{t_0}` has derivative $`\frac{1}{2} \sum_i h(e_i, e_i)` at
{lean}`t₀`, for every $`g_{t_0}`-orthonormal basis $`(e_i)` of $`T_x M`: half the $`g_{t_0}`-trace
of {lean}`h`. -/
theorem hasDerivAt_relativeVolumeDensity {x : M}
    {h : TangentSpace I x → TangentSpace I x → ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, (g t₀).inner x (b i) (b j) = if i = j then 1 else 0)
    (hg : ∀ v w, HasDerivAt (fun t ↦ (g t).inner x v w) (h v w) t₀) :
    HasDerivAt (fun t ↦ relativeVolumeDensity (g t₀) (g t) x) (2⁻¹ * ∑ i, h (b i) (b i)) t₀ := by
  let G : ℝ → Matrix ι ι ℝ := fun t ↦ Matrix.of fun i j ↦ (g t).inner x (b i) (b j)
  have hG : G t₀ = 1 := by
    ext i j
    simp [G, hb, Matrix.one_apply]
  have hdet := Matrix.hasDerivAt_det_of_entries (A := G)
    (A' := Matrix.of fun i j ↦ h (b i) (b j)) (fun i j ↦ hg _ _) (by simp [hG])
  have hsqrt := hdet.sqrt (by simp [hG])
  have heq : (fun t ↦ relativeVolumeDensity (g t₀) (g t) x) = fun t ↦ √(G t).det :=
    funext fun t ↦ b.relativeVolumeDensity_eq_sqrt_det_of_orthonormal hb
  rw [heq]
  convert hsqrt using 1
  simp [hG, Matrix.trace]
  ring

variable [CompactSpace M]

/-- On a compact manifold, the relative volume of $`g_t` with respect to {lean}`g₀` differs from the
relative volume with respect to $`g_{t_0}` by a constant. -/
private theorem relativeVolume_eq_add_const :
    (fun t ↦ relativeVolume g₀ (g t)) =
      fun t ↦ relativeVolume (g t₀) (g t) + relativeVolume g₀ (g t₀) :=
  funext fun t ↦ by rw [add_comm, relativeVolume_add_relativeVolume]

/-- *Regularity of the relative volume of a family of metrics.* On a compact manifold, if the inner
products of a family of metrics $`g_t` are $`C^k` jointly in $`(t, x)` at every point $`(t_0, x)`,
then the relative volume of $`g_t` with respect to any fixed metric {lean}`g₀` is a $`C^k` function
of $`t` at {lean}`t₀`. -/
theorem contDiffAt_relativeVolume [T2Space M] {k : ℕ∞} [IsManifold I (k + 1) M]
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x)) :
    ContDiffAt ℝ k (fun t ↦ relativeVolume g₀ (g t)) t₀ := by
  have : IsManifold I k M := IsManifold.of_le (n := (k : ℕ∞ω) + 1) le_self_add
  rw [relativeVolume_eq_add_const (t₀ := t₀)]
  simp only [relativeVolume_def]
  exact (contMDiffAt_parametric_integral (I := 𝓘(ℝ)) (J := I)
    (fun x ↦ contMDiffAt_relativeVolume_integrand
      ((hg _).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)) (hg _))).contDiffAt.add
    contDiffAt_const

/-- *The first variation of the relative volume of a family of metrics.* On a compact manifold, if
the inner products of a family of metrics $`g_t` are $`C^1` jointly in $`(t, x)` at every point
$`(t_0, x)`, then the relative volume of $`g_t` with respect to any fixed metric {lean}`g₀` has
derivative $`\int \partial_t J(g_{t_0}, g_t) \, dV_{g_{t_0}}` at {lean}`t₀`. -/
theorem hasDerivAt_relativeVolume [IsManifold I 2 M]
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x)) :
    HasDerivAt (fun t ↦ relativeVolume g₀ (g t))
      (∫ x, deriv (fun s ↦ relativeVolumeDensity (g t₀) (g s) x.ofWithMetric) t₀
        ∂riemannianVolume I (WithMetric (g t₀))) t₀ := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  rw [relativeVolume_eq_add_const (t₀ := t₀)]
  simpa only [relativeVolume_def, deriv_sub_const] using
    (hasDerivAt_parametric_integral (J := I) (fun x ↦ contMDiffAt_relativeVolume_integrand
      ((hg _).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)) (hg _))).add_const
      (relativeVolume g₀ (g t₀))

/-- *The second variation of the relative volume of a family of metrics.* On a compact manifold,
if the inner products of a family of metrics $`g_t` are $`C^2` jointly in $`(t, x)` at every point
$`(t_0, x)`, then the derivative of the relative volume of $`g_t` with respect to any fixed metric
{lean}`g₀` has derivative $`\int \partial_t^2 J(g_{t_0}, g_t) \, dV_{g_{t_0}}` at {lean}`t₀`. -/
theorem hasDerivAt_deriv_relativeVolume [IsManifold I 3 M]
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x)) :
    HasDerivAt (deriv fun t ↦ relativeVolume g₀ (g t))
      (∫ x, deriv (fun s ↦ deriv (fun r ↦ relativeVolumeDensity (g t₀) (g r) x.ofWithMetric) s)
        t₀ ∂riemannianVolume I (WithMetric (g t₀))) t₀ := by
  have : IsManifold I (2 + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  have : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_num)
  rw [relativeVolume_eq_add_const (t₀ := t₀)]
  simpa only [relativeVolume_def, deriv_sub_const, deriv_add_const'] using
    hasDerivAt_deriv_parametric_integral (J := I) (μ := riemannianVolume I (WithMetric (g t₀)))
      (fun x ↦ contMDiffAt_relativeVolume_integrand
        ((hg _).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)) (hg _))

end Family

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- The total volume of a jointly smooth family on a compact manifold is smooth at a time
where the time domain contains a neighbourhood. -/
theorem IsSmoothMetricFamilyOn.contDiffAt_riemannianTotalVolume
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {s : Set ℝ}
    (hg : IsSmoothMetricFamilyOn g s) {t : ℝ} (ht : s ∈ 𝓝 t) :
    ContDiffAt ℝ ∞ (fun q ↦ riemannianTotalVolume I (WithMetric (g q))) t := by
  have : IsManifold I ((↑(⊤ : ℕ∞) : ℕ∞ω) + 1) M := by simpa using ‹IsManifold I ∞ M›
  have h := ContMDiffRiemannianMetric.contDiffAt_relativeVolume (g₀ := g t)
    (k := ⊤) (fun x ↦ (hg.contMDiffAt ht x).of_le (by simp))
  have htotal : (fun q ↦ riemannianTotalVolume I (WithMetric (g q))) =
      fun q ↦ (g t).relativeVolume (g q) + riemannianTotalVolume I (WithMetric (g t)) := by
    funext q
    rw [ContMDiffRiemannianMetric.relativeVolume_eq_sub, sub_add_cancel]
  rw [htotal]
  exact h.add contDiffAt_const

end TauCeti
