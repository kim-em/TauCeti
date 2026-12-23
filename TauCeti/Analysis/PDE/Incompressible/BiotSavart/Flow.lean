/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Dynamics.Flow.Interval
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Planar
import TauCeti.Analysis.PDE.Incompressible.VolumePreservation
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.Dynamics.Flow.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# The flow of a planar velocity with bounded integrable vorticity

Let $`\omega s`, for $`s \in [a, b]`, be scalar vorticities in an oriented Euclidean plane, with
$`\int |\omega s| \le A` and $`|\omega s| \le M` almost everywhere, and let
$`u s = \omega s \star K` be their Biot–Savart velocities. Suppose that $`u` is continuous in time
at every point. This holds in particular if $`\omega` is continuous into $`L^1`
({name}`Orientation.continuousOn_convolution_biotSavartKernel`). Then $`u` has a unique flow on
$`[a, b]`, and the flow is jointly continuous. Each time map is a homeomorphism that preserves area.
At small scales, the time map at time $`t` and its inverse are Hölder continuous with exponent
$`\exp(-7 (A + M) (t - a))` ({forward}`Orientation.exists_isFlowOn_convolution_biotSavartKernel`).

These are the particle trajectories of Yudovich's solutions of the two-dimensional Euler
equations, whose vorticity is bounded but need not be continuous, so that the velocity need not be
Lipschitz. The theorem does not assume that $`\omega` solves the vorticity equation.

Yudovich's solutions are the vorticities transported by the flow $`\varphi` of their own velocity:
$`\omega s (\varphi s x) = \omega a x`, that is $`\omega(t) = \omega(a) \circ \varphi(t)^{-1}`. Such
a vorticity keeps its distribution and all its $`L^p` norms
({forward}`Orientation.map_eq_of_isFlowOn_convolution_biotSavartKernel`,
{forward}`Orientation.eLpNorm_eq_of_isFlowOn_convolution_biotSavartKernel`), and it solves the
vorticity equation $`\partial_t \omega + u \cdot \nabla \omega = 0` weakly: for every $`C^1` test
function $`\psi` on $`\mathbb{R} \times E` with compact support in $`(-\infty, b) \times E`,

$`\int_{s > a} \int \omega (\partial_s \psi + u \cdot \nabla \psi) \, dx \, ds + \int \omega(a, x) \psi(a, x) \, dx = 0`

({forward}`Orientation.integral_integral_fderiv_convolution_biotSavartKernel_mul_eq_neg_integral`,
and
{forward}`Orientation.integral_integral_fderiv_convolution_biotSavartKernel_mul_eq_neg_integral_of_forall`
for all time). This is the general fact that a density transported by a measure-preserving flow is a
weak solution of the transport equation
({name}`TauCeti.IsFlowOn.integral_integral_fderiv_smul_eq_neg_integral`).

## References

* V. I. Yudovich, _Non-stationary flow of an ideal incompressible liquid_, Zh. Vychisl. Mat. i
  Mat. Fiz. 3 (1963), 1032–1066.
* A. J. Majda and A. L. Bertozzi, _Vorticity and Incompressible Flow_, Cambridge University
  Press (2002), Chapter 8, §8.2.
* G. Crippa and G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow
  in localized Yudovich spaces*, Calc. Var. Partial Differential Equations 63 (2024).
-/

public section

open ContinuousLinearMap Function MeasureTheory Metric Set
open scoped Convolution ENNReal

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω : ℝ → E → ℝ} {A M a b : ℝ}

/-- The velocities $`\omega s \star K`, $`s \in [a, b]`, are log-Lipschitz with the common constant
$`7 (A + M)`. -/
private theorem logLipschitzWith_convolution_biotSavartKernel_of_mem_Icc
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M) (s : ℝ) (hs : s ∈ Icc a b) :
    LogLipschitzWith (7 * (A + M)).toNNReal (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) :=
  (o.logLipschitzWith_convolution_biotSavartKernel (hω s hs) (hM s hs)).weaken
    (Real.toNNReal_le_toNNReal (by gcongr; exact hA s hs))

variable {φ : ℝ → E → E} {t : ℝ}

/-- Every flow on $`[a, b]` of the velocity of a vorticity bounded in $`L^1 \cap L^{\infty}`
preserves area. Unlike {forward}`Orientation.exists_isFlowOn_convolution_biotSavartKernel`, this
applies to a given flow {lean}`φ`. -/
theorem measurePreserving_of_isFlowOn_convolution_biotSavartKernel
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b) (ht : t ∈ Icc a b) :
    MeasurePreserving (φ t) :=
  hφ.measurePreserving_of_isSolenoidalOn hcont
    (o.logLipschitzWith_convolution_biotSavartKernel_of_mem_Icc hω hA hM)
    (fun s hs ↦ o.isSolenoidalOn_convolution_biotSavartKernel (hω s hs)) ht

/-- *The flow of a planar velocity with bounded integrable vorticity.* For $`s \in [a, b]` let
$`\int |\omega s| \le A` and $`|\omega s| \le M` almost everywhere, and let the velocity
$`u s = \omega s \star K` be continuous in $`s` at every point. Then $`u` has a flow $`\varphi` on
$`[a, b]`. It is unique on $`[a, b]` and jointly continuous. For every $`t \in [a, b]` the time map
$`\varphi t` is an area-preserving homeomorphism. With $`c = 7 (A + M) (t - a)`, both $`\varphi t`
and its inverse are Hölder continuous with exponent $`\exp (-c)` and constant
$`\exp (1 - \exp (-c))` on every ball of radius $`\exp(1 - \exp c) / 2`. -/
theorem exists_isFlowOn_convolution_biotSavartKernel (hω : ∀ s ∈ Icc a b, Integrable (ω s))
    (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A) (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b)) :
    ∃ φ : ℝ → E → E, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b ∧
      (∀ ψ, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) ψ a b →
        EqOn φ ψ (Icc a b)) ∧
      ContinuousOn (uncurry φ) (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∃ e : E ≃ₜ E, (e : E → E) = φ t ∧ MeasurePreserving e ∧
        ∀ x,
          HolderOnWith (Real.exp (1 - Real.exp (-(7 * (A + M) * (t - a))))).toNNReal
            (Real.exp (-(7 * (A + M) * (t - a)))).toNNReal e
            (ball x (Real.exp (1 - Real.exp (7 * (A + M) * (t - a))) / 2)) ∧
          HolderOnWith (Real.exp (1 - Real.exp (-(7 * (A + M) * (t - a))))).toNNReal
            (Real.exp (-(7 * (A + M) * (t - a)))).toNNReal e.symm
            (ball x (Real.exp (1 - Real.exp (7 * (A + M) * (t - a))) / 2)) := by
  have hLL := o.logLipschitzWith_convolution_biotSavartKernel_of_mem_Icc hω hA hM
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨φ, hφ⟩ := exists_isFlowOn_of_logLipschitzWith hcont hLL
  refine ⟨φ, hφ, fun ψ hψ ↦ hφ.eqOn_of_logLipschitzWith hLL hψ,
    hφ.continuousOn_of_logLipschitzWith hLL, fun t ht ↦ ?_⟩
  have hC : ((7 * (A + M)).toNNReal : ℝ) = 7 * (A + M) := by
    obtain ⟨y, hy⟩ := (hM t ht).exists
    have hA₀ : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA t ht)
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans hy
    exact Real.coe_toNNReal _ (by positivity)
  obtain ⟨e, he, hsymm⟩ := hφ.exists_homeomorph_of_logLipschitzWith hcont hLL ht
  refine ⟨e, he, he ▸ o.measurePreserving_of_isFlowOn_convolution_biotSavartKernel hω hA hM hcont
    hφ ht, fun x ↦ ?_⟩
  have h := hφ.holderOnWith_ball hLL ht x
  rw [hC, ← he] at h
  exact ⟨h, by simpa only [hC] using hsymm x⟩

/-! ### Vorticity transported by the flow -/

/-- *Conservation of the distribution of the vorticity.* Let {lean}`ω` be transported by the flow
{lean}`φ` of its own velocity on $`[a, b]`, that is $`\omega s (\varphi s x) = \omega a x`, as for
Yudovich's solutions $`\omega(t) = \omega(a) \circ \varphi(t)^{-1}` of the two-dimensional Euler
equations. Then for every $`t \in [a, b]` the distribution of {lean}`ω t` under Lebesgue measure is
that of {lean}`ω a`. -/
theorem map_eq_of_isFlowOn_convolution_biotSavartKernel
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b)
    (htr : ∀ s ∈ Icc a b, ∀ x, ω s (φ s x) = ω a x) (ht : t ∈ Icc a b) :
    Measure.map (ω t) volume = Measure.map (ω a) volume := by
  have hmp := o.measurePreserving_of_isFlowOn_convolution_biotSavartKernel hω hA hM hcont hφ ht
  rw [← funext (htr t ht), ← comp_def, ← AEMeasurable.map_map_of_aemeasurable
    (hmp.map_eq.symm ▸ (hω t ht).aemeasurable) hmp.aemeasurable, hmp.map_eq]

/-- *Conservation of the $`L^p` norms of the vorticity.* If {lean}`ω` is transported by the flow
{lean}`φ` of its own velocity on $`[a, b]`, then $`\|\omega t\|_p = \|\omega a\|_p` for every
$`t \in [a, b]` and every $`p \in [0, \infty]`. -/
theorem eLpNorm_eq_of_isFlowOn_convolution_biotSavartKernel
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b)
    (htr : ∀ s ∈ Icc a b, ∀ x, ω s (φ s x) = ω a x) (ht : t ∈ Icc a b) (p : ℝ≥0∞) :
    eLpNorm (ω t) p volume = eLpNorm (ω a) p volume := by
  rw [← funext (htr t ht), ← comp_def, eLpNorm_comp_measurePreserving
    (hω t ht).aestronglyMeasurable
    (o.measurePreserving_of_isFlowOn_convolution_biotSavartKernel hω hA hM hcont hφ ht)]

/-- *A vorticity transported by its own flow solves the vorticity equation weakly.* Let {lean}`ω` be
bounded in $`L^1 \cap L^{\infty}` on $`[a, b]`, with velocity $`u s = \omega s \star K` continuous
in time at every point, and let {lean}`ω` be transported by the flow {lean}`φ` of $`u`:
$`\omega s (\varphi s x) = \omega a x`. Then for every $`C^1` test function {lean}`ψ` on
$`\mathbb{R} \times E` with compact support in $`(-\infty, b) \times E`,

$`\int_{s > a} \int \omega(s, x) (\partial_s \psi + u(s, x) \cdot \nabla \psi)(s, x) \, dx \, ds = -\int \omega(a, x) \psi(a, x) \, dx`,

where $`\partial_s \psi + u \cdot \nabla \psi` is
$`\operatorname{fderiv}(\mathbb{R}, \psi, (s, x), (1, u(s, x)))`. This is the weak form of the
vorticity equation $`\partial_t \omega + u \cdot \nabla \omega = 0` on $`[a, b)` with initial value
{lean}`ω a`, in which Yudovich's solutions of the two-dimensional Euler equations are defined. -/
theorem integral_integral_fderiv_convolution_biotSavartKernel_mul_eq_neg_integral
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b)
    (htr : ∀ s ∈ Icc a b, ∀ x, ω s (φ s x) = ω a x) {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψb : tsupport ψ ⊆ Iio b ×ˢ univ) :
    ∫ s in Ioi a, ∫ x, fderiv ℝ ψ (s, x) (1, (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) * ω s x =
      -∫ x, ψ (a, x) * ω a x := by
  rcases lt_or_ge b a with hba | hab
  · -- The interval is empty, and `ψ` vanishes from time `b < a` on.
    have hnot (s : ℝ) (hs : a ≤ s) (x : E) : (s, x) ∉ tsupport ψ :=
      fun h ↦ (hψb h).1.not_ge (hba.le.trans hs)
    rw [setIntegral_congr_fun measurableSet_Ioi (g := 0) fun s hs ↦ by
      simp [fderiv_of_notMem_tsupport ℝ (hnot s (le_of_lt hs) _)]]
    simp [image_eq_zero_of_notMem_tsupport (hnot a le_rfl _)]
  have hLL := o.logLipschitzWith_convolution_biotSavartKernel_of_mem_Icc hω hA hM
  have := FiniteDimensional.completeSpace ℝ E
  simp only [← smul_eq_mul]
  refine hφ.integral_integral_fderiv_smul_eq_neg_integral
    (LogLipschitzWith.continuousOn_uncurry hLL hcont) (hφ.continuousOn_of_logLipschitzWith hLL)
    (fun s hs ↦ o.measurePreserving_of_isFlowOn_convolution_biotSavartKernel hω hA hM hcont hφ hs)
    (fun s hs ↦ ?_) htr (hω a (left_mem_Icc.2 hab)) hψ hψc hψb
  obtain ⟨e, he, -⟩ := hφ.exists_homeomorph_of_logLipschitzWith hcont hLL hs
  exact he ▸ e.measurableEmbedding

/-- *The weak vorticity equation for all time.* Let {lean}`ω` be bounded in $`L^1 \cap L^{\infty}`
uniformly for $`s \ge a`, with velocity $`u s = \omega s \star K` continuous in time at every point,
and let {lean}`ω` be transported by a flow {lean}`φ` of $`u` on $`[a, b]` for every $`b`. Then for
every compactly supported $`C^1` test function {lean}`ψ` on $`\mathbb{R} \times E`,

$`\int_{s > a} \int \omega(s, x) (\partial_s \psi + u(s, x) \cdot \nabla \psi)(s, x) \, dx \, ds = -\int \omega(a, x) \psi(a, x) \, dx`.

For $`a = 0` this is the weak formulation of the vorticity equation on $`[0, \infty) \times E` in
Yudovich's theory of the two-dimensional Euler equations. -/
theorem integral_integral_fderiv_convolution_biotSavartKernel_mul_eq_neg_integral_of_forall
    (hω : ∀ s ∈ Ici a, Integrable (ω s)) (hA : ∀ s ∈ Ici a, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Ici a, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Ici a))
    (hφ : ∀ b, IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b)
    (htr : ∀ s ∈ Ici a, ∀ x, ω s (φ s x) = ω a x) {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ s in Ioi a, ∫ x, fderiv ℝ ψ (s, x) (1, (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) * ω s x =
      -∫ x, ψ (a, x) * ω a x := by
  -- The support of `ψ` ends before some time `b`.
  obtain ⟨c, hc⟩ := (hψc.isCompact.image continuous_fst).bddAbove
  have hsub : Icc a (c + 1) ⊆ Ici a := Icc_subset_Ici_self
  exact o.integral_integral_fderiv_convolution_biotSavartKernel_mul_eq_neg_integral
    (fun s hs ↦ hω s (hsub hs)) (fun s hs ↦ hA s (hsub hs)) (fun s hs ↦ hM s (hsub hs))
    (fun x ↦ (hcont x).mono hsub) (hφ (c + 1)) (fun s hs ↦ htr s (hsub hs)) hψ hψc
    fun p hp ↦ ⟨(hc (mem_image_of_mem _ hp)).trans_lt (lt_add_one c), mem_univ _⟩

end Orientation
