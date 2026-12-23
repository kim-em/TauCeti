/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian of a convolution

On a finite-dimensional real inner product space, convolution with a locally integrable function
commutes with the Laplacian on $`C^2` functions with compact support:

$`\Delta (f \star g) = f \star \Delta g`.

Each second directional derivative passes onto $`g` by the rule
$`\partial_v (f \star g) = f \star \partial_v g`
({name}`HasCompactSupport.fderiv_convolution_right_apply`), and the Laplacian is their sum along an
orthonormal basis ({name}`TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`).

This is how a convolution against a fundamental solution, such as the Newtonian potential, is shown
to solve Poisson's equation: the Laplacian moves onto the smooth compactly supported factor, where
the distributional identity for the kernel applies
({forward}`TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul`). For rough $`f`, pairing
with $`\Delta\varphi` and exchanging the integrals instead moves the Laplacian onto the kernel, so
that $`-\Delta (K \star f) = f` in the sense of distributions
({forward}`TauCeti.integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub`).

It is also how a distributional solution of $`\Delta u = v` on an open set $`\Omega` is regularized:
the Laplacian of the mollification $`\rho \star u` at $`y` is the pairing of $`u` with the Laplacian
of the reflected translate $`t \mapsto \rho (y - t)` ({name}`TauCeti.reflectTranslateTestFunction`),
a test function on $`\Omega` when $`y - t \in \Omega` for every $`t` in the support of $`\rho`. At
such points $`\Delta (\rho \star u)(y) = (\rho \star v)(y)`
({forward}`TauCeti.laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq`); when $`\Omega` is
the whole space, this holds everywhere.

The same holds when the distributional Laplacian of a function $`u`, locally integrable on
$`\Omega`, is a measure $`\nu` on $`\Omega`, as for the Riesz measure of a subharmonic function: at
such points $`\Delta (\rho \star u)(y) = \int \rho(y - t) \, d\nu(t)`
({forward}`TauCeti.laplacian_convolution_apply_eq_integral_of_integral_laplacian_smul_eq`). If
$`\nu` is finite on compact sets, the Laplacians of the mollifications $`\rho_{\varepsilon} \star u`
therefore converge to $`\nu` against every continuous function with compact support in $`\Omega`
({forward}`TauCeti.tendsto_integral_laplacian_normed_convolution_smul`), since the mollifications of
$`\nu` do ({name}`ContDiffBump.tendsto_integral_integral_normed_sub_smul`). This is the convergence
$`\mu_{u * \rho_{\varepsilon}} \to \mu_u` of the Riesz measures used to pass to the limit in Green's
representation of $`u * \rho_{\varepsilon}` (Demailly, Chapter I, Proposition 4.22).

## Main declarations

* {forward}`HasCompactSupport.laplacian_convolution_right`:
  $`\Delta (f \star_{L, \mu} g) = f \star_{L, \mu} \Delta g`.
* {forward}`TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul`: if
  $`-\Delta K = \delta` in the sense of distributions, then $`-\Delta (K \star f) = f` for every
  $`C^2` function $`f` with compact support.
* {forward}`TauCeti.integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub`: if
  $`\int \Delta\varphi(x) K(x - t) \, dx = -\varphi(t)` for every pole $`t`, then
  $`\int \Delta\varphi \, (K \star f) = -\int \varphi f` for every integrable $`f` with compact
  support.
* {forward}`TauCeti.laplacian_reflectTranslateTestFunction`: the Laplacian of the reflected
  translate $`t \mapsto \rho (y - t)` is $`t \mapsto \Delta\rho(y - t)`.
* {forward}`TauCeti.laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq`: if
  $`\Delta u = v` in the sense of distributions on $`\Omega` and $`\rho` is smooth with compact
  support, then $`\Delta (\rho \star u)(y) = (\rho \star v)(y)` whenever $`y - t \in \Omega` for
  every $`t` in the support of $`\rho`.
* {forward}`TauCeti.laplacian_convolution_apply_eq_integral_of_integral_laplacian_smul_eq`: if
  $`\Delta u = \nu` in the sense of distributions on $`\Omega` for a measure $`\nu` on $`\Omega`,
  then $`\Delta (\rho \star u)(y) = \int \rho(y - t) \, d\nu(t)` at the same points.
* {forward}`TauCeti.eventually_continuousOn_laplacian_normed_convolution`: for $`u` locally
  integrable on an open $`U`, the Laplacians of the mollifications $`\rho_{\varepsilon} \star u` are
  continuous on each compact subset of $`U` once $`\rho_{\varepsilon}` is small enough.
* {forward}`TauCeti.tendsto_integral_laplacian_normed_convolution_smul`: if moreover $`\nu` is
  finite on compact sets, then
  $`\int \Delta (\rho_{\varepsilon} \star u) \cdot g \to \int g \, d\nu` as the normalized bumps
  $`\rho_{\varepsilon}` shrink, for every continuous $`g` with compact support in $`\Omega`.

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter I, §4 (Corollary 4.19 and
  Proposition 4.22).
-/

public section

open ContinuousLinearMap Filter InnerProductSpace Laplacian Metric MeasureTheory
open scoped ContDiff Convolution Distributions Topology

variable {E E₀ E' F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E₀} {g : E → E'}

/-- *The Laplacian of a convolution.* If {lean}`f` is locally integrable and {lean}`g` is $`C^2`
with compact support, then $`\Delta (f \star g) = f \star \Delta g`. -/
theorem HasCompactSupport.laplacian_convolution_right (L : E₀ →L[ℝ] E' →L[ℝ] F)
    (hcg : HasCompactSupport g) (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 2 g) :
    Δ (f ⋆[L, μ] g) = f ⋆[L, μ] Δ g := by
  set b := stdOrthonormalBasis ℝ E
  -- The directional derivatives of `g` are again compactly supported, and `C¹`.
  have hdir : ∀ v : E, HasCompactSupport (fun y => fderiv ℝ g y v) ∧
      ContDiff ℝ 1 (fun y => fderiv ℝ g y v) := fun v =>
    ⟨(hcg.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E' => A v) (zero_apply v),
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const⟩
  -- Each second directional derivative of `f ⋆ g` is the convolution of `f` with that of `g`.
  have hterm : ∀ x v, fderiv ℝ (fun y => fderiv ℝ (f ⋆[L, μ] g) y v) x v =
      (f ⋆[L, μ] fun y => fderiv ℝ (fun z => fderiv ℝ g z v) y v) x := fun x v =>
    hcg.fderiv_fderiv_convolution_right_apply L hf hg x v v
  funext x
  have hu : DifferentiableAt ℝ (fderiv ℝ (f ⋆[L, μ] g)) x :=
    ((hcg.contDiff_convolution_right L hf hg).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x
  have hint : ∀ i ∈ Finset.univ, Integrable
      (fun t => L (f t) (fderiv ℝ (fun z => fderiv ℝ g z (b i)) (x - t) (b i))) μ := fun i _ =>
    ((hdir (b i)).1.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E' => A (b i))
      (zero_apply _) |>.convolutionExists_right L hf
      (((hdir (b i)).2.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
  simp_rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hu, hterm, convolution_def]
  rw [← integral_finsetSum _ hint]
  congr 1 with t
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x - t)), map_sum]

namespace TauCeti

/-- *Convolution with a fundamental solution solves Poisson's equation.* Let {lean}`K` be locally
integrable with $`-\Delta K = \delta` in the sense of distributions, tested against real $`C^2`
functions with compact support: $`\int \Delta\varphi(y) K(x - y) \, dy = -\varphi(x)` for every such
$`\varphi` and every $`x`. Then for every {lean}`f` of class $`C^2` with compact support,
{lean}`Δ (K ⋆ f) = -f`. -/
theorem laplacian_convolution_eq_neg_of_integral_laplacian_mul [μ.IsNegInvariant]
    [CompleteSpace F] {K : E → ℝ} {f : E → F} (hK : LocallyIntegrable K μ)
    (hKΔ : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ x,
      ∫ y, Δ φ y * K (x - y) ∂μ = -φ x)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : Δ (K ⋆[lsmul ℝ ℝ, μ] f) = -f := by
  rw [hc.laplacian_convolution_right _ hK hf]
  funext x
  have hint := hc.laplacian.convolutionExists_right (lsmul ℝ ℝ) hK hf.continuous_laplacian x
  -- Test against every continuous linear functional `φ`, which reduces to real values.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => ?_
  have hφf : ContDiff ℝ 2 (φ ∘ f) := φ.contDiff.comp hf
  calc φ ((K ⋆[lsmul ℝ ℝ, μ] Δ f) x)
      = ∫ t, K t * φ (Δ f (x - t)) ∂μ := by
        rw [convolution_def, ← φ.integral_comp_comm hint]
        simp
    _ = ∫ y, Δ (φ ∘ f) y * K (x - y) ∂μ := by
        rw [← integral_sub_left_eq_self _ μ x]
        congr 1 with y
        rw [sub_sub_cancel, hf.contDiffAt.laplacian_CLM_comp_left, Function.comp_apply, mul_comm]
    _ = φ ((-f) x) := by
        rw [hKΔ _ hφf (hc.comp_left φ.map_zero) x]
        simp

/-- *Convolution with a fundamental solution solves Poisson's equation weakly.* Let {lean}`K` be
locally integrable and let {lean}`φ` be $`C^2` with compact support, with
$`\int \Delta\varphi(x) K(x - t) \, dx = -\varphi(t)` for every pole $`t`, as when
$`-\Delta K = \delta` in the sense of distributions. Then for every integrable {lean}`f` with
compact support, $`\int \Delta\varphi \, (K \star f) = -\int \varphi f`: tested against {lean}`φ`,
{lean}`-Δ (K ⋆ f) = f`. -/
theorem integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub
    [μ.IsNegInvariant] {K φ f : E → ℝ} (hK : LocallyIntegrable K μ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hΔ : ∀ t, ∫ x, Δ φ x * K (x - t) ∂μ = -φ t) (hf : Integrable f μ)
    (hfc : HasCompactSupport f) :
    ∫ x, Δ φ x * (K ⋆[lsmul ℝ ℝ, μ] f) x ∂μ = -∫ x, φ x * f x ∂μ := by
  rw [integral_mul_convolution_eq_integral_mul_integral_left_comp_sub hφ.continuous_laplacian
    hφc.laplacian hK hf hfc, ← integral_neg]
  simp_rw [hΔ, mul_neg, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian of the reflected translate $`t \mapsto \rho (y - t)` is the reflected translate of
the Laplacian of {lean}`ρ`. -/
@[simp]
theorem laplacian_reflectTranslateTestFunction {Ω : TopologicalSpace.Opens E} (ρ : E → F)
    (y : E) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hy : ∀ t ∈ tsupport ρ, y - t ∈ Ω) (t : E) :
    Δ (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) t = Δ ρ (y - t) := by
  have hcomp : (reflectTranslateTestFunction ρ y hρ hρc hy : E → F) = fun s ↦ ρ (y - s) := by
    ext s
    simp
  rw [hcomp]
  exact congrFun (laplacian_comp_sub_left ρ y) t

/-- *Mollifying a distributional solution of $`\Delta u = v`.* Let $`\Delta u = v` in the sense of
distributions on the open set {lean}`Ω`: $`\int \Delta\varphi \cdot u = \int \varphi \cdot v` for
every test function $`\varphi` on {lean}`Ω`. If {lean}`ρ` is smooth with compact support and
$`y - t \in \Omega` for every $`t` in the support of {lean}`ρ`, then the mollification {lean}`ρ ⋆ u`
satisfies {lean}`Δ (ρ ⋆ u) y = (ρ ⋆ v) y`. -/
theorem laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq [μ.IsNegInvariant]
    {Ω : TopologicalSpace.Opens E} {u v : E → F} (hu : LocallyIntegrable u μ)
    (huv : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, (φ : E → ℝ) x • v x ∂μ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {y : E}
    (hy : ∀ t ∈ tsupport ρ, y - t ∈ Ω) :
    Δ (ρ ⋆[lsmul ℝ ℝ, μ] u) y = (ρ ⋆[lsmul ℝ ℝ, μ] v) y := by
  rw [← convolution_flip, hρc.laplacian_convolution_right _ hu (hρ.of_le (by simp)),
    convolution_def, ← convolution_flip, convolution_def]
  simpa only [flip_apply, lsmul_apply, reflectTranslateTestFunction_apply,
    laplacian_reflectTranslateTestFunction] using huv (reflectTranslateTestFunction ρ y hρ hρc hy)

/-- *Mollifying a function whose distributional Laplacian is a measure.* Let {lean}`u` be locally
integrable on the open set {lean}`Ω`, with distributional Laplacian the measure {lean}`ν` on
{lean}`Ω`: $`\int \Delta\varphi \cdot u = \int \varphi \, d\nu` for every test function $`\varphi`
on {lean}`Ω`. If {lean}`ρ` is smooth with compact support and $`y - t \in \Omega` for every $`t` in
the support of {lean}`ρ`, then $`\Delta (\rho \star u)(y) = \int \rho(y - t) \, d\nu(t)`. Only the
values of {lean}`u` near $`y - \operatorname{tsupport}(\rho)` enter, so {lean}`u` need not be
integrable near the frontier of {lean}`Ω`. -/
theorem laplacian_convolution_apply_eq_integral_of_integral_laplacian_smul_eq [μ.IsNegInvariant]
    {Ω : TopologicalSpace.Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) {ν : Measure Ω}
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ t, (φ : E → ℝ) t ∂ν)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {y : E}
    (hy : ∀ t ∈ tsupport ρ, y - t ∈ Ω) :
    Δ (ρ ⋆[lsmul ℝ ℝ, μ] u) y = ∫ t, ρ (y - t) ∂ν := by
  -- The reflected translate `y - tsupport ρ` has a compact neighbourhood `K` in `Ω`.
  have hK₀ : IsCompact ((y - ·) '' tsupport ρ) :=
    hρc.isCompact.image (continuous_const.sub continuous_id)
  obtain ⟨δ, hδ, hδΩ⟩ := hK₀.exists_cthickening_subset_open Ω.isOpen
    (Set.image_subset_iff.2 hy)
  set K := cthickening δ ((y - ·) '' tsupport ρ)
  have hK : IsCompact K := hK₀.cthickening
  -- Cutting `u` off outside `K` changes `ρ ⋆ u` nowhere near `y`.
  have hw : LocallyIntegrable (K.indicator u) μ :=
    ((integrable_indicator_iff hK.measurableSet).2
      (hu.integrableOn_compact_subset hδΩ hK)).locallyIntegrable
  have heq : ρ ⋆[lsmul ℝ ℝ, μ] u =ᶠ[𝓝 y] ρ ⋆[lsmul ℝ ℝ, μ] K.indicator u := by
    filter_upwards [ball_mem_nhds y hδ] with z hz
    exact (convolution_indicator_eq_of_forall_sub_mem _ fun t ht ↦
      mem_cthickening_of_dist_le (z - t) (y - t) δ ((y - ·) '' tsupport ρ)
        ⟨t, subset_tsupport _ ht, rfl⟩ (by rw [dist_sub_right]; exact (mem_ball.1 hz).le)).symm
  rw [(laplacian_congr_nhds heq).self_of_nhds, ← convolution_flip,
    hρc.laplacian_convolution_right _ hw (hρ.of_le (by simp)), convolution_def]
  have h := huν (reflectTranslateTestFunction ρ y hρ hρc hy)
  simp only [reflectTranslateTestFunction_apply, laplacian_reflectTranslateTestFunction] at h
  rw [← h]
  congr 1 with t
  simp only [flip_apply, lsmul_apply, smul_eq_mul]
  by_cases ht : t ∈ K
  · rw [Set.indicator_of_mem ht, mul_comm]
  · have hyt : y - t ∉ tsupport (Δ ρ) := fun h ↦
      ht (self_subset_cthickening _ ⟨y - t, tsupport_laplacian_subset ρ h, sub_sub_cancel y t⟩)
    simp [image_eq_zero_of_notMem_tsupport hyt]

omit [SFinite μ] in
/-- *Mollifications have continuous Laplacians on compact sets.* Let {lean}`u` be locally integrable
on the open set {lean}`U`. If the normalized bumps $`\rho i` have outer radii tending to $`0`, then
for every compact $`K \subseteq U` the Laplacian of the mollification $`\rho(i) \star u` is
eventually continuous on {lean}`K`. -/
theorem eventually_continuousOn_laplacian_normed_convolution {U K : Set E} (hU : IsOpen U)
    {u : E → F} (hu : LocallyIntegrableOn u U μ) (hK : IsCompact K) (hKU : K ⊆ U) {ι : Type*}
    {l : Filter ι} {ρ : ι → ContDiffBump (0 : E)} (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) :
    ∀ᶠ i in l, ContinuousOn (Δ ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] u)) K := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  filter_upwards [hρ.eventually (gt_mem_nhds hδ)] with i hi
  exact fun x hx ↦ ((ρ i).contDiffAt_normed_convolution (n := 2) hU hu
    (((closedBall_subset_cthickening hx _).trans (cthickening_mono hi.le K)).trans hδU)
    |>.continuousAt_laplacian.continuousWithinAt)

omit [SFinite μ] [μ.IsAddLeftInvariant] in
/-- *The Laplacians of the mollifications converge to the Riesz measure.* Let {lean}`u` be locally
integrable on the open set {lean}`Ω`, with distributional Laplacian a measure {lean}`ν` on {lean}`Ω`
that is finite on compact sets: $`\int \Delta\varphi \cdot u = \int \varphi \, d\nu` for every test
function $`\varphi` on {lean}`Ω`. If the normalized bumps $`\rho i` have outer radii tending to
$`0`, then $`\int \Delta (\rho(i) \star u) \cdot g \to \int g \, d\nu` for every continuous
{lean}`g` with compact support in {lean}`Ω`, with values in any Banach space. -/
theorem tendsto_integral_laplacian_normed_convolution_smul [μ.IsAddHaarMeasure]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {Ω : TopologicalSpace.Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (huν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ t, (φ : E → ℝ) t ∂ν)
    {g : E → G} (hg : Continuous g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω)
    {ι : Type*} {l : Filter ι} {ρ : ι → ContDiffBump (0 : E)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, Δ ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] u) x • g x ∂μ) l
      (𝓝 (∫ t, g t ∂ν)) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hgc.isCompact.exists_cthickening_subset_open Ω.isOpen hgΩ
  refine (ContDiffBump.tendsto_integral_integral_normed_sub_smul (μ := μ) hg hgc hgΩ hρ).congr' ?_
  filter_upwards [hρ.eventually (gt_mem_nhds hδ)] with i hi
  congr 1 with x
  by_cases hx : x ∈ tsupport g
  · -- Near the support of `g`, the mollification only reads `u` inside `Ω`.
    rw [laplacian_convolution_apply_eq_integral_of_integral_laplacian_smul_eq hu huν
      (ρ i).contDiff_normed ((ρ i).hasCompactSupport_normed' μ) fun t ht ↦
        hδΩ (cthickening_mono hi.le _ ((ρ i).sub_mem_cthickening_of_mem_tsupport_normed hx ht))]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end TauCeti
