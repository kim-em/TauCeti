/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.GlobalEstimate
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.InnerProductSpace.ReifenbergFlat
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.ZeroOrderShift.Basic
import TauCeti.Topology.MetricSpace.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# Global $`W^{1,p}` regularity on a $`C^1` domain for coefficients of vanishing mean oscillation

Let $`2 < p < \infty`, let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1`
graph boundary ({name}`Set.HasC1GraphBoundary`), and let $`a` be a measurable coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`, neither symmetric nor
continuous. This file proves that every weak solution $`u \in H^1_0(\Omega)` of

$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in $`\Omega`, $`u = 0` on
$`\partial\Omega`,

with $`G \in L^p(\Omega)` has its gradient in $`L^p(\Omega)`, with an estimate that depends on the
coefficients only through $`\lambda`, $`\Lambda` and their VMO modulus. There are constants $`C` and
$`\delta > 0`, depending only on $`n`, $`p`, $`\lambda` and $`\Lambda`, and a radius $`R > 0`,
depending moreover on $`\Omega`, such that if the VMO modulus of the operators $`a(x)` at the scale
$`r_0` is at most $`\delta`, then

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, \min r_0 R)|)^{1/2}) \|G\|_{L^p(\Omega)}`

({forward}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`). So
one constant serves every coefficient field whose VMO modulus at a common scale $`r_0` is below the
threshold. Nothing is assumed about the integrability of $`\nabla u` beyond $`L^2`: the membership
$`\nabla u \in L^p(\Omega)` is part of the conclusion. A coefficient field of vanishing mean
oscillation has such a scale, so for each such field there is a constant $`C` with
$`\|\nabla u\|_{L^p(\Omega)} \le C \|G\|_{L^p(\Omega)}`
({forward}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph`).

This is the counterpart for coefficients of vanishing mean oscillation of the theorem for
coefficients continuous up to the boundary,
{name (scope := "TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp")}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`,
and the global counterpart of the interior regularity theorem
{name}`TauCeti.PDE.exists_memLp_gradient_ball_and_eLpNorm_le_of_vmoModulus_le`. The exponents
$`1 < p \le 2` are treated in
{module -checked}`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.LowerRange`.

## The argument

The theorem of Byun and Wang on Reifenberg-flat domains
({name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`) gives the
estimate with $`C` and a flatness threshold $`\delta'`, both depending only on $`n`, $`p`,
$`\lambda` and $`\Lambda`, for coefficients whose mean oscillation relative to $`\Omega` is at most
$`\delta' \lambda` on every ball of radius at most the flatness scale. Put
$`\delta = \delta' \lambda`.

* *Flatness.* A domain with $`C^1` graph boundary and compact frontier is $`(\delta', R)`-Reifenberg
  flat for some $`R > 0` ({name}`Set.HasC1GraphBoundary.exists_isReifenbergFlat`), hence
  $`(\delta', \min r_0 R)`-flat.
* *Oscillation.* On a ball of radius at most $`r_0`, the average of $`a` is a constant matrix,
  elliptic with the constants of $`a`, from which $`a` deviates in mean by at most the VMO modulus
  of $`a` at the scale $`r_0`
  ({name}`TauCeti.PDE.exists_uniformlyEllipticOn_const_and_setAverage_le_of_vmoModulus_le`).
  Restricting the deviation to $`\Omega` only decreases its average
  ({name}`TauCeti.PDE.forall_exists_uniformlyEllipticOn_and_setAverage_le_of_vmoModulus_le`).
  Together with flatness this is
  {forward}`Set.HasC1GraphBoundary.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le`.
* *The weak equation.* Tested against test functions, it holds against all of $`H^1_0(\Omega)` by
  density ({name}`TauCeti.PDE.forall_energyFormH1_restrictL_eq_inner`), which is the form the
  theorem of Byun and Wang takes.

## References

* S.-S. Byun, L. Wang, _Elliptic equations with BMO coefficients in Reifenberg domains_, Comm.
  Pure Appl. Math. *57* (2004), 1283–1310, Theorem 1.5.
* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) *10* (1996), 409–420.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- On a set {lean}`Ω` of finite measure and for $`\rho > 0`, the constant
$`C (1 + (|\Omega| / |B(0, \rho)|)^{1/2})` of the estimates uniform in the VMO modulus is finite, so
it is a constant $`C' \in \mathbb{R}\ge0`. This is how those estimates give one for a single
coefficient field, at a scale {lean}`ρ` where its VMO modulus is small. -/
theorem exists_coe_eq_mul_one_add_rpow (C : ℝ≥0) {Ω : Set E} (hΩ : volume Ω ≠ ⊤) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ C' : ℝ≥0,
      (C' : ℝ≥0∞) = C * (1 + (volume Ω / volume (ball (0 : E) ρ)) ^ (2⁻¹ : ℝ)) := by
  refine ⟨C * (1 + (volume Ω / volume (ball (0 : E) ρ)) ^ (2⁻¹ : ℝ)).toNNReal, ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.div_ne_top hΩ (measure_ball_pos volume _ hρ).ne')⟩)]

/-- *A $`C^1` domain with compact frontier and coefficients of small VMO modulus satisfy the
hypotheses on Reifenberg-flat domains.* Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a set with
$`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`) and compact frontier, for instance a bounded
one, and let $`\delta > 0`. There is a radius $`R > 0` with the following property. Let $`a` be a
measurable coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda, \Lambda`, whose operators $`a(x)` have VMO modulus at most $`\eta \ge 0` at a scale
$`r_0`. Then {lean}`Ω` is $`(\delta, \min r_0 R)`-Reifenberg flat, and on every ball $`B` of radius
at most $`\min r_0 R` some constant matrix $`A_B`, uniformly elliptic on {lean}`Ω` with the
constants of $`a`, has $`⨍_B 1_\Omega \|a - A_B\| \le \eta`. These are the flatness and oscillation
hypotheses of the theorems of Byun and Wang, such as
{name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat`. The radius $`R`
depends only on {lean}`Ω` and {lean}`δ`. -/
theorem _root_.Set.HasC1GraphBoundary.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le
    {Ω : Set E} (hbdry : Ω.HasC1GraphBoundary) (hK : IsCompact (frontier Ω)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ {lam Lam : ℝ} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ η : ℝ},
      AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam → 0 ≤ η →
      vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal η →
      Ω.IsReifenbergFlat δ (min r₀ R) ∧
        ∀ z ρ, 0 < ρ → ρ ≤ min r₀ R → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          UniformlyEllipticOn Ω (fun _ => A) lam Lam ∧
            ⨍ w in ball z ρ, Ω.indicator
              (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ η := by
  obtain ⟨R, hR, hflat⟩ := hbdry.exists_isReifenbergFlat hK hδ
  exact ⟨R, hR, fun ham hell hη0 hη => ⟨hflat.mono le_rfl (min_le_right _ _),
    fun z ρ hρ hρR => forall_exists_uniformlyEllipticOn_and_setAverage_le_of_vmoModulus_le ham hell
      hη0 hη Ω z ρ hρ (hρR.trans (min_le_left _ _))⟩⟩

/-- *Global $`W^{1,p}` regularity on a bounded $`C^1` domain, uniformly in the VMO modulus of the
coefficients.* Let $`2 < p < \infty`. There are constants $`C` and $`\delta > 0`, depending only on
{lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`). Then there is a radius $`R > 0` such that for every scale
$`r_0 > 0` and every measurable coefficient matrix $`a` on $`\mathbb{R}^{n+1}`, uniformly elliptic
with constants $`\lambda, \Lambda`, neither symmetric nor continuous, whose operators $`a(x)` have
VMO modulus at most $`\delta` at the scale $`r_0`, every $`u \in H^1_0(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`, with $`G \in L^p(\Omega)`, has $`\nabla u \in L^p(\Omega)` and

$`\|\nabla u\|_{L^p(\Omega)} \le C (1 + (|\Omega| / |B(0, \min r_0 R)|)^{1/2}) \|G\|_{L^p(\Omega)}`.

Nothing is assumed about the integrability of $`\nabla u` beyond $`L^2`. The coefficients enter only
through $`\lambda`, $`\Lambda` and the scale $`r_0`, and $`\Omega` only through $`R` and its
measure. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤ ENNReal.ofReal δ →
          ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
            (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
              ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
            MemLp G p (volume.restrict Ω) →
            MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
              eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  eLpNorm G p (volume.restrict Ω) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic.
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, 1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ hell => absurd hell.pos hlam.not_gt⟩⟩
  obtain ⟨C, δ, hδ, hRF⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_mul_of_isReifenbergFlat (n := n) hp hp_top (Lam := Lam)
      hlam
  refine ⟨C, δ * lam, mul_pos hδ hlam, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hRΩ⟩ :=
    hbdry.exists_isReifenbergFlat_and_setAverage_le_of_vmoModulus_le hΩ.isCompact_frontier hδ
  refine ⟨R, hR, fun {a r₀} hr₀ ham hell hη u G hu0 hu hGp => ?_⟩
  obtain ⟨hflat, hosc⟩ := hRΩ ham hell (mul_pos hδ hlam).le hη
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The weak equation holds against all of `H¹₀(Ω)`.
  have hG2 : MemLp (fun x => G x - 0) 2 (volume.restrict Ω) := by
    simpa only [sub_zero] using hGp.mono_exponent hp.le
  have huΩ := forall_energyFormH1_restrictL_eq_inner le_rfl
    (memLp_energyIntegrand_zero_zero_of_norm_le hell.upper_nonneg ham.restrict
      fun x _ => hell.opNorm_matrixBilinearForm_le (mem_univ x)) hu hG2
  rw [W1p.restrictL_self] at huΩ
  have hu' (v : W1p0 volume Ω 2) : energyFormH1 a 0 0 u (v : W1p volume Ω 2) =
      ∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ := by
    rw [huΩ v, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG2.coeFn_toLp] with x hx
    rw [hx, sub_zero]
  -- The theorem of Byun and Wang at the scale `min r₀ R`.
  exact hRF (u := ⟨u, hu0⟩) (hell.mono_set (subset_univ _)) ham.restrict hΩ.measure_lt_top.ne hu'
    (lt_min hr₀ hR) hflat hosc hGp

/-- *Global $`W^{1,p}` regularity on a bounded domain with $`C^1` boundary for coefficients of
vanishing mean oscillation.* Let $`2 < p < \infty` and let $`\Omega \subseteq \mathbb{R}^{n+1}` be a
bounded open set with $`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`). Let {lean}`a` be a
coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`,
neither symmetric nor continuous, whose operators $`a(x)` have vanishing mean oscillation. There is
a constant $`C` such that every $`u \in H^1_0(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in {lean}`Ω`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`, with $`G \in L^p(\Omega)`, has $`\nabla u \in L^p(\Omega)` and

$`\|\nabla u\|_{L^p(\Omega)} \le C \|G\|_{L^p(\Omega)}`.

Nothing is assumed about the integrability of $`\nabla u` beyond $`L^2`: the membership
$`\nabla u \in L^p(\Omega)` is part of the conclusion. The constant depends on {lean}`a` only
through $`\lambda`, $`\Lambda` and a scale at which its VMO modulus is small, as made explicit in
{name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`. For
coefficients continuous up to the boundary this is
{name (scope := "TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp")}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`.
-/
theorem exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
      MemLp G p (volume.restrict Ω) →
      MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
        eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤ C * eLpNorm G p (volume.restrict Ω) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph (n := n) hp hp_top
      lam Lam
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  -- The VMO modulus of `a` falls below `δ` at some scale `r₀`.
  obtain ⟨r₀, hr₀, hη⟩ := (memVMO_iff.1 hvmo).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨C', hC'⟩ := exists_coe_eq_mul_one_add_rpow C hΩ.measure_lt_top.ne (lt_min hr₀ hR)
  refine ⟨C', fun u G hu0 hu hGp => ?_⟩
  rw [hC']
  exact hest hr₀ (aestronglyMeasurable_of_memBMO_toEuclideanCLM hvmo.memBMO) hell hη u G hu0 hu hGp

end PDE

end TauCeti
