/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.LowerRange
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import scripts.DocRoles

set_option doc.verso true

/-!
# Global $`W^{1,p}` estimates on a $`C^1` domain for VMO coefficients, normalized by $`\lambda`

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`), and let $`a` be a measurable coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants $`\lambda, \Lambda`, neither symmetric nor
continuous. The global gradient estimates for the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in $`\Omega`, $`u = 0` on
$`\partial\Omega`,

uniformly in the VMO modulus of $`a`, are proved in
{module}`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity` for
$`2 < p < \infty` and in
{module}`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.LowerRange` for
$`1 < p \le 2`, with constants and a smallness threshold that depend on $`\lambda` and $`\Lambda`
separately. This file states them in normalized form: the constant $`C` and the threshold
$`\delta > 0` depend only on $`n`, $`p` and a bound $`\mathit{ratio}` for the ellipticity ratio
$`\Lambda / \lambda`, the smallness condition on the VMO modulus of $`a` at the scale $`r_0` reads
$`\eta_a(r_0) \le \lambda \delta`, and the datum is measured relative to $`\lambda`:

$`\|\nabla u\|_{L^p(\Omega)} \le C \left(1 + \left(\frac{|\Omega|}{|B(0, \min(r_0, R))|}\right)^{1/2}\right) \frac{\|G\|_{L^p(\Omega)}}{\lambda}`,

where the radius $`R > 0` depends moreover on $`\Omega`. The factor $`1 / \lambda` cannot be
dropped: for $`a = \lambda I` the solution of $`-\lambda \Delta u = -\operatorname{div} G` is
$`\lambda^{-1}` times that of $`-\Delta u = -\operatorname{div} G`.

The equation is invariant under dividing $`a` and $`G` by $`\lambda`. The coefficient field
$`a / \lambda` is uniformly elliptic with constants $`1` and $`\mathit{ratio}`
({name}`TauCeti.PDE.UniformlyEllipticOn.inv_smul_of_le_mul`), and its VMO modulus is
$`\eta_a / \lambda`, at most $`\delta` where $`\eta_a \le \lambda \delta`
({name}`Matrix.vmoModulus_toEuclideanCLM_inv_smul_le`), so each statement is the corresponding
uniform estimate at the ellipticity constants $`1, \mathit{ratio}`, applied to $`a / \lambda` and
$`G / \lambda`.

## Main declarations

* {forward}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph_of_le_mul`:
  global $`W^{1,p}` regularity of $`H^1_0` solutions for $`2 < p < \infty`.
* {forward}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two_of_le_mul`:
  the estimate for $`1 < p \le 2`, for $`W^{1,p}_0` solutions tested against $`H^1_0` functions
  whose gradient lies in the conjugate space $`L^q`.
* In the TauCeti.PDE namespace,
  {forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_le_mul)}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_le_mul`
  and
  {forward (full := TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_le_mul)}`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_le_mul`:
  for $`1 < p \le 2`, the estimate for solutions tested against $`W^{1,q}_0(\Omega)`, and existence
  of such a solution obeying it, for every datum in $`L^p`.

## References

* S.-S. Byun, L. Wang, _Elliptic equations with BMO coefficients in Reifenberg domains_, Comm. Pure
  Appl. Math. *57* (2004), 1283–1310, Theorem 1.5.
* P. Auscher, M. Qafsaoui, *Observations on $`W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) *5* (2002), 487–509.
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- *Global $`W^{1,p}` regularity on a bounded $`C^1` domain for coefficients of small VMO modulus,
normalized by the ellipticity constant.* Let $`2 < p < \infty`. There are constants $`C` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p` and a bound {lean}`ratio` for the ellipticity
ratio $`\Lambda / \lambda`, with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be
a bounded open set with $`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`). Then there is a
radius $`R > 0` such that for every scale $`r_0 > 0` and every measurable coefficient matrix $`a` on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda \le \Lambda \le \mathit{ratio} \cdot \lambda`, neither symmetric nor continuous, whose
operators $`a(x)` have VMO modulus at most $`\lambda \delta` at the scale $`r_0`, every
$`u \in H^1_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in
$`\Omega`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`, with $`G \in L^p(\Omega)`, has $`\nabla u \in L^p(\Omega)` and

$`\|\nabla u\|_{L^p(\Omega)} \le C \left(1 + \left(\frac{|\Omega|}{|B(0, \min(r_0, R))|}\right)^{1/2}\right) \frac{\|G\|_{L^p(\Omega)}}{\lambda}`.

Compare {name}`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`,
whose constants depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
            (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
              ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
            MemLp G p (volume.restrict Ω) →
            MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
              eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph (n := n) hp hp_top
      1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη u G hu0 hu hG => ?_⟩
  have hlam := hell.pos
  -- The estimate at the ellipticity constants `1, ratio`, for `a / λ` and `G / λ`.
  have key := hest hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u
    (lam⁻¹ • G) hu0
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at key

/-- *The global $`W^{1,p}` estimate on a bounded $`C^1` domain for coefficients of small VMO
modulus, $`1 < p \le 2`, normalized by the ellipticity constant.* Let $`1 < p \le 2` with conjugate
exponent {lean}`q`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`,
{lean}`p` and a bound {lean}`ratio` for the ellipticity ratio $`\Lambda / \lambda`, with the
following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph
boundary ({name}`Set.HasC1GraphBoundary`). Then there is a radius $`R > 0` such that for every scale
$`r_0 > 0` and every measurable coefficient matrix $`a` on $`\mathbb{R}^{n+1}`, uniformly elliptic
with constants $`\lambda \le \Lambda \le \mathit{ratio} \cdot \lambda`, neither symmetric nor
continuous, whose operators $`a(x)` have VMO modulus at most $`\lambda \delta` at the scale $`r_0`,
every $`u \in W^{1,p}_0(\Omega)` solving $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the
sense that
$`\int_{\Omega} \langle \nabla v, a \nabla u\rangle = -\int_{\Omega} \langle F, \nabla v\rangle` for
every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C \left(1 + \left(\frac{|\Omega|}{|B(0, \min(r_0, R))|}\right)^{1/2}\right) \frac{\|F\|_{L^p(\Omega)}}{\lambda}`.

The datum $`F` need not be square integrable. Compare
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two`, whose
constants depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p0 volume Ω p) (F : E → E),
            (∀ v : W1p0 volume Ω 2,
              MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) →
              ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
                (W1p.gradient (u : W1p volume Ω p) x) =
                  -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
            eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
              C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                (ENNReal.ofReal lam⁻¹ * eLpNorm F p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two (n := n) (q := q) hp
      hp2 1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη u F hu => ?_⟩
  have hlam := hell.pos
  -- The estimate at the ellipticity constants `1, ratio`, for `a / λ` and `F / λ`.
  have key := hest hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u
    (lam⁻¹ • F) (fun v hv => integral_matrixBilinearForm_smul_eq_of_eq lam⁻¹ (hu v hv))
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at key

/-- *The global $`W^{1,p}` estimate on a bounded $`C^1` domain for coefficients of small VMO
modulus, $`1 < p \le 2`, against $`W^{1,q}_0` test functions, normalized by the ellipticity
constant.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`. There are constants $`C` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p` and a bound {lean}`ratio` for the ellipticity
ratio $`\Lambda / \lambda`, with the following property. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be
a bounded open set with $`C^1` graph boundary ({name}`Set.HasC1GraphBoundary`). Then there is a
radius $`R > 0` such that for every scale $`r_0 > 0` and every measurable coefficient matrix $`a` on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda \le \Lambda \le \mathit{ratio} \cdot \lambda`, whose operators $`a(x)` have VMO modulus at
most $`\lambda \delta` at the scale $`r_0`, every $`u \in W^{1,p}_0(\Omega)` solving
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the sense that
$`a(u, v) = -\int_{\Omega} \langle F, \nabla v\rangle` for every $`v \in W^{1,q}_0(\Omega)`
satisfies

$`\|\nabla u\|_{L^p(\Omega)} \le C \left(1 + \left(\frac{|\Omega|}{|B(0, \min(r_0, R))|}\right)^{1/2}\right) \frac{\|F\|_{L^p(\Omega)}}{\lambda}`.

Compare
{name}`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_contDiff_graph`
in the TauCeti.PDE namespace, whose constants depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p0 volume Ω p) (F : E → E),
            (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
                (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
              -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) →
            eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
              C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                (ENNReal.ofReal lam⁻¹ * eLpNorm F p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_contDiff_graph
      (n := n) (q := q) hp hp2 1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη u F hu => ?_⟩
  have hlam := hell.pos
  -- The estimate at the ellipticity constants `1, ratio`, for `a / λ` and `F / λ`.
  have key := hest hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u
    (lam⁻¹ • F) (fun v => by
      simpa only [smul_zero] using energyFormIntegral_smul_coefficients_eq_of_eq lam⁻¹ (hu v))
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at key

/-- *The Dirichlet problem on a bounded $`C^1` domain with $`L^p` divergence data, $`1 < p \le 2`,
normalized by the ellipticity constant.* Let $`1 < p \le 2` with conjugate exponent {lean}`q`. There
are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and a bound
{lean}`ratio` for the ellipticity ratio $`\Lambda / \lambda`, with the following property. Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^1` graph boundary
({name}`Set.HasC1GraphBoundary`). Then there is a radius $`R > 0` such that for every scale
$`r_0 > 0` and every measurable coefficient matrix $`a` on $`\mathbb{R}^{n+1}`, uniformly elliptic
with constants $`\lambda \le \Lambda \le \mathit{ratio} \cdot \lambda`, whose operators $`a(x)` have
VMO modulus at most $`\lambda \delta` at the scale $`r_0`, and every
$`F \in L^p(\Omega; \mathbb{R}^{n+1})`, which need not be square integrable, the problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,
has a solution $`u \in W^{1,p}_0(\Omega)` in the sense that
$`a(u, v) = -\int_{\Omega} \langle F, \nabla v\rangle` for every $`v \in W^{1,q}_0(\Omega)`, with

$`\|\nabla u\|_{L^p(\Omega)} \le C \left(1 + \left(\frac{|\Omega|}{|B(0, \min(r_0, R))|}\right)^{1/2}\right) \frac{\|F\|_{L^p(\Omega)}}{\lambda}`.

Compare
{name}`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`
in the TauCeti.PDE namespace, whose constants depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ F : E → E, MemLp F p (volume.restrict Ω) →
            ∃ u : W1p0 volume Ω p,
              (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
                  (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
                -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) ∧
              eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  (ENNReal.ofReal lam⁻¹ * eLpNorm F p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph
      (n := n) (q := q) hp hp2 1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hex⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη F hF => ?_⟩
  have hlam := hell.pos
  -- A solution for `a / λ` and `F / λ` at the ellipticity constants `1, ratio`.
  obtain ⟨u, hu, hle⟩ := hex hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη)
    (lam⁻¹ • F) (hF.const_smul lam⁻¹)
  refine ⟨u, fun v => ?_, ?_⟩
  · -- Multiplying back by `λ` recovers the equation for `a` and `F`.
    simpa only [smul_inv_smul₀ hlam.ne', smul_zero] using
      energyFormIntegral_smul_coefficients_eq_of_eq lam (hu v)
  · rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at hle

end PDE

end TauCeti
