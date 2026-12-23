/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation.Normalized
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The VMO $`W^{1,p}` estimates for coefficients of small mean oscillation, normalized by $`\lambda`

The estimates of {module}`TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic`, for weak
solutions of $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` whose coefficients have
small mean oscillation below a radius $`r_0`, have constants and thresholds depending on $`n`, $`p`,
$`\lambda` and $`\Lambda`. As in
{module}`TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation.Normalized`, dividing $`a` and $`G` by
$`\lambda > 0` gives forms whose constant $`C` and threshold $`\delta` depend on $`\lambda` and
$`\Lambda` only through a bound $`\mathrm{ratio}` for $`\Lambda / \lambda`, once the mean deviation
is measured as $`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` and the datum $`G` enters as
$`\|G\|_{L^p} / \lambda`. The theorems of this file are these normalized forms, all in the namespace
TauCeti.PDE:

* {forward (full := TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le_of_le_mul)}`exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le_of_le_mul`
  and
  {forward (full := TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le_of_le_mul)}`exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le_of_le_mul`:
  the interior estimates on a ball $`B(x_0, R)` with $`4R \le r_0`, with $`\|G\|_{L^p(B)} / \lambda`
  in place of $`\|G\|_{L^p(B)}`;
* {forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_le_mul)}`exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_le_mul`:
  the whole-space estimate
  $`\|\nabla u\|_{L^p} \le C \left(\|G\|_{L^p} / \lambda + r_0^{-1} \|u\|_{L^p}\right)` for small
  mean oscillation below $`r_0`.

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475.
* G. Di Fazio, *Lᵖ estimates for divergence form elliptic equations with discontinuous
  coefficients*, Boll. Un. Mat. Ital. A (7) *10* (1996), 409–420.
-/

public section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- *The interior $`W^{1,p}` estimate for coefficients of small mean oscillation, normalized by the
ellipticity constant.* Let $`2 < p < \infty` and fix {lean}`ratio`. There are constants $`C` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the following
property. Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}` bounded by $`\Lambda`,
with $`\Lambda \le \mathrm{ratio} \cdot \lambda`, such that on every ball $`B` of radius at most
$`r_0` some constant matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has mean
deviation $`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` from $`a`. Let $`u \in H^1(\Omega)`
solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, let
$`B(x_0, R) \subseteq \Omega` with $`4 R \le r_0`, and let $`u`, $`\nabla u` and $`G` lie in
$`L^p(B(x_0, R))`. Then

$`\|\nabla u\|_{L^p(B(x_0, R/2))} \le C \left(\|G\|_{L^p(B(x_0, R))} / \lambda + |B(x_0, R)|^{1/p - 1/2} \|\nabla u\|_{L^2(B(x_0, R))}\right)`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le`, whose
constant and threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
          {R : ℝ}, 0 < R → 4 * R ≤ r₀ → ball x₀ R ⊆ (Ω : Set _) →
        ∀ (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.value u) p (volume.restrict (ball x₀ R)) →
          MemLp (W1p.gradient u) p (volume.restrict (ball x₀ R)) →
          MemLp G p (volume.restrict (ball x₀ R)) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict (ball x₀ R)) +
              volume (ball x₀ R) ^ (p.toReal⁻¹ - 2⁻¹) *
                eLpNorm (W1p.gradient u) 2 (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_ball_le_eLpNorm_two_of_setAverage_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hratio hosc Ω x₀ R hR hRr₀ hball u G hu hval hgrad
    hG => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc x₀ (4 * R) (by positivity) hRr₀
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc) hR hRr₀ hball u
    (lam⁻¹ • G) (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hval hgrad (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- *The interior $`W^{1,p}` estimate for coefficients of small mean oscillation, with the $`L^p`
norm of $`u` on the right, normalized by the ellipticity constant.* Let $`2 < p < \infty` and fix
{lean}`ratio`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`
and {lean}`ratio`, with the following property. Let $`a` be a measurable coefficient matrix on
$`\mathbb{R}^{n+1}` bounded by $`\Lambda`, such that on every ball $`B` of radius at most $`r_0`
some constant matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has mean deviation
$`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` from $`a`. Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in $`\Omega`, let
$`B(x_0, 2R) \subseteq \Omega` with $`4 R \le r_0`, let $`a` be uniformly elliptic with constants
$`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda` on $`B(x_0, 2R)`, and let $`\nabla u` lie in
$`L^p(B(x_0, R))`. Then

$`\|\nabla u\|_{L^p(B(x_0, R/2))} \le C \left(\|G\|_{L^p(B(x_0, 2R))} / \lambda + R^{-1} \|u\|_{L^p(B(x_0, 2R))}\right)`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le`, whose
constant and threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
          {R : ℝ}, UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam → Lam ≤ ratio * lam →
          4 * R ≤ r₀ → ball x₀ (2 * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        ∀ (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u) p (volume.restrict (ball x₀ R)) →
          eLpNorm (W1p.gradient u) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict (ball x₀ (2 * R))) +
              ENNReal.ofReal R⁻¹ *
                eLpNorm (W1p.value u) p (volume.restrict (ball x₀ (2 * R)))) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_ball_le_eLpNorm_value_of_setAverage_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hosc Ω x₀ R hell hratio hRr₀ hball u G hu hgrad =>
    ?_⟩
  have hlam := hell.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc)
    (hell.inv_smul_of_le_mul hratio) hRr₀ hball u (lam⁻¹ • G)
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hgrad
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- *The $`W^{1,p}` estimate on $`\mathbb{R}^{n+1}` for coefficients of small mean oscillation below
a radius, normalized by the ellipticity constant.* Let $`2 < p < \infty` and fix {lean}`ratio`.
There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let $`a` be a measurable coefficient matrix on
$`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, such that on every ball $`B` of radius at
most $`r_0 > 0` some constant matrix $`A`, uniformly elliptic with the same constants, has mean
deviation $`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` from $`a`. Then every
$`u \in H^1(\mathbb{R}^{n+1})` solving $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G`
weakly, with $`\nabla u \in L^p`, satisfies

$`\|\nabla u\|_{L^p} \le C \left(\|G\|_{L^p} / \lambda + r_0^{-1} \|u\|_{L^p}\right)`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le`, whose
constant and threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le_of_le_mul {p : ℝ≥0∞}
    (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        0 < r₀ → AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ (u : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            p volume →
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume + ENNReal.ofReal r₀⁻¹ *
              eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_le_eLpNorm_value_of_setAverage_le (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} hr₀ ham hell hratio hosc u G hu hgrad => ?_⟩
  have hlam := hell.pos
  have := H hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc) u (lam⁻¹ • G)
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hgrad
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

end PDE

end TauCeti
