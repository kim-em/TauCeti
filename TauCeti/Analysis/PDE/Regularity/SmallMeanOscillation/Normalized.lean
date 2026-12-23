/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{1,p}` estimates for coefficients of small mean oscillation, normalized by $`\lambda`

Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}`, bounded by $`\Lambda`, of small
mean oscillation: on every ball $`B` (of any radius, or of radius at most $`r_0`) some constant
matrix $`A`, uniformly elliptic with constants $`\lambda \le \Lambda`, has mean deviation
$`\frac{1}{|B|}\int_B \|a - A\|` from $`a` below a threshold. For $`2 < p < \infty`, weak solutions
of $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` satisfy $`W^{1,p}` estimates whose
constant and threshold depend on $`n`, $`p`, $`\lambda` and $`\Lambda`
({name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le` and its
companions in {module}`TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation`).

Dividing $`a` and $`G` by $`\lambda > 0` does not change the weak solutions. It turns the
ellipticity constants of the frozen matrices into $`1` and $`\Lambda / \lambda`, the bound
$`\Lambda` of $`a` into $`\Lambda / \lambda`, and a mean deviation $`\delta \lambda` into $`\delta`.
So each estimate holds with a constant $`C` and a threshold $`\delta` depending on $`\lambda` and
$`\Lambda` only through a bound $`\operatorname{ratio}` for $`\Lambda / \lambda`, once the mean
deviation is measured relative to $`\lambda`, as
$`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda`, and the datum $`G` enters as
$`\|G\|_{L^p} / \lambda`. The terms in $`u` are not divided by $`\lambda`, since they scale like the
left side. The declarations of this file are, all in the namespace TauCeti.PDE:

* {forward (full := TauCeti.PDE.forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le)}`forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le`:
  dividing by $`\lambda` turns the small mean oscillation hypothesis into its form with ellipticity
  constants $`1, \operatorname{ratio}` and threshold $`\delta` (the bound
  $`\Lambda \le \operatorname{ratio} \cdot \lambda` becomes $`\operatorname{ratio}` by
  {name}`TauCeti.PDE.norm_matrixBilinearForm_inv_smul_le`);
* {forward (full := TauCeti.PDE.exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le_of_le_mul)}`exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le_of_le_mul`
  and
  {forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le_of_le_mul)}`exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le_of_le_mul`:
  $`\|\nabla u\|_{L^p} \le C \|G\|_{L^p} / \lambda` on $`\mathbb{R}^{n+1}` for small mean
  oscillation at every scale, for solutions in $`D^{1,2}(\mathbb{R}^{n+1})` and in
  $`H^1(\mathbb{R}^{n+1})`;
* {forward (full := TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_le_mul)}`exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_le_mul`:
  the same estimate for small mean oscillation below a radius $`r_0`, when $`\nabla u` vanishes
  outside a ball of radius $`r_0 / 4`;
* {forward (full := TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_setAverage_le_of_le_mul)}`exists_eLpNorm_gradient_ball_le_of_setAverage_le_of_le_mul`:
  the interior estimate on a ball $`B(x_0, R)` with $`4R \le r_0`, with $`\|G\|_{L^p(B)} / \lambda`
  in place of $`\|G\|_{L^p(B)}`.

The normalized forms of the estimates of
{module -checked}`TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Basic` are in
{module -checked}`TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Normalized`.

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

/-- Small mean oscillation with frozen matrices of ellipticity constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` and mean deviation at most
$`\delta \lambda`, on the balls whose radius satisfies {lean}`P`, gives small mean oscillation of
$`\lambda^{-1} a` with frozen matrices $`\lambda^{-1} A` of ellipticity constants
$`1, \operatorname{ratio}` and mean deviation at most {lean}`δ`, on the same balls. -/
theorem forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le {P : ℝ → Prop}
    {lam Lam ratio δ : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hratio : Lam ≤ ratio * lam)
    (hosc : ∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → P r →
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
          ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ)
    (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) (hr : 0 < r) (hP : P r) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (ball c r) (fun _ => A) 1 ratio ∧
        ⨍ x in ball c r, ‖matrixBilinearForm ((lam⁻¹ • a) x) - matrixBilinearForm A‖ ≤ δ := by
  obtain ⟨A, hA, havg⟩ := hosc c r hr hP
  have hlam := hA.pos
  refine ⟨lam⁻¹ • A, hA.inv_smul_of_le_mul hratio, ?_⟩
  have hnorm (x : EuclideanSpace ℝ (Fin (n + 1))) :
      ‖matrixBilinearForm ((lam⁻¹ • a) x) - matrixBilinearForm (lam⁻¹ • A)‖ =
        lam⁻¹ * ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ := by
    rw [Pi.smul_apply, ← matrixBilinearForm_sub, ← smul_sub, norm_matrixBilinearForm_smul,
      abs_of_pos (inv_pos.2 hlam), matrixBilinearForm_sub]
  simp only [hnorm]
  rw [average_const_mul, inv_mul_le_iff₀ hlam]
  exact havg

/-- *The $`W^{1,p}` estimate in $`D^{1,2}(\mathbb{R}^{n+1})` for coefficients of small mean
oscillation, normalized by the ellipticity constant.* Let $`2 < p < \infty` and fix {lean}`ratio`.
There are constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and
{lean}`ratio`, with the following property. Let $`a` be a measurable coefficient matrix on
$`\mathbb{R}^{n+1}` bounded by $`\Lambda`, with $`\Lambda \le \operatorname{ratio} \cdot \lambda`,
such that on every ball $`B` some constant matrix $`A`, uniformly elliptic with constants
$`\lambda, \Lambda`, has mean deviation $`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` from
$`a`. Let $`u \in D^{1,2}_0(\mathbb{R}^{n+1})`, recorded by its gradient field, solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly, with $`G` and $`\nabla u` in
$`L^p`. Then

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p} / \lambda`.

Compare
{name}`TauCeti.PDE.exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le`,
whose constant and threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ (u : D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
                ((u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1)))))) x) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1))))))
            p volume →
          MemLp G p volume →
          eLpNorm (u : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
                (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
                  Set (EuclideanSpace ℝ (Fin (n + 1))))))
            p volume ≤ C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le (n := n) hp
      hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a lam Lam} ham hbd hratio hosc u G hu hup hG => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc 0 1 one_pos
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (fun c r hr => forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le (P := fun _ => True)
      hratio (fun c r hr _ => hosc c r hr) c r hr trivial) u (lam⁻¹ • G)
    (fun φ => by
      simp only [Pi.smul_apply, matrixBilinearForm_smul_apply, real_inner_smul_left,
        integral_const_mul, hu φ])
    hup (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- *The $`W^{1,p}` estimate for coefficients of small mean oscillation, normalized by the
ellipticity constant.* Let $`2 < p < \infty` and fix {lean}`ratio`. There are constants $`C` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the following
property. Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}` bounded by $`\Lambda`,
with $`\Lambda \le \operatorname{ratio} \cdot \lambda`, such that on every ball $`B` some constant
matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has mean deviation
$`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` from $`a`. Let $`u \in H^1(\mathbb{R}^{n+1})`
solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly, with $`G` and $`\nabla u`
in $`L^p`. Then

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p} / \lambda`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le`,
whose constant and threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r →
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
          MemLp G p volume →
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormH1_eq_of_setAverage_le (n := n) hp hp_top 1
      ratio
  refine ⟨C, δ, hδ, fun {a lam Lam} ham hbd hratio hosc u G hu hup hG => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc 0 1 one_pos
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (fun c r hr => forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le (P := fun _ => True)
      hratio (fun c r hr _ => hosc c r hr) c r hr trivial) u (lam⁻¹ • G)
    (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hup (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- *The $`W^{1,p}` estimate for coefficients of small mean oscillation below a radius, normalized
by the ellipticity constant.* Let $`2 < p < \infty` and fix {lean}`ratio`. There are constants $`C`
and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the following
property. Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}` bounded by $`\Lambda`,
with $`\Lambda \le \operatorname{ratio} \cdot \lambda`, such that on every ball $`B` of radius at
most $`r_0` some constant matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has
mean deviation $`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` from $`a`. Let
$`u \in H^1(\mathbb{R}^{n+1})` solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G`
weakly, with $`G \in L^p`, and let $`\nabla u` lie in $`L^p` and vanish almost everywhere outside a
ball of radius $`r_0 / 4`. Then

$`\|\nabla u\|_{L^p} \le C \|G\|_{L^p} / \lambda`.

The constants depend on neither $`r_0` nor $`\lambda`. Compare
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero`, whose constant
and threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
          (u : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
          (∀ᵐ x, x ∉ ball x₀ (r₀ / 4) → W1p.gradient u x = 0) →
          (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
            energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
              ∫ x, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            p volume →
          MemLp G p volume →
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1))) p volume ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p volume) := by
  obtain ⟨C, δ, hδ, H⟩ :=
    exists_eLpNorm_gradient_le_of_setAverage_le_of_gradient_eq_zero (n := n) hp hp_top 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hratio hosc x₀ u G h0 hu hup hG => ?_⟩
  rcases le_or_gt r₀ 0 with hr₀ | hr₀
  · -- For `r₀ ≤ 0` the ball is empty and the gradient vanishes almost everywhere.
    have hzero : (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume] 0 := by
      filter_upwards [h0] with x hx
      exact hx (by rw [ball_eq_empty.2 (by linarith)]; exact notMem_empty x)
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
    exact zero_le
  obtain ⟨A, hA, -⟩ := hosc 0 r₀ hr₀ le_rfl
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc) x₀ u (lam⁻¹ • G)
    h0 (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hup (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

/-- *The interior $`W^{1,p}` estimate for coefficients of small mean oscillation below a radius,
normalized by the ellipticity constant.* Let $`\mathbb{R}^{n+1}` have dimension at least two, let
$`2 < p < \infty` and $`1 / q = 1 / p + 1 / (n + 1)`, and fix {lean}`ratio`. There are constants
$`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p` and {lean}`ratio`, with the following
property. Let $`a` be a measurable coefficient matrix on $`\mathbb{R}^{n+1}` bounded by $`\Lambda`,
with $`\Lambda \le \operatorname{ratio} \cdot \lambda`, such that on every ball of radius at most
$`r_0` some constant matrix $`A`, uniformly elliptic with constants $`\lambda, \Lambda`, has mean
deviation $`\frac{1}{|B|}\int_B \|a - A\| \le \delta \lambda` from $`a`. Let $`u \in H^1(\Omega)`
solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly in an open set $`\Omega`,
and let $`B = B(x_0, R) \subseteq \Omega` with $`4R \le r_0`. If $`u`, $`\nabla u` and $`G` lie in
$`L^p(B)`, then for every constant $`m`

$`\|\nabla u\|_{L^p(B(x_0, R/2))} \le C \left(\|G\|_{L^p(B)} / \lambda + R^{-1} \left(\|u - m\|_{L^p(B)} + \|\nabla u\|_{L^q(B)}\right)\right)`.

Compare {name}`TauCeti.PDE.exists_eLpNorm_gradient_ball_le_of_setAverage_le`, whose constant and
threshold depend on $`\lambda` and $`\Lambda` separately. -/
theorem exists_eLpNorm_gradient_ball_le_of_setAverage_le_of_le_mul (hn : n ≠ 0) {p q : ℝ≥0}
    (hp : 2 < p) (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ + ((n : ℝ) + 1)⁻¹) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {r₀ lam Lam : ℝ},
        AEStronglyMeasurable a volume → (∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) →
        Lam ≤ ratio * lam →
        (∀ (c : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), 0 < r → r ≤ r₀ →
          ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
            UniformlyEllipticOn (ball c r) (fun _ => A) lam Lam ∧
              ⨍ x in ball c r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ lam * δ) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (u : W1p volume Ω 2)
          (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (m : ℝ)
          (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ}, 0 < R → 4 * R ≤ r₀ →
          ball x₀ R ⊆ Ω →
          (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
          MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            p (volume.restrict (ball x₀ R)) →
          MemLp (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) p
            (volume.restrict (ball x₀ R)) →
          MemLp G p (volume.restrict (ball x₀ R)) →
          eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
              EuclideanSpace ℝ (Fin (n + 1))) p (volume.restrict (ball x₀ (R / 2))) ≤
            C * (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict (ball x₀ R)) +
              ENNReal.ofReal R⁻¹ *
                (eLpNorm (fun x => W1p.value u x - m) p (volume.restrict (ball x₀ R)) +
                  eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) →
                    EuclideanSpace ℝ (Fin (n + 1))) q (volume.restrict (ball x₀ R)))) := by
  obtain ⟨C, δ, hδ, H⟩ := exists_eLpNorm_gradient_ball_le_of_setAverage_le hn hp hpq 1 ratio
  refine ⟨C, δ, hδ, fun {a r₀ lam Lam} ham hbd hratio hosc Ω u G m x₀ R hR hRr₀ hball hu hgrad
    hval hG => ?_⟩
  obtain ⟨A, hA, -⟩ := hosc x₀ (4 * R) (by positivity) hRr₀
  have hlam := hA.pos
  have := H (ham.const_smul lam⁻¹) (norm_matrixBilinearForm_inv_smul_le hlam hratio hbd)
    (forall_exists_uniformlyEllipticOn_and_setAverage_inv_smul_le hratio hosc) u (lam⁻¹ • G) m x₀
    hR hRr₀ hball (fun φ => by
      simpa only [smul_zero] using
        energyFormH1_smul_coefficients_eq_integral_inner_of_eq lam⁻¹ (hu φ))
    hgrad hval (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hlam.le)] at this

end PDE

end TauCeti
