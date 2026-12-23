/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.Boundary.LowerRange
import scripts.DocRoles

set_option doc.verso true

/-!
# Meyers' global $`W^{1,p}` theory under inverse-coercive ellipticity

Let $`a` be a measurable coefficient field on an open set $`\Omega \subseteq \mathbb{R}^n` which is
uniformly elliptic in the almost-everywhere inverse-coercive sense
({name}`TauCeti.PDE.IsUniformlyEllipticAE`) with constants $`0 < \lambda \le \Lambda \le K \lambda`:
for almost every $`x \in \Omega` and every $`\xi`, $`\xi \cdot a(x)\xi \ge \lambda \|\xi\|^2` and
$`\xi \cdot a(x)^{-1}\xi \ge \Lambda^{-1} \|\xi\|^2`, with no symmetry. This is the ellipticity
hypothesis of the divergence-form theory. Suppose that the complement of $`\Omega` has density at
least $`\theta > 0` at its points up to a scale $`r_0 > 0`,
$`\theta |B(z, r)| \le |B(z, r) \setminus \Omega|` for $`z \notin \Omega` and $`0 < r \le r_0`, as
for Lipschitz domains. This file proves Meyers' global theory of the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`

under this hypothesis, for exponents near $`2` on either side (Meyers, Theorem 1). The range of
exponents is $`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))`, where
$`A` depends only on the dimension $`n` and the normalization of the Haar measure
({name}`TauCeti.PDE.meyersGain`); it is positive and shrinks as the ratio bound $`K` grows or
$`\theta` decreases ({name}`TauCeti.PDE.meyersGain_antitoneOn`). The constants depend only on $`n`,
the normalization of the Haar measure, $`K`, $`\theta` and $`\varepsilon`, and the datum enters
through $`\|F\| / \lambda`. All declarations are in the namespace
{name}`TauCeti.PDE.IsUniformlyEllipticAE`.

* *Above $`2`, up to the boundary.* For $`u \in H^1_0(\Omega)` solving the problem with
  $`F \in L^2(\Omega; \mathbb{R}^n)`, the gradient of the zero extension of $`u` satisfies a reverse
  Hölder inequality with exponent $`2 + \varepsilon` on every ball of radius at most $`r_0`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence)}`exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence`),
  so $`\nabla u \in L^{2+\varepsilon}(\Omega)` on a bounded $`\Omega` when
  $`F \in L^{2+\varepsilon}(\Omega)`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_memLp_gradient_divergence)}`exists_memLp_gradient_divergence`).
* *Above $`2`, globally.*
  $`\int_\Omega \|\nabla u\|^{2+\varepsilon} \le C \left(|B_{r_0}|^{-\varepsilon/2} \left(\int_\Omega (\|F\|/\lambda)^2\right)^{(2+\varepsilon)/2} + \int_\Omega (\|F\|/\lambda)^{2+\varepsilon}\right)`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_lintegral_enorm_gradient_rpow_le_divergence)}`exists_lintegral_enorm_gradient_rpow_le_divergence`),
  and in norm form
  $`\|\nabla u\|_{L^{2+\varepsilon}(\Omega)} \le \left(C \left(1 + (|\Omega| / |B_{r_0}|)^{\varepsilon/2}\right)\right)^{1/(2+\varepsilon)} \|F\|_{L^{2+\varepsilon}(\Omega)} / \lambda`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_eLpNorm_gradient_le_divergence)}`exists_eLpNorm_gradient_le_divergence`).
* *Below $`2`.* For the conjugate exponent $`p = (2+\varepsilon)/(1+\varepsilon)` and $`\Omega` of
  finite measure, every $`u \in W^{1,p}_0(\Omega)` with
  $`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
  every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^{2+\varepsilon}(\Omega)` satisfies the same
  bound with $`L^p` norms
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_eLpNorm_gradient_conjExponent_le_divergence)}`exists_eLpNorm_gradient_conjExponent_le_divergence`);
  for every $`F \in L^p(\Omega; \mathbb{R}^n)` there is exactly one such $`u`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence)}`exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence`),
  and a solution tested against $`W^{1,2+\varepsilon}_0(\Omega)` obeying the bound
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le)}`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le`).
* *Well-posedness below $`2` on a bounded set.* On a bounded $`\Omega` the estimate holds for every
  weak solution $`u \in W^{1,p}_0(\Omega)` tested against $`C_c^{\infty}(\Omega)`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction)}`exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction`),
  and for every $`F \in L^p(\Omega; \mathbb{R}^n)` the problem has exactly one such weak solution
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence)}`exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence`).

## The argument

An inverse-coercive field with constants $`(\lambda, \Lambda)` agrees almost everywhere on $`\Omega`
with a field satisfying the pointwise operator-bound predicate
{name}`TauCeti.PDE.UniformlyEllipticOn` everywhere, with the same constants
({name}`TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_eq_uniformlyEllipticOn`). Every weak formulation
above only sees $`a` through integrals over $`\Omega`, so the two fields have the same weak
solutions, and each statement is its operator-bound counterpart applied to the representative:
{name}`TauCeti.PDE.exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence`,
{name}`TauCeti.PDE.exists_memLp_gradient_divergence`,
{name}`TauCeti.PDE.exists_lintegral_enorm_gradient_rpow_le_divergence`,
{name}`TauCeti.PDE.exists_eLpNorm_gradient_le_divergence`,
{name}`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence`,
{name}`TauCeti.PDE.exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence`,
{name}`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le`,
{name}`TauCeti.PDE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction` and
{name}`TauCeti.PDE.exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence`.
The constants of these depend on the ellipticity constants only through the bound $`K` for their
ratio and through $`\lambda` in $`\|F\| / \lambda`, so they are calibrated against the
inverse-coercive pair.

## References

* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 189–206, Theorem 1.
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti.PDE

namespace IsUniformlyEllipticAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-! ### Above the exponent $`2` -/

/-- *Meyers' higher integrability estimate up to the boundary under inverse-coercive ellipticity.*
There is a constant $`A`, depending only on the dimension $`n` and the normalization of {lean}`mu`,
with the following property. Let $`K` bound the ellipticity ratio, let $`\theta > 0` and let
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))`. There is a
constant $`C`, depending only on $`n`, the normalization of {lean}`mu`, $`K`, $`\theta` and
$`\varepsilon`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le K \lambda`, not necessarily symmetric, let $`F \in L^2(\Omega; \mathbb{R}^n)`, and let
$`u \in H^1_0(\Omega)` satisfy $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every
$`v \in H^1_0(\Omega)`. Suppose that the complement of $`\Omega` has density at least $`\theta` at
its points up to the scale $`r_0`: $`\theta |B(z, r)| \le |B(z, r) \setminus \Omega|` for
$`z \notin \Omega` and $`0 < r \le r_0`. Then for every ball $`B = B(x_0, R)` with $`R \le r_0`,
centred anywhere,

$`\mathop{\rlap{\,-}\int}_{\frac{1}{2}B} \|\mathbf{1}_\Omega \nabla u\|^{2 + \varepsilon} \le C \left(\left(\mathop{\rlap{\,-}\int}_B \|\mathbf{1}_\Omega \nabla u\|^2\right)^{(2 + \varepsilon)/2} + \mathop{\rlap{\,-}\int}_B (\|\mathbf{1}_\Omega F\|/\lambda)^{2 + \varepsilon}\right)`,

where $`1_{\Omega} \nabla u` is the gradient of the zero extension of $`u`. The averages are
extended-valued. -/
theorem exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∃ C : ℝ≥0,
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2}
        {r₀ : ℝ} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      R ≤ r₀ →
      ⨍⁻ x in ball x₀ (R / 2), ‖(Omega : Set (EuclideanSpace ℝ ι)).indicator
          (W1p.gradient (u : W1p mu Omega 2)) x‖ₑ ^ (2 + ε) ∂mu ≤
        C * ((⨍⁻ x in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ ι)).indicator
          (W1p.gradient (u : W1p mu Omega 2)) x‖ₑ ^ (2 : ℝ) ∂mu) ^ ((2 + ε) / 2) +
          ⨍⁻ x in ball x₀ R,
            (‖(Omega : Set (EuclideanSpace ℝ ι)).indicator F x‖ₑ / ENNReal.ofReal lam) ^ (2 + ε)
              ∂mu) := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_setLAverage_enorm_indicator_gradient_rpow_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {Omega a lam Lam F u r₀ x₀ R} h hK ha hF hu hdens hR => ?_⟩
  -- Replace `a` by an almost everywhere equal field with the pointwise operator bound.
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  exact hC (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF
    (fun v => (energyFormH1_congr_ae hab.symm .rfl .rfl _ _).trans (hu v)) hdens hR

/-- *Meyers' theorem up to the boundary under inverse-coercive ellipticity.* There is a constant
$`A`, depending only on the dimension $`n` and the normalization of {lean}`mu`, with the following
property. Let $`K` bound the ellipticity ratio, let $`\theta > 0` and let
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))`. Let $`\Omega` be
bounded, and suppose that the complement of $`\Omega` has density at least $`\theta` at its points
up to a scale $`r_0 > 0`. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the
inverse-coercive sense with constants $`\lambda, \Lambda`, $`\Lambda \le K \lambda`, not necessarily
symmetric, and let $`u \in H^1_0(\Omega)` satisfy
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in H^1_0(\Omega)`. If
$`F \in L^{2 + \varepsilon}(\Omega; \mathbb{R}^n)`, then
$`\nabla u \in L^{2 + \varepsilon}(\Omega)`. -/
theorem exists_memLp_gradient_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2}
        {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ → Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      MemLp F (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) →
      MemLp (W1p.gradient (u : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) := by
  obtain ⟨A, hM⟩ := PDE.exists_memLp_gradient_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle {Omega a lam Lam F u r₀} h hK ha hu hdens hr₀ hb hF => ?_⟩
  obtain ⟨a', haa', ha'⟩ := h.exists_ae_eq_uniformlyEllipticOn
  exact hM K hθ ε hε hεle (ha'.mono_set (subset_univ _)) hK (ha.congr haa')
    (fun v => (energyFormH1_congr_ae haa'.symm .rfl .rfl _ _).trans (hu v)) hdens hr₀ hb hF

/-- *Meyers' global estimate above $`2` under inverse-coercive ellipticity.* Let $`n \ge 1` be the
dimension, let $`K` bound the ellipticity ratio and let $`\theta > 0`. There is a constant $`A`,
depending only on $`n` and the normalization of {lean}`mu`, and for each
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` a constant $`C`,
depending only on $`n`, $`K`, $`\theta` and $`\varepsilon`, with the following property. Let $`a` be
measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le K \lambda`, not necessarily symmetric, let
$`F \in L^2(\Omega; \mathbb{R}^n)`, and let $`u \in H^1_0(\Omega)` satisfy
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in H^1_0(\Omega)`. Suppose that
the complement of $`\Omega` has density at least $`\theta` at its points up to a scale $`r_0 > 0`.
Then

$`\int_\Omega \|\nabla u\|^{2+\varepsilon} \le C \left(|B_{r_0}|^{-\varepsilon/2} \left(\int_\Omega (\|F\|/\lambda)^2\right)^{(2+\varepsilon)/2} + \int_\Omega (\|F\|/\lambda)^{2+\varepsilon}\right)`,

where $`B_{r_0}` is a ball of radius $`r_0`. No boundedness of $`\Omega` is assumed. -/
theorem exists_lintegral_enorm_gradient_rpow_le_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2}
        {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      ∫⁻ x in Omega, ‖W1p.gradient (u : W1p mu Omega 2) x‖ₑ ^ (2 + ε) ∂mu ≤
        C * ((mu (ball 0 r₀))⁻¹ ^ (ε / 2) *
            (∫⁻ x in Omega, (‖F x‖ₑ / ENNReal.ofReal lam) ^ (2 : ℝ) ∂mu) ^ ((2 + ε) / 2) +
          ∫⁻ x in Omega, (‖F x‖ₑ / ENNReal.ofReal lam) ^ (2 + ε) ∂mu) := by
  obtain ⟨A, hM⟩ := PDE.exists_lintegral_enorm_gradient_rpow_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {Omega a lam Lam F u r₀} h hK ha hF hu hdens hr₀ => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  exact hC (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF
    (fun v => (energyFormH1_congr_ae hab.symm .rfl .rfl _ _).trans (hu v)) hdens hr₀

/-- *Meyers' global estimate above $`2` under inverse-coercive ellipticity, in norm form.* Let $`K`
bound the ellipticity ratio and let $`\theta > 0`. There is a constant $`A`, depending only on the
dimension and the normalization of {lean}`mu`, and for each
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` a constant $`C`,
depending only on the dimension, $`K`, $`\theta` and $`\varepsilon`, with the following property.
Under the hypotheses of
{name}`TauCeti.PDE.IsUniformlyEllipticAE.exists_lintegral_enorm_gradient_rpow_le_divergence`,

$`\|\nabla u\|_{L^{2+\varepsilon}(\Omega)} \le \left(C \left(1 + (|\Omega| / |B_{r_0}|)^{\varepsilon/2}\right)\right)^{1/(2+\varepsilon)} \|F\|_{L^{2+\varepsilon}(\Omega)} / \lambda`,

where $`B_{r_0}` is a ball of radius $`r_0`. The bound is finite when $`\Omega` has finite measure
and $`F \in L^{2+\varepsilon}(\Omega)`. -/
theorem exists_eLpNorm_gradient_le_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega 2}
        {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      eLpNorm (W1p.gradient (u : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) ≤
        (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
          eLpNorm F (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ := PDE.exists_eLpNorm_gradient_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {Omega a lam Lam F u r₀} h hK ha hF hu hdens hr₀ => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  exact hC (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF
    (fun v => (energyFormH1_congr_ae hab.symm .rfl .rfl _ _).trans (hu v)) hdens hr₀

/-! ### Below the exponent $`2` -/

/-- *Meyers' global estimate below $`2` under inverse-coercive ellipticity.* Let $`K` bound the
ellipticity ratio and let $`\theta > 0`. There is a constant $`A`, depending only on the dimension
and the normalization of {lean}`mu`, and for each
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` a constant $`C`,
depending only on the dimension, $`K`, $`\theta` and $`\varepsilon`, with the following property for
the exponent $`p = (2+\varepsilon)/(1+\varepsilon)`, the conjugate of $`2 + \varepsilon`. Let
$`\Omega \subseteq \mathbb{R}^n` be open of finite measure, and suppose that its complement has
density at least $`\theta` at its points up to a scale $`r_0 > 0`. Let $`a` be measurable and
uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le K \lambda`, not necessarily symmetric, and let $`u \in W^{1,p}_0(\Omega)` satisfy
$`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^{2+\varepsilon}(\Omega)`. Then

$`\|\nabla u\|_{L^p(\Omega)} \le \left(C \left(1 + (|\Omega| / |B_{r_0}|)^{\varepsilon/2}\right)\right)^{1/(2+\varepsilon)} \|F\|_{L^p(\Omega)} / \lambda`,

where $`B_{r_0}` is a ball of radius $`r_0`. The test functions include $`C_c^{\infty}(\Omega)`. -/
theorem exists_eLpNorm_gradient_conjExponent_le_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p}
        {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        MemLp (W1p.gradient (v : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ → mu Omega ≠ ∞ →
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
          eLpNorm F p (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ := PDE.exists_eLpNorm_gradient_conjExponent_le_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {p _ _ Omega a lam Lam F u r₀} h hK ha hu hdens hr₀ hfin => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine hC (hb.mono_set (subset_univ _)) hK (ha.congr hab) (fun v hv => ?_) hdens hr₀ hfin
  rw [← hu v hv]
  exact integral_congr_ae (hab.mono fun x hx => by simp only [hx])

/-- *Existence, and uniqueness in a solution class, for the Dirichlet problem in $`W^{1,p}_0` below
$`2` under inverse-coercive ellipticity.* Let $`K` bound the ellipticity ratio and let
$`\theta > 0`. There is a constant $`A`, depending only on the dimension and the normalization of
{lean}`mu`, with the following property for every
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` and the conjugate
exponent $`p = (2+\varepsilon)/(1+\varepsilon)` of $`2 + \varepsilon`. Let
$`\Omega \subseteq \mathbb{R}^n` be open of finite measure, and suppose that its complement has
density at least $`\theta` at its points up to a scale $`r_0 > 0`. Let $`a` be measurable and
uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le K \lambda`, not necessarily symmetric. Then for every
$`F \in L^p(\Omega; \mathbb{R}^n)` the Dirichlet problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,
has exactly one solution $`u \in W^{1,p}_0(\Omega)` in the following sense:
$`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^{2+\varepsilon}(\Omega)`. These test functions
include $`C_c^{\infty}(\Omega)`; uniqueness among all solutions tested only against
$`C_c^{\infty}(\Omega)` on a bounded $`\Omega` is, in the same namespace,
{forward}`exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence`. -/
theorem exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ → mu Omega ≠ ∞ →
      ∃! u : W1p0 mu Omega p, ∀ v : W1p0 mu Omega 2,
        MemLp (W1p.gradient (v : W1p mu Omega 2)) (ENNReal.ofReal (2 + ε)) (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_existsUnique_forall_setIntegral_matrixBilinearForm_eq_divergence (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle {p _ _ Omega a lam Lam F r₀} h hK ha hF hdens hr₀ hfin => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine (existsUnique_congr fun u => forall₂_congr fun v _ => ?_).1
    (hM K hθ ε hε hεle (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF hdens hr₀ hfin)
  rw [integral_congr_ae (g := fun x => matrixBilinearForm (a x)
    (W1p.gradient (v : W1p mu Omega 2) x) (W1p.gradient (u : W1p mu Omega p) x))
    (hab.mono fun x hx => by simp only [hx])]

/-- *Meyers' $`W^{1,p}` solutions of the Dirichlet problem below $`2` under inverse-coercive
ellipticity.* Let $`K` bound the ellipticity ratio and let $`\theta > 0`. There is a constant $`A`,
depending only on the dimension and the normalization of {lean}`mu`, and for each
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` a constant $`C`,
depending only on the dimension, $`K`, $`\theta` and $`\varepsilon`, with the following property for
the exponent $`p = (2+\varepsilon)/(1+\varepsilon)` and its conjugate $`q = 2 + \varepsilon`. Let
$`\Omega \subseteq \mathbb{R}^n` be open of finite measure, and suppose that its complement has
density at least $`\theta` at its points up to a scale $`r_0 > 0`. Let $`a` be measurable and
uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le K \lambda`, not necessarily symmetric, and let $`F \in L^p(\Omega; \mathbb{R}^n)`,
which need not be square integrable. Then the Dirichlet problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega` has
a solution $`u \in W^{1,p}_0(\Omega)`, in the sense that
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)`, with

$`\|\nabla u\|_{L^p(\Omega)} \le \left(C \left(1 + (|\Omega| / |B_{r_0}|)^{\varepsilon/2}\right)\right)^{1/(2+\varepsilon)} \|F\|_{L^p(\Omega)} / \lambda`,

where $`B_{r_0}` is a ball of radius $`r_0`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le
    [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], p = ENNReal.ofReal (2 + ε).conjExponent →
      q = ENNReal.ofReal (2 + ε) →
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r₀ : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ → mu Omega ≠ ∞ →
      ∃ u : W1p0 mu Omega p,
        (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0
            (jetField (u : W1p mu Omega p)) (jetField (v : W1p mu Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ∧
        eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
          (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
            eLpNorm F p (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_conjExponent_le
      (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {p q} _ _ hp hq {Omega a lam Lam F r₀} h hK ha hF hdens hr₀ hfin => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  obtain ⟨u, hu, hle⟩ :=
    hC hp hq (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF hdens hr₀ hfin
  exact ⟨u, fun v => (energyFormIntegral_congr_ae _ _ _ _ _ _ hab .rfl .rfl .rfl .rfl).trans
    (hu v), hle⟩

/-- *Meyers' global estimate below $`2` on a bounded open set under inverse-coercive ellipticity,
for weak solutions.* Let $`K` bound the ellipticity ratio and let $`\theta > 0`. There is a constant
$`A`, depending only on the dimension and the normalization of {lean}`mu`, and for each
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` a constant $`C`,
depending only on the dimension, $`K`, $`\theta` and $`\varepsilon`, with the following property for
the exponent $`p = (2+\varepsilon)/(1+\varepsilon)`, the conjugate of $`2 + \varepsilon`. Let
$`\Omega \subseteq \mathbb{R}^n` be a bounded open set whose complement has density at least
$`\theta` at its points up to a scale $`r_0 > 0`, as every bounded Lipschitz domain does for some
$`\theta` and $`r_0`
({name (scope := "TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity")}`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`).
Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with
constants $`\lambda, \Lambda`, $`\Lambda \le K \lambda`, not necessarily symmetric, let
$`F \in L^p(\Omega; \mathbb{R}^n)`, and let $`u \in W^{1,p}_0(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the usual sense:
$`\int_\Omega \langle \nabla \varphi, a \nabla u \rangle = -\int_\Omega \langle F, \nabla \varphi \rangle`
for every $`\varphi \in C_c^{\infty}(\Omega)`. Then

$`\|\nabla u\|_{L^p(\Omega)} \le \left(C \left(1 + (|\Omega| / |B_{r_0}|)^{\varepsilon/2}\right)\right)^{1/(2+\varepsilon)} \|F\|_{L^p(\Omega)} / \lambda`,

where $`B_{r_0}` is a ball of radius $`r_0`. -/
theorem exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) → ∃ C : ℝ≥0,
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p0 mu Omega p}
        {r₀ : ℝ},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      eLpNorm (W1p.gradient (u : W1p mu Omega p)) p (mu.restrict Omega) ≤
        (C * (1 + (mu Omega / mu (ball 0 r₀)) ^ (ε / 2))) ^ (2 + ε)⁻¹ *
          eLpNorm F p (mu.restrict Omega) / ENNReal.ofReal lam := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction
      (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM K hθ ε hε hεle
  refine ⟨C, fun {p _ _ Omega a lam Lam F u r₀} hbd h hK ha hF hu hdens hr₀ => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine hC hbd (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF (fun φ => ?_) hdens hr₀
  rw [← hu φ]
  exact integral_congr_ae (hab.mono fun x hx => by simp only [hx])

/-- *Well-posedness of the Dirichlet problem in $`W^{1,p}_0` below $`2` on a bounded open set under
inverse-coercive ellipticity.* Let $`K` bound the ellipticity ratio and let $`\theta > 0`. There is
a constant $`A`, depending only on the dimension and the normalization of {lean}`mu`, with the
following property for every
$`0 < \varepsilon \le \operatorname{meyersGain}(n, A(1 + K^2, 1 + \theta^{-1}))` and the conjugate
exponent $`p = (2+\varepsilon)/(1+\varepsilon)` of $`2 + \varepsilon`. Let
$`\Omega \subseteq \mathbb{R}^n` be a bounded open set whose complement has density at least
$`\theta` at its points up to a scale $`r_0 > 0`, as every bounded Lipschitz domain does for some
$`\theta` and $`r_0`. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the
inverse-coercive sense with constants $`\lambda, \Lambda`, $`\Lambda \le K \lambda`, not necessarily
symmetric. Then for every $`F \in L^p(\Omega; \mathbb{R}^n)` the Dirichlet problem
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in $`\Omega`, $`u = 0` on $`\partial\Omega`,
has exactly one weak solution $`u \in W^{1,p}_0(\Omega)` in the usual sense:
$`\int_\Omega \langle \nabla \varphi, a \nabla u \rangle = -\int_\Omega \langle F, \nabla \varphi \rangle`
for every $`\varphi \in C_c^{\infty}(\Omega)`. Its gradient obeys the bound of
{name}`exists_eLpNorm_gradient_conjExponent_le_divergence_of_forall_testFunction`, in the same
namespace. -/
theorem exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence
    [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ (K : ℝ) {θ : ℝ}, 0 < θ → ∀ ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + K ^ 2) * (1 + θ⁻¹)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate (ENNReal.ofReal (2 + ε))]
        {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r₀ : ℝ},
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)) →
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F p (mu.restrict Omega) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ r, 0 < r → r ≤ r₀ →
        θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < r₀ →
      ∃! u : W1p0 mu Omega p, ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient (u : W1p mu Omega p) x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  obtain ⟨A, hM⟩ :=
    PDE.exists_existsUnique_forall_testFunction_setIntegral_matrixBilinearForm_eq_divergence
      (mu := mu)
  refine ⟨A, fun K θ hθ ε hε hεle {p _ _ Omega a lam Lam F r₀} hbd h hK ha hF hdens hr₀ => ?_⟩
  obtain ⟨b, hab, hb⟩ := h.exists_ae_eq_uniformlyEllipticOn
  refine (existsUnique_congr fun u => forall_congr' fun φ => ?_).1
    (hM K hθ ε hε hεle hbd (hb.mono_set (subset_univ _)) hK (ha.congr hab) hF hdens hr₀)
  rw [integral_congr_ae (g := fun x => matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
    (W1p.gradient (u : W1p mu Omega p) x)) (hab.mono fun x hx => by simp only [hx])]

end IsUniformlyEllipticAE

end TauCeti.PDE
