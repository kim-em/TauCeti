/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.Harnack
public import TauCeti.Analysis.PDE.Regularity.HigherIntegrability
public import TauCeti.Analysis.PDE.Regularity.HolderContinuity
public import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import TauCeti.Analysis.PDE.Regularity.LowerOrder
import TauCeti.Analysis.PDE.Regularity.Supersolution.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# De Giorgi–Nash–Moser and Meyers under inverse-coercive ellipticity

Let $`a` be a measurable coefficient field on an open set of $`\mathbb{R}^n` which is uniformly
elliptic in the almost-everywhere inverse-coercive sense
({name}`TauCeti.PDE.IsUniformlyEllipticAE`): for almost every $`x` and every $`\xi`,
$`\xi \cdot a(x)\xi \ge \lambda \|\xi\|^2` and $`\xi \cdot a(x)^{-1}\xi \ge \Lambda^{-1} \|\xi\|^2`,
with no symmetry. This is the ellipticity hypothesis of the divergence-form theory. This file proves
the interior regularity theorems under it, in every dimension: the De Giorgi–Nash–Moser estimates
for weak solutions, subsolutions and supersolutions of $`-\partial_i(a^{ij} \partial_j u) = 0`,
quantitative in a local norm of $`u`, Meyers' estimate for weak solutions of
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i`, quantitative in an average of
$`\|\nabla u\|^2` and a datum term in $`\|F\| / \lambda`, and De Giorgi's estimates for weak
solutions of $`-\partial_i(a^{ij} \partial_j u) = f + \partial_i F^i`. The constants depend only on
an upper bound for the ellipticity ratio $`\Lambda / \lambda`, the dimension and the normalization
of the Haar measure, and in addition on the exponent $`p` for the $`L^p` bounds, on the Sobolev
exponent $`q` (and, for the $`L^p` forms, the Sobolev constant $`S`) for the variants under a
Sobolev inequality, on $`s` for the weak Harnack inequality, on $`\varepsilon` for Meyers' estimate
and on the exponents of the data for the equation with a right-hand side.

* *Local boundedness (De Giorgi).* A weak subsolution satisfies, above every level $`k`,
  $`u \le k + D R^{-n/2} \|(u - k)^+\|_{L^2(B(x_0, R))}` on $`B(x_0, R/2)`
  ({forward}`TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral_of_isUniformlyEllipticAE`),
  and a weak solution satisfies $`|u| \le D R^{-n/2} \|u\|_{L^2(B(x_0, R))}` there
  ({forward}`TauCeti.PDE.exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral_of_isUniformlyEllipticAE`).
  For $`0 < p \le 2` the subsolution bound also holds with the $`L^p` norm,
  $`u \le k + D R^{-n/p} \|(u - k)^+\|_{L^p(B(x_0, R))}`
  ({forward}`TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_isUniformlyEllipticAE`).
* *Moser's lower bound.* A weak supersolution with $`u \ge m > 0` satisfies, for every $`p > 0`,
  $`u^{-1} \le D R^{-n/p} \|u^{-1}\|_{L^p(B(x_0, R))}` on $`B(x_0, R/2)`, with $`D` independent of
  $`m`
  ({forward}`TauCeti.PDE.exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_of_isUniformlyEllipticAE`).
  With the $`L^p` subsolution bound, this is the input to Moser's proof of the Harnack inequality.
* *Variants of these bounds.* In the namespace {name}`TauCeti.PDE.IsUniformlyEllipticAE`, these
  bounds hold in two further forms, again with constants that see $`\lambda, \Lambda` only through
  $`\operatorname{ratio}`. Under a Sobolev inequality $`\|v\|_q \le S \|\nabla v\|_2`, $`q > 2`, on
  the ball $`B(x_0, R)` only, a subsolution satisfies
  $`u \le k + D S^{1/\alpha} R^{-1/\alpha} \|(u - k)^+\|_{L^2(B(x_0, R))}` and a positive
  supersolution $`u^{-1} \le D S^{1/\alpha} R^{-1/\alpha} \|u^{-1}\|_{L^2(B(x_0, R))}`, with
  $`\alpha = 1 - 2/q` and $`D` independent of $`S`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le)}`exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le`
  and
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_inv_value_le_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le)}`exists_ae_inv_value_le_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le`);
  under such an inequality on every ball in $`\Omega` both hold with an $`L^p` norm, $`0 < p \le 2`,
  and a constant that may depend on $`S`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le)}`exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le`
  and
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le)}`exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le`).
  With the ellipticity, measurability and the weak inequality assumed only on $`B(x_0, R)`, the
  $`L^p` subsolution bound and the two-sided $`L^2` solution bound hold for a function in
  $`H^1(\Omega)`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_local_subsolution)}`exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_local_subsolution`
  and
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral_of_local_solution)}`exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral_of_local_solution`).
* *Oscillation decay (De Giorgi).* A weak solution with values in $`[m, M]` on $`B(x_0, R)` takes
  values on $`B(x_0, r)`, $`0 < r \le R`, in an interval of length $`C (r/R)^{\alpha} (M - m)`
  ({forward}`TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_of_isUniformlyEllipticAE`),
  and with no bound on $`u`, for $`0 < r \le R/2`, in one of length
  $`C (r/R)^{\alpha} R^{-n/2} \|u\|_{L^2(B(x_0, R))}` (in the namespace TauCeti.PDE,
  {forward (full := TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_isUniformlyEllipticAE)}`exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_isUniformlyEllipticAE`).
* *De Giorgi's theorem.* A weak solution $`u \in H^1(B(x_0, 2r))` has a precise representative which
  is $`\alpha`-Hölder on $`B(x_0, r)` with constant
  $`C r^{-\alpha} r^{-n/2} \|u\|_{L^2(B(x_0, 2r))}`
  ({forward}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isUniformlyEllipticAE`).
* *Moser's iteration for small powers.* A nonnegative weak supersolution satisfies, on every ball
  $`B(x_0, R) \subseteq \Omega`,
  $`\left(⨍_{B(x_0, R/2)} u^s\right)^{1/s} \le D \left(⨍_{B(x_0, R)} u^p\right)^{1/p}` for
  $`0 < p \le 2` and every $`s > 0` with $`(n - 2) s < n` (in the namespace TauCeti.PDE,
  {forward (full := TauCeti.PDE.exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_of_isUniformlyEllipticAE)}`exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_of_isUniformlyEllipticAE`).
* *Moser's weak Harnack inequality.* A nonnegative weak supersolution on
  $`\Omega \supseteq B(x_0, 2r)` satisfies $`\left(⨍_{B(x_0, r)} u^s\right)^{1/s} \le C u(x)` for
  almost every $`x \in B(x_0, r)`, for every $`s > 0` with $`(n - 2) s < n`
  ({forward}`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_of_isUniformlyEllipticAE`).
* *Moser's Harnack inequality.* A nonnegative weak solution $`u \in H^1(B(x_0, 4r))` satisfies
  $`u(y) \le C u(x)` for almost every $`x, y \in B(x_0, r)`
  ({forward}`TauCeti.PDE.exists_ae_ae_value_le_mul_value_of_isUniformlyEllipticAE`).
* *Meyers' higher integrability.* A weak solution of
  $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` satisfies
  $`⨍_{B(x_0, R/2)} \|\nabla u\|^{2+\varepsilon} \le C \left(\left(⨍_{B(x_0, R)} \|\nabla u\|^2\right)^{(2+\varepsilon)/2} + ⨍_{B(x_0, R)} (\|F\|/\lambda)^{2+\varepsilon}\right)`
  for small $`\varepsilon > 0`
  ({forward}`TauCeti.PDE.exists_setLAverage_enorm_gradient_rpow_le_divergence_of_isUniformlyEllipticAE`),
  so $`\nabla u \in L^{2+\varepsilon}_{\mathrm{loc}}` when $`F \in L^{2+\varepsilon}_{\mathrm{loc}}`
  ({forward}`TauCeti.PDE.exists_memLp_gradient_ball_divergence_of_isUniformlyEllipticAE`).

For the equation with a right-hand side, $`-\partial_i(a^{ij} \partial_j u) = f + \partial_i F^i`
with $`f \in L^r`, $`r > 1`, $`r > n/2`, and $`F \in L^q`, $`q > 2`, $`q > n`, the file also proves
local boundedness, the interior oscillation estimate on $`B(x_0, s)`, $`s \le R/2`, and De Giorgi's
Hölder estimate on every set whose closed $`R`-thickening lies in $`\Omega`, with constants
depending only on $`\Lambda / \lambda`, $`n`, $`r`, $`q` and the normalization of the Haar measure,
and with the data entering through $`\|f\|_{L^r} / \lambda` and $`\|F\|_{L^q} / \lambda` with their
Morrey gains $`2 - n/r` and $`1 - n/q`. The oscillation and Hölder exponent may be any
$`\alpha < \alpha_0` that is at most both gains, where $`\alpha_0` depends only on
$`\Lambda / \lambda`, $`n` and the normalization of the Haar measure. These are, in the namespace
TauCeti.PDE,
{forward (full := TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_memLp_add_divergence_of_isUniformlyEllipticAE)}`exists_ae_abs_value_le_mul_add_of_memLp_add_divergence_of_isUniformlyEllipticAE`,
{forward (full := TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp_add_divergence_of_isUniformlyEllipticAE)}`exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp_add_divergence_of_isUniformlyEllipticAE`
and
{forward (full := TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence_of_isUniformlyEllipticAE)}`exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence_of_isUniformlyEllipticAE`.
Either datum may be zero.

All of them reduce to the theorems for the pointwise operator-bound predicate
({name}`TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral`,
{name}`TauCeti.PDE.exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral`,
{name}`TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow`,
{name}`TauCeti.PDE.exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow`,
{name}`TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_sub`,
{name}`TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral`,
{name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative`,
{name}`TauCeti.PDE.exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv`,
{name}`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value`,
{name}`TauCeti.PDE.exists_ae_ae_value_le_mul_value` and
{name}`TauCeti.PDE.exists_setLAverage_enorm_gradient_rpow_le_divergence`, and with a right-hand side
{name}`TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_memLp_add_divergence`,
{name}`TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp_add_divergence` and
{name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence`). Dividing
$`a` by $`\lambda` does not change the weak solutions, subsolutions and supersolutions, and
normalizes the constants to $`(1, \Lambda / \lambda)`; changing $`a` on a null set gives a field
satisfying the operator bound with the same constants everywhere
({name}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq`). For Meyers'
estimate the divergence datum becomes $`F / \lambda`, which is why $`\|F\| / \lambda` appears on the
right; with a right-hand side both data are divided by $`\lambda`
({name}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence`).
The homogeneous Hölder estimate is applied with the thickening radius $`r / 2`.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali
  multipli regolari*, Mem. Accad. Sci. Torino (1957).
* J. Moser, _On Harnack's theorem for elliptic differential equations_, Comm. Pure Appl. Math.
  *14* (1961), 577–591.
* N. G. Meyers, *An $`L^p`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa *17* (1963), 189–206, Theorem 2.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorems 8.17, 8.18, 8.20, 8.22 and 8.24.
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- *Local boundedness of weak subsolutions (De Giorgi).* Fix a bound {lean}`ratio` for the
ellipticity ratio. In every dimension $`n \ge 1` there is $`D > 0`, depending only on {lean}`ratio`,
the dimension and the normalization of the additive Haar measure {lean}`mu`, such that the following
holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with
constants $`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily
symmetric, and let $`u \in H^1(\Omega)` be a weak subsolution of
$`-\partial_i(a^{ij} \partial_j u) \le 0`, that is $`a(u, v) \le 0` for every nonnegative
$`v \in H^1_0(\Omega)`. Then for every level $`k` and every ball $`B(x_0, R) \subseteq \Omega`,

$`u \le k + D R^{-n/2} (\int_{B(x_0, R)} ((u - k)^+)^2)^{1/2}` almost everywhere on $`B(x_0, R/2)`.
-/
theorem exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral_of_isUniformlyEllipticAE
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, max (W1p.value u x - k) 0 ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a u k x₀ R} h hratio ha hu hR hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound h' ha' hu' hR hball

/-- *Local boundedness of weak solutions (De Giorgi).* Fix a bound {lean}`ratio` for the ellipticity
ratio. In every dimension $`n \ge 1` there is $`D > 0`, depending only on {lean}`ratio`, the
dimension and the normalization of the additive Haar measure {lean}`mu`, such that the following
holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with
constants $`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily
symmetric, and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = 0`, that is $`a(u, v) = 0` for every $`v \in H^1_0(\Omega)`.
Then for every ball $`B(x_0, R) \subseteq \Omega`,

$`|u| \le D R^{-n/2} \|u\|_{L^2(B(x_0, R))}` almost everywhere on $`B(x_0, R/2)`. -/
theorem exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral_of_isUniformlyEllipticAE
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        |W1p.value u x| ≤ D * R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a u x₀ R} h hratio ha hu hR hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound h' ha' hu' hR hball

/-- *Local boundedness of weak subsolutions in $`L^p` (De Giorgi).* Fix a bound {lean}`ratio` for
the ellipticity ratio and an exponent $`0 < p \le 2`. In every dimension $`n \ge 1` there is
$`D > 0`, depending only on {lean}`ratio`, {lean}`p`, the dimension and the normalization of the
additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be measurable and
uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`u \in H^1(\Omega)` be a weak subsolution of $`-\partial_i(a^{ij} \partial_j u) \le 0`, that is
$`a(u, v) \le 0` for every nonnegative $`v \in H^1_0(\Omega)`. Then for every level $`k` and every
ball $`B(x_0, R) \subseteq \Omega`,

$`u \le k + D R^{-n/p} (\int_{B(x_0, R)} ((u - k)^+)^p)^{1/p}` almost everywhere on $`B(x_0, R/2)`.

At $`p = 2` this is
{name}`TauCeti.PDE.exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral_of_isUniformlyEllipticAE`.
-/
theorem exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_isUniformlyEllipticAE
    [Nonempty ι] (ratio : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in ball x₀ R, max (W1p.value u x - k) 0 ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ := exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow (mu := mu)
    (lam := 1) (Lam := ratio) hp hp2
  refine ⟨D, hD, fun {lam Lam Omega a u k x₀ R} h hratio ha hu hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound h' ha' hu' hball

/-- *Moser's lower bound from negative powers.* Fix a bound {lean}`ratio` for the ellipticity ratio
and an exponent $`p > 0`. In every dimension $`n \ge 1` there is $`D > 0`, depending only on
{lean}`ratio`, {lean}`p`, the dimension and the normalization of the additive Haar measure
{lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`u \in H^1(\Omega)` be a weak supersolution of $`-\partial_i(a^{ij} \partial_j u) \ge 0`, that is
$`a(u, v) \ge 0` for every nonnegative $`v \in H^1_0(\Omega)`, with $`u \ge m` almost everywhere for
some $`m > 0`. Then for every ball $`B(x_0, R) \subseteq \Omega`,

$`u^{-1} \le D R^{-n/p} (\int_{B(x_0, R)} u^{-p})^{1/p}` almost everywhere on $`B(x_0, R/2)`.

The constant does not depend on the positive lower bound $`m`. -/
theorem exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_of_isUniformlyEllipticAE
    [Nonempty ι] (ratio : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {m : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2)) →
      0 < m → (∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        (W1p.value u x)⁻¹ ≤ D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ := exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow (mu := mu)
    (lam := 1) (Lam := ratio) hp
  refine ⟨D, hD, fun {lam Lam Omega a u m x₀ R} h hratio ha hu hm hum hR hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound h' ha' hu' hm hum hR hball

/-- *Power-law oscillation decay (De Giorgi).* Fix a bound {lean}`ratio` for the ellipticity ratio.
In every dimension $`n \ge 1` there are $`\alpha \in (0, 1]` and $`C > 0`, depending only on
{lean}`ratio`, the dimension and the normalization of the additive Haar measure {lean}`mu`, such
that the following holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the
inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`u \in H^1(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = 0`. If
$`B(x_0, R) \subseteq \Omega` and $`u \in [m, M]` almost everywhere on $`B(x_0, R)`, then for every
radius $`0 < r \le R`, almost everywhere on $`B(x_0, r)` the function $`u` takes values in an
interval of length $`C (r / R)^{\alpha} (M - m)`. -/
theorem exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_of_isUniformlyEllipticAE [Nonempty ι]
    (ratio : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R r m M : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      0 < r → r ≤ R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ R), W1p.value u x ∈ Icc m M) →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ r),
        W1p.value u x ∈ Icc m' (m' + C * (r / R) ^ α * (M - m)) := by
  obtain ⟨α, C, hα, hα1, hC, hpow⟩ :=
    exists_ae_value_mem_Icc_add_mul_rpow_mul_sub (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a u x₀ R r m M} h hratio ha hu hr hrR hball
    hmM => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hpow h' ha' hu' hr hrR hball hmM

/-- *De Giorgi's interior oscillation estimate* (Gilbarg–Trudinger, Theorem 8.22). Fix a bound
{lean}`ratio` for the ellipticity ratio. In every dimension $`n \ge 1` there are
$`\alpha \in (0, 1]` and $`C > 0`, depending only on {lean}`ratio`, the dimension and the
normalization of the additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be
measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric,
and let $`u \in H^1(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = 0`. If
$`B(x_0, R) \subseteq \Omega` and $`0 < r \le R/2`, then almost everywhere on $`B(x_0, r)` the
function $`u` takes values in an interval of length

$`C (r / R)^{\alpha} R^{-n/2} \|u\|_{L^2(B(x_0, R))}`. -/
theorem exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_isUniformlyEllipticAE
    [Nonempty ι] (ratio : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R r : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      0 < r → r ≤ R / 2 → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ r),
        W1p.value u x ∈ Icc m' (m' + C * (r / R) ^ α * (R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu))) := by
  obtain ⟨α, C, hα, hα1, hC, hosc⟩ :=
    exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral (mu := mu) (lam := 1)
      (Lam := ratio)
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a u x₀ R r} h hratio ha hu hr hrR hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hosc h' ha' hu' hr hrR hball

/-- *De Giorgi's theorem on a ball.* Fix a bound {lean}`ratio` for the ellipticity ratio. There are
$`\alpha \in (0, 1]` and $`C > 0`, depending only on {lean}`ratio`, the dimension $`n` and the
normalization of the additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be
measurable and uniformly elliptic on $`B(x_0, 2r)` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric,
and let $`u \in H^1(B(x_0, 2r))` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = 0`, that
is $`a(u, v) = 0` for every $`v \in H^1_0(B(x_0, 2r))`. Then the precise representative of $`u` is
$`\alpha`-Hölder on $`B(x_0, r)` with constant $`C r^{-\alpha} r^{-n/2} \|u\|_{L^2(B(x_0, 2r))}`.

The precise representative agrees with $`u` almost everywhere
({name}`TauCeti.W1p.ae_eq_preciseRepresentative`). The estimate is invariant under $`u \mapsto M u`,
under $`a \mapsto t a` for $`t > 0`, and under translations and dilations of the ball. -/
theorem exists_holderOnWith_preciseRepresentative_of_isUniformlyEllipticAE (ratio : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ {lam Lam : ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {u : W1p mu ⟨ball x₀ (2 * r), isOpen_ball⟩ 2},
        IsUniformlyEllipticAE mu (ball x₀ (2 * r)) a lam Lam → Lam ≤ ratio * lam →
        AEStronglyMeasurable a (mu.restrict (ball x₀ (2 * r))) →
        (∀ v : W1p0 mu ⟨ball x₀ (2 * r), isOpen_ball⟩ 2,
          energyFormH1 a 0 0 u (v : W1p mu ⟨ball x₀ (2 * r), isOpen_ball⟩ 2) = 0) →
        HolderOnWith (C * r ^ (-(α : ℝ)) * (r ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in ball x₀ (2 * r), W1p.value u y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu (W1p.value u)) (ball x₀ r) := by
  obtain ⟨α, C, hα, hα1, hC, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨α, C * 2 ^ ((α : ℝ) + Fintype.card ι / 2), hα, hα1, by positivity, ?_⟩
  intro lam Lam x₀ r a u h hratio ha hu
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero
    (Omega := ⟨ball x₀ (2 * r), isOpen_ball⟩) hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  -- The closed `r / 2`-thickening of `B(x₀, r)` lies in `B(x₀, 2r)`.
  have hthick : cthickening (r / 2) (ball x₀ r) ⊆ ball x₀ (2 * r) :=
    (cthickening_subset_of_subset _ ball_subset_closedBall).trans
      ((cthickening_closedBall (by positivity) hr.le x₀).trans_subset
        (closedBall_subset_ball (by linarith)))
  have key := hhol (Omega := ⟨ball x₀ (2 * r), isOpen_ball⟩) (K := ball x₀ r) h' ha' hu'
    (half_pos hr) hthick
  -- Rescale the constant from the radius `r / 2` to the radius `r`.
  have hconst : ∀ S : ℝ, C * 2 ^ ((α : ℝ) + Fintype.card ι / 2) * r ^ (-(α : ℝ)) *
      (r ^ (-(Fintype.card ι : ℝ) / 2) * S) =
      C * (r / 2) ^ (-(α : ℝ)) * ((r / 2) ^ (-(Fintype.card ι : ℝ) / 2) * S) := fun S => by
    simp only [Real.div_rpow hr.le zero_le_two, Real.rpow_add two_pos, neg_div,
      Real.rpow_neg zero_le_two]
    field_simp
  rw [hconst]
  exact key

/-- *Moser's iteration for small positive powers.* Fix a bound {lean}`ratio` for the ellipticity
ratio and exponents $`0 < p \le 2` and $`s > 0` with $`(n - 2) s < n`, that is $`s < n/(n - 2)` when
$`n \ge 3` and {lean}`s` arbitrary when $`n \le 2`. In every dimension $`n \ge 1` there is $`D > 0`,
depending only on {lean}`ratio`, {lean}`p`, {lean}`s`, the dimension and the normalization of the
additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be measurable and
uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`u \in H^1(\Omega)` be a nonnegative weak supersolution of
$`-\partial_i(a^{ij} \partial_j u) \ge 0`, that is $`a(u, v) \ge 0` for every nonnegative
$`v \in H^1_0(\Omega)`. Then on every ball $`B(x_0, R) \subseteq \Omega`, $`u^s` is integrable on
$`B(x_0, R/2)` and

$`\left(⨍_{B(x_0, R/2)} u^s\right)^{1/s} \le D \left(⨍_{B(x_0, R)} u^p\right)^{1/p}`. -/
theorem exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_of_isUniformlyEllipticAE
    [Nonempty ι] (ratio : ℝ) {p s : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ (R / 2)) mu ∧
        (⨍ y in ball x₀ (R / 2), W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          D * (⨍ y in ball x₀ R, W1p.value u y ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hmoser⟩ := exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv
    (mu := mu) (lam := 1) (Lam := ratio) hp hp2 hs hsn
  refine ⟨D, hD, fun {lam Lam Omega a u x₀ R} h hratio ha hu hu0 hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hmoser h' ha' hu' hu0 hball

/-- *Moser's weak Harnack inequality.* Fix a bound {lean}`ratio` for the ellipticity ratio and an
exponent $`s > 0` with $`(n - 2) s < n`, that is $`s < n/(n - 2)` when $`n \ge 3` and {lean}`s`
arbitrary when $`n \le 2`. In every dimension $`n \ge 1` there is $`C > 0`, depending only on
{lean}`ratio`, {lean}`s`, the dimension and the normalization of the additive Haar measure
{lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`u \in H^1(\Omega)` be a nonnegative weak supersolution of
$`-\partial_i(a^{ij} \partial_j u) \ge 0`, that is $`a(u, v) \ge 0` for every nonnegative
$`v \in H^1_0(\Omega)`. Then on every ball with $`B(x_0, 2r) \subseteq \Omega`, $`u^s` is integrable
on $`B(x_0, r)` and

$`\left(⨍_{B(x_0, r)} u^s\right)^{1/s} \le C u(x)` for almost every $`x \in B(x_0, r)`. -/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_of_isUniformlyEllipticAE [Nonempty ι]
    (ratio : ℝ) {s : ℝ} (hs : 0 < s) (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ball x₀ (2 * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ r) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ r),
        (⨍ y in ball x₀ r, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤ C * W1p.value u x := by
  obtain ⟨C, hC, hweak⟩ := exists_ae_setAverage_rpow_rpow_inv_le_mul_value (mu := mu)
    (lam := 1) (Lam := ratio) hs hsn
  refine ⟨C, hC, fun {lam Lam Omega a u x₀ r} h hratio ha hu hu0 hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hweak h' ha' hu' hu0 hball

/-- *Moser's Harnack inequality on a ball.* Fix a bound {lean}`ratio` for the ellipticity ratio.
There is $`C > 0`, depending only on {lean}`ratio`, the dimension $`n` and the normalization of the
additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be measurable and
uniformly elliptic on $`B(x_0, 4r)` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric,
and let $`u \in H^1(B(x_0, 4r))` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = 0` with
$`u \ge 0` almost everywhere. Then

$`u(y) \le C u(x)` for almost every $`x, y \in B(x_0, r)`,

that is, $`\operatorname{ess\,sup}_{B(x_0, r)} u \le C \operatorname{ess\,inf}_{B(x_0, r)} u`. -/
theorem exists_ae_ae_value_le_mul_value_of_isUniformlyEllipticAE (ratio : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam Lam : ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {u : W1p mu ⟨ball x₀ (4 * r), isOpen_ball⟩ 2},
        IsUniformlyEllipticAE mu (ball x₀ (4 * r)) a lam Lam → Lam ≤ ratio * lam →
        AEStronglyMeasurable a (mu.restrict (ball x₀ (4 * r))) →
        (∀ v : W1p0 mu ⟨ball x₀ (4 * r), isOpen_ball⟩ 2,
          energyFormH1 a 0 0 u (v : W1p mu ⟨ball x₀ (4 * r), isOpen_ball⟩ 2) = 0) →
        (∀ᵐ x ∂mu.restrict (ball x₀ (4 * r)), 0 ≤ W1p.value u x) →
        ∀ᵐ x ∂mu.restrict (ball x₀ r), ∀ᵐ y ∂mu.restrict (ball x₀ r),
          W1p.value u y ≤ C * W1p.value u x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In dimension zero the space is a single point.
    refine ⟨1, one_pos, fun {lam Lam x₀ r a u} _ _ _ _ hu0 => ?_⟩
    rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.2 hr]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hu0]
      with x _
    filter_upwards with y
    rw [Subsingleton.elim y x, one_mul]
  obtain ⟨C, hC, hH⟩ := exists_ae_ae_value_le_mul_value (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨C, hC, fun {lam Lam x₀ r a u} h hratio ha hu hu0 => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero
    (Omega := ⟨ball x₀ (4 * r), isOpen_ball⟩) hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hH h' ha' hu' hu0 subset_rfl

/-- *Meyers' higher integrability estimate.* In every dimension $`n \ge 1` there is a constant $`A`,
depending only on the dimension and the normalization of the additive Haar measure {lean}`mu`, with
the following property. Fix a bound $`\operatorname{ratio}` for the ellipticity ratio and
$`0 < \varepsilon \le` {name}`meyersGain` $`(n, A(1 + \operatorname{ratio}^2))`. There is a constant
$`C`, depending only on the dimension, the normalization of {lean}`mu`, $`\operatorname{ratio}` and
$`\varepsilon`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, let
$`F \in L^2(\Omega; \mathbb{R}^n)`, and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i`, that is
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in H^1_0(\Omega)`. Then for
every ball $`B(x_0, R) \subseteq \Omega`,

$`⨍_{B(x_0, R/2)} \|\nabla u\|^{2+\varepsilon} \le C \left(\left(⨍_{B(x_0, R)} \|\nabla u\|^2\right)^{(2+\varepsilon)/2} + ⨍_{B(x_0, R)} (\|F\|/\lambda)^{2+\varepsilon}\right)`.

The averages are extended-valued. -/
theorem exists_setLAverage_enorm_gradient_rpow_le_divergence_of_isUniformlyEllipticAE
    [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ ratio ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + ratio ^ 2)) → ∃ C : ℝ≥0,
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
        {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ⨍⁻ x in ball x₀ (R / 2), ‖W1p.gradient u x‖ₑ ^ (2 + ε) ∂mu ≤
        C * ((⨍⁻ x in ball x₀ R, ‖W1p.gradient u x‖ₑ ^ (2 : ℝ) ∂mu) ^ ((2 + ε) / 2) +
          ⨍⁻ x in ball x₀ R, (‖F x‖ₑ / ENNReal.ofReal lam) ^ (2 + ε) ∂mu) := by
  obtain ⟨A, hM⟩ := exists_setLAverage_enorm_gradient_rpow_le_divergence (mu := mu)
  refine ⟨A, fun ratio ε hε hεle => ?_⟩
  obtain ⟨C, hC⟩ := hM ratio ε hε hεle
  refine ⟨C, fun {Omega a lam Lam F u x₀ R} h hratio ha hF hu hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_divergence hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  have key := hC h' (le_of_eq (mul_one ratio).symm) ha' (hF.const_smul lam⁻¹) hu' hball
  -- The datum `λ⁻¹ F` of the normalized equation has `‖λ⁻¹ F‖ / 1 = ‖F‖ / λ`.
  have hF' : ∀ x, ‖(lam⁻¹ • F) x‖ₑ / ENNReal.ofReal 1 = ‖F x‖ₑ / ENNReal.ofReal lam := fun x => by
    simp [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 h.pos.le),
      ENNReal.ofReal_inv_of_pos h.pos, div_eq_mul_inv, mul_comm]
  simpa only [hF'] using key

/-- *Meyers' theorem: higher integrability of the gradient.* In every dimension $`n \ge 1` there is
a constant $`A`, depending only on the dimension and the normalization of {lean}`mu`, with the
following property. Fix a bound $`\operatorname{ratio}` for the ellipticity ratio. Let $`a` be
measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric,
let $`F \in L^2(\Omega; \mathbb{R}^n)`, and let $`u \in H^1(\Omega)` satisfy
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in H^1_0(\Omega)`. If
$`B(x_0, R) \subseteq \Omega`, $`0 < \varepsilon \le` {name}`meyersGain`
$`(n, A(1 + \operatorname{ratio}^2))` and $`F` lies in $`L^{2+\varepsilon}(B(x_0, R))`, then
$`\nabla u` lies in $`L^{2+\varepsilon}(B(x_0, R/2))`. -/
theorem exists_memLp_gradient_ball_divergence_of_isUniformlyEllipticAE [Nonempty ι] :
    ∃ A : ℝ≥0, ∀ ratio ε : ℝ, 0 < ε →
      ε ≤ meyersGain (finrank ℝ (EuclideanSpace ℝ ι)) (A * (1 + ratio ^ 2)) →
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {lam Lam : ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
        {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → MemLp F 2 (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      MemLp F (ENNReal.ofReal (2 + ε)) (mu.restrict (ball x₀ R)) →
      MemLp (W1p.gradient u) (ENNReal.ofReal (2 + ε)) (mu.restrict (ball x₀ (R / 2))) := by
  obtain ⟨A, hM⟩ := exists_memLp_gradient_ball_divergence (mu := mu)
  refine ⟨A, fun ratio ε hε hεle => ?_⟩
  intro Omega a lam Lam F u x₀ R h hratio ha hF hu hball hFp
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_divergence hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hM ratio ε hε hεle h' (le_of_eq (mul_one ratio).symm) ha' (hF.const_smul lam⁻¹) hu' hball
    (hFp.const_smul lam⁻¹)

/-! ### A right-hand side $`f + \partial_i F^i` -/

/-- *Local boundedness with a right-hand side under inverse-coercive ellipticity.* Let $`n \ge 1` be
the dimension, let $`r > 1` with $`r > n/2`, let $`q > 2` with $`q > n`, and fix a bound
{lean}`ratio` for the ellipticity ratio. There is $`D > 0`, depending only on {lean}`ratio`, $`n`,
{lean}`r`, {lean}`q` and the normalization of {lean}`mu`, such that the following holds. Let $`a` be
measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric,
and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = f + \partial_i F^i` with $`f \in L^r(B(x_0, R))` and
$`F \in L^q(B(x_0, R); \mathbb{R}^n)`. If $`B(x_0, R) \subseteq \Omega`, then almost everywhere on
$`B(x_0, R/2)`

$`|u| \le D \left(R^{-n/2} \|u\|_{L^2(B(x_0, R))} + \left(R^{2 - n/r} \|f\|_{L^r(B(x_0, R))} + R^{1 - n/q} \|F\|_{L^q(B(x_0, R))}\right) / \lambda\right)`.
-/
theorem exists_ae_abs_value_le_mul_add_of_memLp_add_divergence_of_isUniformlyEllipticAE
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  obtain ⟨D, hD, hbound⟩ := exists_ae_abs_value_le_mul_add_of_memLp_add_divergence (mu := mu)
    (lam := 1) (Lam := ratio) hr hrn hq hqn
  refine ⟨D, hD, fun {lam Lam Omega a f F u x₀ R} h hratio ha hf hF hu hR hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  refine (hbound h' ha' (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hR hball).mono
    fun x hx => hx.trans_eq ?_
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-- *De Giorgi's theorem with a right-hand side under inverse-coercive ellipticity.* Let $`n \ge 1`
be the dimension and fix a bound {lean}`ratio` for the ellipticity ratio. There is an exponent
$`\alpha_0 \in (0, 1]`, depending only on {lean}`ratio`, $`n` and the normalization of the additive
Haar measure {lean}`mu`, with the following property. Let $`r > 1` with $`r > n/2`, let $`q > 2`
with $`q > n`, and let $`0 < \alpha < \alpha_0` with $`\alpha \le 2 - n/r` and
$`\alpha \le 1 - n/q`. There is $`C > 0`, depending only on these quantities, such that the
following holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive
sense with constants $`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not
necessarily symmetric, let $`f \in L^r(\Omega)` and $`F \in L^q(\Omega; \mathbb{R}^n)`, and let
$`u \in H^1(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f + \partial_i F^i`,
that is $`a(u, v) = \int_\Omega f v - \int_\Omega \langle F, \nabla v \rangle` for every
$`v \in H^1_0(\Omega)`. If the closed $`R`-thickening of a set $`K` lies in $`\Omega`, then the
precise representative of $`u` is Hölder continuous on $`K` with exponent $`\alpha` and constant

$`C R^{-\alpha} \left(R^{-n/2} \|u\|_{L^2(\Omega)} + \left(R^{2 - n/r} \|f\|_{L^r(\Omega)} + R^{1 - n/q} \|F\|_{L^q(\Omega)}\right) / \lambda\right)`.

The precise representative agrees with $`u` almost everywhere on $`\Omega`
({name}`TauCeti.W1p.ae_eq_preciseRepresentative`). The estimate is invariant under $`a \mapsto t a`
together with $`(f, F) \mapsto t (f, F)` for $`t > 0`. -/
theorem exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence_of_isUniformlyEllipticAE
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence (mu := mu) (lam := 1)
      (Lam := ratio)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam Omega a f F u K R} h hratio ha hf hF hu hR hRK => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  have key := hhol h' ha' (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hR hRK
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))


/-- *De Giorgi's interior oscillation estimate with a right-hand side under inverse-coercive
ellipticity.* Let $`n \ge 1` be the dimension and fix a bound {lean}`ratio` for the ellipticity
ratio. There is an exponent $`\alpha_0 \in (0, 1]`, depending only on {lean}`ratio`, $`n` and the
normalization of the additive Haar measure {lean}`mu`, with the following property. Let $`r > 1`
with $`r > n/2`, let $`q > 2` with $`q > n`, and let $`0 < \alpha < \alpha_0` with
$`\alpha \le 2 - n/r` and $`\alpha \le 1 - n/q`. There is $`C > 0`, depending only on these
quantities, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`u \in H^1(\Omega)` be a weak solution of $`-\partial_i(a^{ij} \partial_j u) = f + \partial_i F^i`
with $`f \in L^r(B(x_0, R))` and $`F \in L^q(B(x_0, R); \mathbb{R}^n)`. If
$`B(x_0, R) \subseteq \Omega` and $`0 < s \le R/2`, then almost everywhere on $`B(x_0, s)` the
function $`u` takes values in an interval of length

$`C (s / R)^{\alpha} (R^{-n/2} \|u\|_{L^2(B(x_0, R))} +`
$`(R^{2 - n/r} \|f\|_{L^r(B(x_0, R))} + R^{1 - n/q} \|F\|_{L^q(B(x_0, R))}) / \lambda)`.

The estimate is invariant under $`a \mapsto t a` together with $`(f, F) \mapsto t (f, F)` for
$`t > 0`. -/
theorem
    exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp_add_divergence_of_isUniformlyEllipticAE
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ}, 0 < α → α < α₀ →
    α ≤ 2 - (Fintype.card ι : ℝ) / r → α ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R s : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam → AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < s → s ≤ R / 2 → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ s), W1p.value u x ∈ Icc m' (m' + C * (s / R) ^ α *
        (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam)) := by
  obtain ⟨α₀, hα₀, hα₀1, hosc⟩ :=
    exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp_add_divergence (mu := mu) (lam := 1)
      (Lam := ratio)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hosc⟩ := hosc hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam Omega a f F u x₀ R s} h hratio ha hf hF hu hs hsR hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  obtain ⟨m', hm'⟩ :=
    hosc h' ha' (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hs hsR hball
  refine ⟨m', hm'.mono fun x hx => ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at hx
  exact ⟨hx.1, hx.2.trans_eq (by ring)⟩

namespace IsUniformlyEllipticAE

/-! ### Local boundedness under a Sobolev inequality, and on a single ball

The bounds above assume the coefficient hypotheses and the weak inequality on all of $`\Omega` and
derive the Sobolev inequality on balls from the dimension. The forms below either take a Sobolev
inequality $`\|v\|_q \le S \|\nabla v\|_2`, $`q > 2`, on balls as a hypothesis, or ask for the
coefficient hypotheses and the weak inequality only on the ball $`B(x_0, R)` itself. Under the
Sobolev inequality the constants depend on $`q`; the $`L^2` forms carry the factor $`S^{1/\alpha}`
explicitly, so their constants are independent of $`S`, while the constants of the $`L^p` forms may
depend on $`S`. -/

/-- *Local boundedness of weak subsolutions under a Sobolev inequality (De Giorgi).* Fix a bound
{lean}`ratio` for the ellipticity ratio and an exponent $`q > 2`, and let $`\alpha = 1 - 2/q`. There
is $`D > 0`, depending only on {lean}`ratio`, {lean}`q` and the additive Haar measure {lean}`mu` on
$`\mathbb{R}^n`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`u \in H^1(\Omega)` be a weak subsolution of $`-\partial_i(a^{ij} \partial_j u) \le 0`, that is
$`a(u, v) \le 0` for every nonnegative $`v \in H^1_0(\Omega)`. If $`B(x_0, R) \subseteq \Omega` and
$`\|v\|_q \le S \|\nabla v\|_2` for every $`v \in W^{1,2}_0(B(x_0, R))`, then for every level $`k`,

$`u \le k + D S^{1/\alpha} R^{-1/\alpha} (\int_{B(x_0, R)} ((u - k)^+)^2)^{1/2}` almost everywhere
on $`B(x_0, R/2)`.

The constant depends neither on $`S` nor on $`\lambda`. -/
theorem
    exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le
    (ratio : ℝ) {q : ℝ≥0∞} (hq : 2 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {S : ℝ≥0} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ v ∈ w1p0Submodule mu ⟨ball x₀ R, isOpen_ball⟩ 2,
        eLpNorm (W1p.value v) q (mu.restrict (ball x₀ R)) ≤ S * ‖W1p.gradient v‖ₑ) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * (S : ℝ) ^ (1 - 2 / q.toReal)⁻¹ * R ^ (-(1 - 2 / q.toReal)⁻¹) *
          √(∫ x in ball x₀ R, max (W1p.value u x - k) 0 ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le
      (mu := mu) (lam := 1) (Lam := ratio) hq
  refine ⟨D, hD, fun {lam Lam S Omega a u k x₀ R} h hratio ha hu hball hS => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound h' ha' hu' hball hS

/-- *Local boundedness of weak subsolutions in $`L^p` under a Sobolev inequality (De Giorgi).* Fix a
bound {lean}`ratio` for the ellipticity ratio, an exponent $`q > 2`, a constant {lean}`S` and
$`0 < p \le 2`, and let $`\alpha = 1 - 2/q`. There is $`D > 0`, depending only on {lean}`ratio`,
{lean}`q`, {lean}`S`, {lean}`p` and the additive Haar measure {lean}`mu` on $`\mathbb{R}^n`, such
that the following holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the
inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, suppose that
$`\|v\|_q \le S \|\nabla v\|_2` for every $`v \in W^{1,2}_0(B)` and every ball
$`B \subseteq \Omega`, and let $`u \in H^1(\Omega)` be a weak subsolution of
$`-\partial_i(a^{ij} \partial_j u) \le 0`. Then for every level $`k` and every ball
$`B(x_0, R) \subseteq \Omega`,

$`u \le k + D R^{-2/(\alpha p)} (\int_{B(x_0, R)} ((u - k)^+)^p)^{1/p}` almost everywhere on
$`B(x_0, R/2)`. -/
theorem exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le
    (ratio : ℝ) {q : ℝ≥0∞} (hq : 2 < q) (S : ℝ≥0) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ y s, ball y s ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∀ v ∈ w1p0Submodule mu ⟨ball y s, isOpen_ball⟩ 2,
          eLpNorm (W1p.value v) q (mu.restrict (ball y s)) ≤ S * ‖W1p.gradient v‖ₑ) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * R ^ (-(2 * (1 - 2 / q.toReal)⁻¹ / p)) *
          (∫ x in ball x₀ R, max (W1p.value u x - k) 0 ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le
      (mu := mu) (lam := 1) (Lam := ratio) hq S hp hp2
  refine ⟨D, hD, fun {lam Lam Omega a u k x₀ R} h hratio ha hS hu hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound h' ha' hS hu' hball

/-- *The lower bound for positive supersolutions under a Sobolev inequality.* Fix a bound
{lean}`ratio` for the ellipticity ratio and an exponent $`q > 2`, and let $`\alpha = 1 - 2/q`. There
is $`D > 0`, depending only on {lean}`ratio`, {lean}`q` and the additive Haar measure {lean}`mu` on
$`\mathbb{R}^n`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`u \in H^1(\Omega)` be a weak supersolution of $`-\partial_i(a^{ij} \partial_j u) \ge 0`, that is
$`a(u, v) \ge 0` for every nonnegative $`v \in H^1_0(\Omega)`, with $`u \ge m > 0` almost everywhere
on $`\Omega`. If $`B(x_0, R) \subseteq \Omega` and $`\|v\|_q \le S \|\nabla v\|_2` for every
$`v \in W^{1,2}_0(B(x_0, R))`, then

$`u^{-1} \le D S^{1/\alpha} R^{-1/\alpha} (\int_{B(x_0, R)} u^{-2})^{1/2}` almost everywhere on
$`B(x_0, R/2)`.

The constant depends neither on $`m`, nor on $`S`, nor on $`\lambda`. -/
theorem exists_ae_inv_value_le_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le
    (ratio : ℝ) {q : ℝ≥0∞} (hq : 2 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {S : ℝ≥0} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {m : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2)) →
      0 < m → (∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ v ∈ w1p0Submodule mu ⟨ball x₀ R, isOpen_ball⟩ 2,
        eLpNorm (W1p.value v) q (mu.restrict (ball x₀ R)) ≤ S * ‖W1p.gradient v‖ₑ) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        (W1p.value u x)⁻¹ ≤ D * (S : ℝ) ^ (1 - 2 / q.toReal)⁻¹ * R ^ (-(1 - 2 / q.toReal)⁻¹) *
          √(∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_inv_value_le_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le
      (mu := mu) (lam := 1) (Lam := ratio) hq
  refine ⟨D, hD, fun {lam Lam S Omega a u m x₀ R} h hratio ha hu hm hum hball hS => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound h' ha' hu' hm hum hball hS

/-- *Lower bound from negative powers under a Sobolev inequality.* Fix a bound {lean}`ratio` for the
ellipticity ratio, an exponent $`q > 2`, a constant {lean}`S` and $`0 < p \le 2`, and let
$`\alpha = 1 - 2/q`. There is $`D > 0`, depending only on {lean}`ratio`, {lean}`q`, {lean}`S`,
{lean}`p` and the additive Haar measure {lean}`mu` on $`\mathbb{R}^n`, such that the following
holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with
constants $`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily
symmetric, suppose that $`\|v\|_q \le S \|\nabla v\|_2` for every $`v \in W^{1,2}_0(B)` and every
ball $`B \subseteq \Omega`, and let $`u \in H^1(\Omega)` be a weak supersolution of
$`-\partial_i(a^{ij} \partial_j u) \ge 0` with $`u \ge m > 0` almost everywhere on $`\Omega`. Then
for every ball $`B(x_0, R) \subseteq \Omega`,

$`u^{-1} \le D R^{-2/(\alpha p)} (\int_{B(x_0, R)} u^{-p})^{1/p}` almost everywhere on
$`B(x_0, R/2)`.

The constant does not depend on $`m`. -/
theorem exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le
    (ratio : ℝ) {q : ℝ≥0∞} (hq : 2 < q) (S : ℝ≥0) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {m : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ y s, ball y s ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∀ v ∈ w1p0Submodule mu ⟨ball y s, isOpen_ball⟩ 2,
          eLpNorm (W1p.value v) q (mu.restrict (ball y s)) ≤ S * ‖W1p.gradient v‖ₑ) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2)) →
      0 < m → (∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        (W1p.value u x)⁻¹ ≤ D * R ^ (-(2 * (1 - 2 / q.toReal)⁻¹ / p)) *
          (∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_of_forall_eLpNorm_le
      (mu := mu) (lam := 1) (Lam := ratio) hq S hp hp2
  refine ⟨D, hD, fun {lam Lam Omega a u m x₀ R} h hratio ha hS hu hm hum hR hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound h' ha' hS hu' hm hum hR hball

/-- *Local boundedness in $`L^p` with hypotheses only on the ball (De Giorgi).* Fix a bound
{lean}`ratio` for the ellipticity ratio and $`0 < p \le 2`. In every dimension $`n \ge 1` there is
$`D > 0`, depending only on {lean}`ratio`, {lean}`p`, the dimension and the normalization of the
additive Haar measure {lean}`mu`, such that the following holds. Let $`u \in H^1(\Omega)` and
$`B(x_0, R) \subseteq \Omega`, let $`a` be measurable and uniformly elliptic on $`B(x_0, R)` in the
inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric, and suppose that the
restriction of $`u` to $`B(x_0, R)` is a weak subsolution of
$`-\partial_i(a^{ij} \partial_j u) \le 0` there. Nothing is assumed outside the ball. Then for every
level $`k`,

$`u \le k + D R^{-n/p} (\int_{B(x_0, R)} ((u - k)^+)^p)^{1/p}` almost everywhere on $`B(x_0, R/2)`.
-/
theorem exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_local_subsolution
    [Nonempty ι] (ratio : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ}
      (hball : ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι))),
      let U : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
      let uU : W1p mu U 2 := W1p.restrictL hball u
      IsUniformlyEllipticAE mu (ball x₀ R) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu U 2,
        (∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) →
          energyFormH1 a 0 0 uU (v : W1p mu U 2) ≤ 0) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in ball x₀ R, max (W1p.value u x - k) 0 ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_local_subsolution
      (mu := mu) (lam := 1) (Lam := ratio) hp hp2
  refine ⟨D, hD, ?_⟩
  intro lam Lam Omega a u k x₀ R hball U uU h hratio ha hu
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos (Omega := U)
    hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound hball h' ha' hu'

/-- *The two-sided local bound with hypotheses only on the ball (De Giorgi).* Fix a bound
{lean}`ratio` for the ellipticity ratio. In every dimension $`n \ge 1` there is $`D > 0`, depending
only on {lean}`ratio`, the dimension and the normalization of the additive Haar measure {lean}`mu`,
such that the following holds. Let $`u \in H^1(\Omega)` and $`B(x_0, R) \subseteq \Omega`, let $`a`
be measurable and uniformly elliptic on $`B(x_0, R)` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \operatorname{ratio} \cdot \lambda`, not necessarily symmetric,
and suppose that the restriction of $`u` to $`B(x_0, R)` is a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = 0` there. Nothing is assumed outside the ball. Then

$`|u| \le D R^{-n/2} \|u\|_{L^2(B(x_0, R))}` almost everywhere on $`B(x_0, R/2)`. -/
theorem exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral_of_local_solution
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ}
      (hball : ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι))),
      let U : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
      let uU : W1p mu U 2 := W1p.restrictL hball u
      IsUniformlyEllipticAE mu (ball x₀ R) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu U 2, energyFormH1 a 0 0 uU (v : W1p mu U 2) = 0) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        |W1p.value u x| ≤ D * R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral_of_local_solution
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, ?_⟩
  intro lam Lam Omega a u x₀ R hball U uU h hratio ha hu
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero (Omega := U)
    hratio ha hu
  rw [smul_zero, smul_zero] at hu'
  exact hbound hball h' ha' hu'

end IsUniformlyEllipticAE

end TauCeti.PDE
