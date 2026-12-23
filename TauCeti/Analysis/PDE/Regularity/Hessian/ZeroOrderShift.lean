/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift.Agmon
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.VanishingMeanOscillation
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{2,p}` estimate with a zero-order shift, for VMO coefficients

Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`0 < \lambda \le \Lambda`, neither symmetric nor continuous in general, whose operators $`a(x)`
have vanishing mean oscillation. This file proves the $`W^{2,p}` estimate with a zero-order shift,
on the whole space and on a half-space.

* *The whole space.* For $`1 < p < \infty` there is $`\lambda_0 > 0` such that for every
  $`\mu \ge \lambda_0` every $`u \in W^{2,p}(\mathbb{R}^{n+1})` satisfies

  $`\mu \|u\|_{L^p} + \sqrt{\mu} \|\nabla u\|_{L^p} + \|D^2u\|_{L^p} \le C \|\sum_{ij} a_{ij} \partial_i\partial_j u - \mu u\|_{L^p}`,

  with $`C` depending only on $`n`, $`p`, $`\lambda` and $`\Lambda`, and $`\lambda_0` depending on
  $`a` through the radius below which its mean oscillation is small
  ({forward}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`).
  The estimate without the shift,
  {name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`, keeps $`\|u\|`
  on the right side; here it is absorbed, so the shifted operator is injective on
  $`W^{2,p}(\mathbb{R}^{n+1})` for $`\mu \ge \lambda_0`
  ({forward}`TauCeti.PDE.exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO`). This is
  the a priori estimate of Krylov's whole-space theorem.
* *A half-space.* For $`1 < p < \infty` the same estimate holds, with norms on $`H`, for every
  $`u \in W^{2,p}(H)` vanishing on the boundary of a half-space
  $`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, with $`\lambda_0` independent of $`H`
  ({forward (full := TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt)}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`),
  and the shifted operator is injective there
  ({forward}`TauCeti.PDE.exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO_of_inner_lt`).
  The estimate without the shift is
  {name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt`, whose range $`1 < p`
  this inherits. Odd reflection reduces the half-space case to the whole space for the Laplacian,
  but for variable coefficients it changes the sign of the mixed entries $`a_{1j}` below the
  hyperplane, so the reflected coefficient need not have vanishing mean oscillation. So the argument
  is repeated on the half-space.

The threshold $`\lambda_0` depends on $`a` only through $`\lambda`, $`\Lambda` and its VMO modulus
$`\eta_a`: there are $`K` and $`\delta > 0`, depending only on $`n`, $`p`, $`\lambda` and
$`\Lambda`, such that $`\lambda_0 = K r_0^{-2}` serves for every radius $`r_0 > 0` with
$`\eta_a(16 r_0) \le \delta`. This is stated for operators whose coefficients are only locally
integrable, uniformly elliptic and of small VMO modulus at the one scale $`16 r_0`, on the whole
space (in the TauCeti.PDE namespace,
{forward (full := TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le)}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`)
and on a half-space
({forward}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt`);
the statements for coefficients of vanishing mean oscillation follow by choosing such a radius.

On the whole space, bounded lower-order terms raise the threshold and double the constant, which
stays independent of $`B` and $`G`: with measurable $`b`, $`c` and $`r_0 \|b\|_{\infty} \le B`,
$`r_0^2 \|c\|_{\infty} \le G`, the estimate holds with constant $`2 C` for
$`\sum_{ij} a_{ij} \partial_i\partial_j u + \langle b, \nabla u \rangle + c u - \mu u` and every
$`\mu \ge K r_0^{-2}`, where $`K` depends moreover on $`B` and $`G` (in the TauCeti.PDE namespace,
{forward (full := TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le)}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le`).
Above the threshold, $`C \|b\|_{\infty} \le \sqrt{\mu} / 4` and $`C \|c\|_{\infty} \le \mu / 4`, so
the terms $`\|b\|_{\infty} \|\nabla u\|` and $`\|c\|_{\infty} \|u\|` are absorbed by the left side.

Solvability of the shifted equation is not treated here.

## The argument

The estimate for the zero-order term,
$`\mu \|u\| \le 4 C \|\sum_{ij} a_{ij} \partial_i\partial_j u - \mu u\|` for $`\mu \ge \lambda_0`,
is Agmon's device of an extra variable: for $`C^2` functions $`\varphi` with compact support, the
coefficient $`\tilde{a}(y) = \operatorname{diag}(1, a(x))` on
$`\mathbb{R}^{n+2} = \mathbb{R} \times \mathbb{R}^{n+1}` and the tensor
$`v(t, x) = \varphi(x) \eta(t)` with an oscillating cutoff $`\eta` give
$`\mu \|\varphi\| \le 4 C \|g\|` for
$`g = \sum_{ij} a_{ij} \partial_i\partial_j \varphi - \mu \varphi`, on the whole space and, for
$`\varphi` odd with respect to the reflection in $`\partial H`, on a half-space $`H`; density
extends it to $`W^{2,p}`. That part is in
{module}`TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift.Agmon`
({name}`TauCeti.PDE.exists_mul_norm_value_le_of_vmoModulus_le` and
{name}`TauCeti.PDE.exists_mul_norm_value_le_of_vmoModulus_le_of_inner_lt`), with the density steps
in {module}`TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift.Density`.

* *Higher derivatives.* The estimate without shift for
  $`\sum_{ij} a_{ij} \partial_i\partial_j u = f + \mu u` bounds $`\|D^2u\|` once
  $`\mu \ge r_0^{-2}`, and the interpolation inequality with step $`1 / \sqrt{\mu}` bounds
  $`\sqrt{\mu} \|\nabla u\|`; on a half-space this is
  {name}`TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt`.

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475, Theorem 2.6 and its use of Agmon's idea.
* S. Agmon, *On the eigenfunctions and on the eigenvalues of general elliptic boundary value
  problems*, Comm. Pure Appl. Math. *15* (1962), 119–147 (the extra variable).
-/
public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open EuclideanSpace Matrix

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The estimate on the whole space -/

variable {n : ℕ}

/-- *The threshold of the shifted estimate.* If $`r_0 > 0` and $`\mu \ge \max K 1 \cdot r_0^{-2}`,
then $`\mu \ge K r_0^{-2}`, $`\mu \ge r_0^{-2}` and $`\mu > 0`. -/
private theorem mul_inv_sq_le_of_max_one_mul_inv_sq_le {K r₀ μ : ℝ} (hr₀ : 0 < r₀)
    (hμ : max K 1 * (r₀ ^ 2)⁻¹ ≤ μ) : K * (r₀ ^ 2)⁻¹ ≤ μ ∧ (r₀ ^ 2)⁻¹ ≤ μ ∧ 0 < μ := by
  have hρ : 0 < (r₀ ^ 2)⁻¹ := by positivity
  have hμ1 : (r₀ ^ 2)⁻¹ ≤ μ := (le_mul_of_one_le_left hρ.le (le_max_right _ _)).trans hμ
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le).trans hμ, hμ1, hρ.trans_le hμ1⟩

/-- *The arithmetic of the shifted estimate.* Suppose the zero-order bound
$`\mu \|v\| \le 4 C_1 \|f\|`, the Hessian bound $`D \le C_2 (\|f + \mu v\| + \rho \|v\|)` given by
the estimate without shift with $`\rho \le \mu`, and the interpolation inequality
$`G \le \varepsilon D + (K / \varepsilon) \|v\|` with the step $`\varepsilon = 1 / \sqrt{\mu}`. Then
$`\mu \|v\| + \sqrt{\mu} G + D \le (4 C_1 + 2 C_2 (1 + 8 C_1) + 4 K C_1) \|f\|`. -/
private theorem mul_norm_add_sqrt_mul_add_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f v : E} {μ ρ K G D : ℝ} {C₁ C₂ : ℝ≥0} (hμ : 0 < μ) (hρ : ρ ≤ μ)
    (hK : 0 ≤ K) (hU : μ * ‖v‖ ≤ 4 * C₁ * ‖f‖) (hD : D ≤ C₂ * (‖f + μ • v‖ + ρ * ‖v‖))
    (hG : G ≤ (√μ)⁻¹ * D + K / (√μ)⁻¹ * ‖v‖) :
    μ * ‖v‖ + √μ * G + D ≤ (4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 4 * K * C₁) * ‖f‖ := by
  -- The Hessian, by `‖f + μ v‖ ≤ ‖f‖ + μ ‖v‖`, `ρ ≤ μ` and the zero-order bound.
  have hD' : D ≤ C₂ * (1 + 8 * C₁) * ‖f‖ := by
    have hfU : ‖f + μ • v‖ ≤ ‖f‖ + μ * ‖v‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg hμ.le]
    have hr : ρ * ‖v‖ ≤ μ * ‖v‖ := mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    calc D ≤ C₂ * (‖f + μ • v‖ + ρ * ‖v‖) := hD
      _ ≤ C₂ * (‖f‖ + μ * ‖v‖ + μ * ‖v‖) := by gcongr
      _ ≤ C₂ * (‖f‖ + 4 * C₁ * ‖f‖ + 4 * C₁ * ‖f‖) := by gcongr
      _ = C₂ * (1 + 8 * C₁) * ‖f‖ := by ring
  -- The gradient: multiply the interpolation inequality by `√μ`.
  have hG' : √μ * G ≤ D + K * (μ * ‖v‖) := by
    calc √μ * G ≤ √μ * ((√μ)⁻¹ * D + K / (√μ)⁻¹ * ‖v‖) := by gcongr
      _ = D + K * (√μ * √μ * ‖v‖) := by field_simp
      _ = _ := by rw [Real.mul_self_sqrt hμ.le]
  have hU' := mul_le_mul_of_nonneg_left hU hK
  calc μ * ‖v‖ + √μ * G + D ≤ μ * ‖v‖ + (D + K * (μ * ‖v‖)) + D := by gcongr
    _ ≤ 4 * C₁ * ‖f‖ + (C₂ * (1 + 8 * C₁) * ‖f‖ + K * (4 * C₁ * ‖f‖)) +
        C₂ * (1 + 8 * C₁) * ‖f‖ := by gcongr
    _ = _ := by ring

/-- A function $`u \in W^{2,p}(\Omega)` with $`\mu \|u\| + \sqrt{\mu} \|\nabla u\| + \|D^2u\| \le 0`
for some $`\mu > 0` is zero. -/
private theorem eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω p 2} {μ : ℝ} (hμ : 0 < μ)
    (h : μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.iteratedGradient 1 u‖ ≤ 0) : u = 0 := by
  have hv : ‖Wkp.value 2 u‖ = 0 := by
    have := mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg (Wkp.iteratedGradient 0
      (Wkp.lowerOrder 1 u)))
    nlinarith [norm_nonneg (Wkp.value 2 u), norm_nonneg (Wkp.iteratedGradient 1 u)]
  exact Wkp.ext 2 (by rw [norm_eq_zero.1 hv, ← Wkp.valueL_apply, map_zero])

/-- *Krylov's whole-space $`W^{2,p}` estimate with a zero-order shift, explicit in the VMO modulus.*
Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are constants $`C`, $`K > 0` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following
property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor continuous
in general, whose operators $`a(x)` are locally integrable and uniformly elliptic with constants
$`\lambda, \Lambda`, and let $`r_0 > 0` be a radius at which the VMO modulus satisfies
$`\eta_a(16 r_0) \le \delta`. Then for every $`\mu \ge K r_0^{-2}`, every
$`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{ij} a_{ij} \partial_i\partial_j u - \mu u = f \in L^p` almost everywhere satisfies

$`\mu \|u\|_{L^p} + \sqrt{\mu} \|\nabla u\|_{L^p} + \|D^2u\|_{L^p} \le C \|f\|_{L^p}`.

So the threshold $`\lambda_0 = K r_0^{-2}` depends on $`a` only through $`\lambda`, $`\Lambda` and
its VMO modulus. -/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K, δ₁, -, hδ₁, hC₁⟩ :=
    exists_mul_norm_value_le_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨C₂, δ₂, hδ₂, hC₂⟩ :=
    exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 4 * ((n + 1 : ℕ) : ℝ≥0) ^ 2 * C₁, max K 1,
    min δ₁ δ₂, lt_max_of_lt_right one_pos, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ u f heq => ?_⟩
  obtain ⟨hμK, hμ1, hμ0⟩ := mul_inv_sq_le_of_max_one_mul_inv_sq_le hr₀ hμ
  have heq' : ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = (f + μ • Wkp.value 2 u) x := by
    filter_upwards [heq, (Lp.coeFn_add f (μ • Wkp.value 2 u)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top, (Lp.coeFn_smul μ (Wkp.value 2 u)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top] with x hx h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← hx]
    ring
  have hG := Wkp.norm_iteratedGradient_lowerOrder_le hp_top u (inv_pos.2 (Real.sqrt_pos.2 hμ0))
  rw [finrank_euclideanSpace_fin] at hG
  refine (mul_norm_add_sqrt_mul_add_le hμ0 hμ1 (sq_nonneg _)
    (hC₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ hμK u f heq)
    (hC₂ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) u _ heq')
    hG).trans_eq ?_
  push_cast
  ring

/-- *Krylov's whole-space $`W^{2,p}` estimate with a zero-order shift and lower-order terms,
explicit in the VMO modulus.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are
constants $`C` and $`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`,
and for all bounds $`B, G \ge 0` a constant $`K > 0`, depending moreover on $`B` and $`G`, with the
following property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, neither symmetric nor
continuous in general, whose operators $`a(x)` are locally integrable and uniformly elliptic with
constants $`\lambda, \Lambda`, let $`r_0 > 0` be a radius at which the VMO modulus satisfies
$`\eta_a(16 r_0) \le \delta`, and let $`b`, $`c` be measurable with $`r_0 \|b\| \le B` and
$`r_0^2 |c| \le G` almost everywhere. Then for every $`\mu \ge K r_0^{-2}`, every
$`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{ij} a_{ij} \partial_i\partial_j u + \langle b, \nabla u \rangle + c u - \mu u = f \in L^p`
almost everywhere satisfies

$`\mu \|u\|_{L^p} + \sqrt{\mu} \|\nabla u\|_{L^p} + \|D^2u\|_{L^p} \le C \|f\|_{L^p}`.

So the lower-order terms raise the threshold $`\lambda_0 = K r_0^{-2}`, while the constant $`C`
depends only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, not on $`B` or $`G`: it is twice
the constant of the estimate without lower-order terms. The coefficients enter only through
$`\lambda`, $`\Lambda`, the VMO modulus of $`a` and the dimensionless bounds $`r_0 \|b\|_{\infty}`
and $`r_0^2 \|c\|_{\infty}`. The theorem generalises, in the TauCeti.PDE namespace,
{name}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`:
with $`b = 0` and $`c = 0` it recovers that estimate up to a factor $`2` in the constant. -/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_add_inner_add_mul_sub_mul_eq_of_vmoModulus_le
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ B G : ℝ≥0, ∃ K : ℝ, 0 < K ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
        AEStronglyMeasurable b volume → (∀ᵐ x, r₀ * ‖b x‖ ≤ B) →
        AEStronglyMeasurable c volume → (∀ᵐ x, r₀ ^ 2 * |c x| ≤ G) →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
          ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x -
            μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K₁, δ, hK₁, hδ, hC₁⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam
  refine ⟨2 * C₁, δ, hδ, fun B G => ⟨max K₁ (max ((4 * C₁ * B) ^ 2) (4 * C₁ * G)),
    lt_max_of_lt_left hK₁, fun {a b c r₀} hloc hell hr₀ hη hb hbB hc hcG μ hμ u f heq => ?_⟩⟩
  have hr₀2 : 0 < r₀ ^ 2 := by positivity
  have hρ : 0 < (r₀ ^ 2)⁻¹ := inv_pos.2 hr₀2
  have hμK : ∀ {K : ℝ}, K ≤ max K₁ (max ((4 * C₁ * B) ^ 2) (4 * C₁ * G)) →
      K * (r₀ ^ 2)⁻¹ ≤ μ := fun hK => (mul_le_mul_of_nonneg_right hK hρ.le).trans hμ
  have hμ0 : 0 ≤ μ := (mul_pos hK₁ hρ).le.trans (hμK (le_max_left _ _))
  -- Move the lower-order terms to the right side, with `‖b‖ ≤ r₀⁻¹ B` and `|c| ≤ r₀⁻² G`.
  obtain ⟨g, hg, hgf⟩ := Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq
    (P := fun x => ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x)
    hb.restrict (ae_restrict_of_ae (hbB.mono fun _ hx => (le_inv_mul_iff₀ hr₀).2 hx)) hc.restrict
    (ae_restrict_of_ae (hcG.mono fun _ hx => (Real.norm_eq_abs _).trans_le
      ((le_inv_mul_iff₀ hr₀2).2 hx))) _ (Wkp.value 2 u) f
    (ae_restrict_of_ae (by filter_upwards [heq] with x hx; rw [← hx]; ring))
  have hS := hC₁ hloc hell hr₀ hη μ (hμK (le_max_left _ _)) u g
    (hg.filter_mono Measure.ae_le_ae_restrict_coe_opens_top)
  set D := ‖Wkp.iteratedGradient 1 u‖
  set U := ‖Wkp.value 2 u‖
  set V := ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
  -- Above the threshold, `C₁ ‖b‖ ≤ √μ / 4` and `C₁ |c| ≤ μ / 4`.
  have hbμ : (C₁ : ℝ) * (r₀⁻¹ * B) ≤ √μ / 4 := by
    have h : 4 * C₁ * B * r₀⁻¹ ≤ √μ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * C₁ * B * r₀⁻¹)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, inv_pow]
      exact hμK ((le_max_left _ _).trans (le_max_right _ _))
    linarith
  have hcμ : (C₁ : ℝ) * ((r₀ ^ 2)⁻¹ * G) ≤ μ / 4 := by
    have h := hμK ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hSf : μ * U + √μ * V + D ≤ C₁ * ‖f‖ + √μ / 4 * V + μ / 4 * U :=
    calc μ * U + √μ * V + D ≤ C₁ * ‖g‖ := hS
      _ ≤ C₁ * (‖f‖ + r₀⁻¹ * B * V + (r₀ ^ 2)⁻¹ * G * U) := by gcongr
      _ = C₁ * ‖f‖ + (C₁ * (r₀⁻¹ * B)) * V + (C₁ * ((r₀ ^ 2)⁻¹ * G)) * U := by ring
      _ ≤ _ := by gcongr
  -- The last two terms are at most half of the left side, which absorbs them.
  have hD : 0 ≤ D := norm_nonneg _
  have hV : 0 ≤ √μ * V := by positivity
  have hU : 0 ≤ μ * U := by positivity
  push_cast
  linarith

/-- *Krylov's whole-space $`W^{2,p}` estimate with a zero-order shift, for coefficients of vanishing
mean oscillation.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There is a constant $`C`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is
$`\lambda_0 > 0` such that for every $`\mu \ge \lambda_0`, every $`u \in W^{2,p}(\mathbb{R}^{n+1})`
with $`\sum_{ij} a_{ij} \partial_i\partial_j u - \mu u = f \in L^p` almost everywhere satisfies

$`\mu \|u\|_{L^p} + \sqrt{\mu} \|\nabla u\|_{L^p} + \|D^2u\|_{L^p} \le C \|f\|_{L^p}`.

The threshold $`\lambda_0` depends on $`a` through the radius below which its mean oscillation is
small; the estimate in terms of the VMO modulus is, in the TauCeti.PDE namespace,
{name}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`.
Unlike {name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_sum_mul_inner_eq_of_memVMO`, the right
side does not contain $`\|u\|`; in particular
$`u \mapsto \sum_{ij} a_{ij} \partial_i\partial_j u - \mu u` is injective on $`W^{2,p}` for
$`\mu \ge \lambda_0`. -/
theorem exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- *Uniqueness for the shifted equation.* For $`1 < p < \infty` and a uniformly elliptic
coefficient field {lean}`a` of vanishing mean oscillation on $`\mathbb{R}^{n+1}`, there is
$`\lambda_0 > 0` such that for $`\mu \ge \lambda_0` the only $`u \in W^{2,p}(\mathbb{R}^{n+1})` with
$`\sum_{ij} a_{ij} \partial_i\partial_j u - \mu u = 0` almost everywhere is $`u = 0`. -/
theorem exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = 0) → u = 0 := by
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO (n := n)
      hp hp_top lam Lam
  obtain ⟨lam₀, hlam₀, hest⟩ := hC hvmo hell
  refine ⟨lam₀, hlam₀, fun μ hμ u hu => ?_⟩
  have h := hest μ hμ u 0 (by
    filter_upwards [hu, (Lp.coeFn_zero ℝ p _).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
      with x hx h0
    rw [hx, h0, Pi.zero_apply])
  rw [norm_zero, mul_zero] at h
  exact eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero (hlam₀.trans_le hμ) h

/-- *The $`W^{2,p}` estimate on a half-space with a zero-order shift, explicit in the VMO modulus.*
Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There are constants $`C`, $`K > 0` and
$`\delta > 0`, depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following
property. Let $`a` be a coefficient matrix on $`\mathbb{R}^{n+1}` whose operators $`a(x)` are
locally integrable and uniformly elliptic with constants $`\lambda, \Lambda`, and let $`r_0 > 0` be
a radius at which the VMO modulus satisfies $`\eta_a(16 r_0) \le \delta`. Then for every
$`\mu \ge K r_0^{-2}`, every half-space $`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with
$`\nu \ne 0`, and every $`u \in W^{2,p}(H)` vanishing on the boundary hyperplane, in the sense that
its first-order part lies in $`W^{1,p}_0(H)`, with
$`\sum_{ij} a_{ij} \partial_i\partial_j u - \mu u = f \in L^p(H)` almost everywhere on $`H`,

$`\mu \|u\|_{L^p(H)} + \sqrt{\mu} \|\nabla u\|_{L^p(H)} + \|D^2u\|_{L^p(H)} \le C \|f\|_{L^p(H)}`.

This is the half-space counterpart of the whole-space estimate (in the TauCeti.PDE namespace)
{name}`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`.
-/
theorem exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, K, δ₁, -, hδ₁, hC₁⟩ :=
    exists_mul_norm_value_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  obtain ⟨C₂, δ₂, hδ₂, hC₂⟩ :=
    exists_norm_iteratedGradient_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top lam Lam
  refine ⟨4 * C₁ + 2 * C₂ * (1 + 8 * C₁) + 16 * ((n + 1 : ℕ) : ℝ≥0) ^ 2 * C₁, max K 1,
    min δ₁ δ₂, lt_max_of_lt_right one_pos, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ H ν c₀ hν hH u hu f heq => ?_⟩
  obtain ⟨hμK, hμ1, hμ0⟩ := mul_inv_sq_le_of_max_one_mul_inv_sq_le hr₀ hμ
  have heq' : ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = (f + μ • Wkp.value 2 u) x := by
    filter_upwards [heq, Lp.coeFn_add f (μ • Wkp.value 2 u), Lp.coeFn_smul μ (Wkp.value 2 u)]
      with x hx h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← hx]
    ring
  have hG := Wkp.norm_iteratedGradient_lowerOrder_le_of_inner_lt hp_top hν hH hu
    (inv_pos.2 (Real.sqrt_pos.2 hμ0))
  rw [finrank_euclideanSpace_fin] at hG
  refine (mul_norm_add_sqrt_mul_add_le hμ0 hμ1 (by positivity)
    (hC₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ hμK hν hH
      u hu f heq)
    (hC₂ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) hν hH u hu _
      heq') hG).trans_eq ?_
  push_cast
  ring

/-- *The $`W^{2,p}` estimate on a half-space with a zero-order shift, for coefficients of vanishing
mean oscillation.* Let $`1 < p < \infty` and $`0 < \lambda \le \Lambda`. There is a constant $`C`,
depending only on {lean}`n`, {lean}`p`, $`\lambda` and $`\Lambda`, with the following property. Let
$`a` be a coefficient matrix on $`\mathbb{R}^{n+1}`, uniformly elliptic with constants
$`\lambda, \Lambda`, whose operators $`a(x)` have vanishing mean oscillation. Then there is
$`\lambda_0 > 0` such that for every $`\mu \ge \lambda_0`, every half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0`, and every $`u \in W^{2,p}(H)`
vanishing on the boundary hyperplane, in the sense that its first-order part lies in
$`W^{1,p}_0(H)`, with $`\sum_{ij} a_{ij} \partial_i\partial_j u - \mu u = f \in L^p(H)` almost
everywhere on $`H`,

$`\mu \|u\|_{L^p(H)} + \sqrt{\mu} \|\nabla u\|_{L^p(H)} + \|D^2u\|_{L^p(H)} \le C \|f\|_{L^p(H)}`.

The threshold $`\lambda_0` depends on $`a` through the radius below which its mean oscillation is
small, and not on $`H`. Unlike
{name}`TauCeti.PDE.exists_norm_iteratedGradient_le_of_memVMO_of_inner_lt`, the right side does not
contain $`\|u\|`. This is the half-space counterpart of the whole-space estimate
{name}`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`.
-/
theorem
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
    (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ C : ℝ≥0, ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
      UniformlyEllipticOn univ a lam Lam →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_vmoModulus_le_of_inner_lt (n := n) hp hp_top
      lam Lam
  refine ⟨C, fun {a} hvmo hell => ?_⟩
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, hC hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- *Uniqueness for the shifted equation on a half-space.* For $`1 < p < \infty` and a uniformly
elliptic coefficient field {lean}`a` of vanishing mean oscillation on $`\mathbb{R}^{n+1}`, there is
$`\lambda_0 > 0` such that for $`\mu \ge \lambda_0` and every half-space
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}`, $`\nu \ne 0`, the only $`u \in W^{2,p}(H)` vanishing
on $`\partial H` with $`\sum_{ij} a_{ij} \partial_i\partial_j u - \mu u = 0` almost everywhere on
$`H` is $`u = 0`. -/
theorem exists_forall_eq_zero_of_sum_mul_inner_sub_mul_eq_zero_of_memVMO_of_inner_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = 0) → u = 0 := by
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
      (n := n) hp hp_top lam Lam
  obtain ⟨lam₀, hlam₀, hest⟩ := hC hvmo hell
  refine ⟨lam₀, hlam₀, fun μ hμ H ν c₀ hν hH u hu hu0 => ?_⟩
  have h := hest μ hμ hν hH u hu 0 (by
    filter_upwards [hu0, Lp.coeFn_zero ℝ p (volume.restrict (H : Set (EuclideanSpace ℝ
      (Fin (n + 1)))))] with x hx h0
    rw [hx, h0, Pi.zero_apply])
  rw [norm_zero, mul_zero] at h
  exact eq_zero_of_mul_norm_add_sqrt_mul_norm_add_norm_le_zero (hlam₀.trans_le hμ) h

end PDE

end TauCeti
