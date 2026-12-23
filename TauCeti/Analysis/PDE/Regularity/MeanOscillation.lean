/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
public import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Mean oscillation of the gradient for divergence-form equations

Let $`u \in H^1(\Omega)` be a weak solution of the divergence-form equation

$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in an open set
$`\Omega \subseteq \mathbb{R}^{n+1}`,

that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`, with a bounded measurable coefficient matrix $`a` that need be
neither continuous nor symmetric. This file proves Krylov's estimate for the mean oscillation of
$`\nabla u` on concentric balls $`B_{\rho} \subseteq B_r \subseteq \Omega`. Fix any constant matrix
$`A`, uniformly elliptic with constants $`0 < \lambda \le \Lambda`, and write
$`\theta(x) = \|a(x) - A\|` for the deviation of the coefficients from $`A`, measured in the
operator norm of the attached bilinear forms {name}`TauCeti.PDE.matrixBilinearForm`, and
$`\psi(t) = \int_{B_t} \|\nabla u - (\nabla u)_{B_t}\|^2`. Then for $`0 < \rho \le r` and every
constant vector $`c`

$`\psi(\rho) \le 4 D (\rho / r)^{n + 3} \psi(r) + (2 (4 D + 2) / \lambda^2) \left(\int_{B_r} \theta^2 \|\nabla u\|^2 + \int_{B_r} \|G - c\|^2\right)`

with $`D = 2^{3n + 13} (n + 2)^2 (\Lambda / \lambda)^{(n + 3) / 2}`
({forward (full := TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_norm_matrixBilinearForm_sub_le)}`setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_norm_matrixBilinearForm_sub_le`).
If $`\theta \le K` on $`B_r` and $`\nabla u \in L^{2q}(B_r)` for a pair of Hölder conjugate
exponents $`q, q'`, Hölder's inequality turns the coefficient term into the mean deviation
$`⨍_{B_r} \theta`, and dividing by the volumes gives the scale-invariant form

$`⨍_{B_\rho} \|\nabla u - (\nabla u)_{B_\rho}\|^2 \le 4 D (\rho / r)^2 ⨍_{B_r} \|\nabla u - (\nabla u)_{B_r}\|^2`
$`\quad + (2 (4 D + 2) / \lambda^2) (r / \rho)^{n + 1} \left(⨍_{B_r} \|G - c\|^2 + E\right)`

with
$`E = \left(K^{2q' - 1} ⨍_{B_r} \theta\right)^{1/q'} \left(⨍_{B_r} \|\nabla u\|^{2q}\right)^{1/q}`
({forward (full := TauCeti.PDE.setAverage_ball_norm_gradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le)}`setAverage_ball_norm_gradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le`;
both theorems are in the TauCeti.PDE namespace). The coefficients enter only through
$`⨍_{B_r} \theta`, which for $`A` the average of $`a` over $`B_r` is a mean oscillation of $`a`. So
when $`a` has small mean oscillation the gradient oscillates on $`B_{\rho}` like that of a solution
of a constant-coefficient equation, up to the data $`G` and a small multiple of a higher average of
$`\|\nabla u\|`. Combined with the Fefferman–Stein inequality for the sharp maximal function and the
Hardy–Littlewood maximal inequality, this is the estimate behind the $`W^{1,p}` theory of
divergence-form equations whose coefficients have vanishing mean oscillation.

## The argument

On $`B_r` let $`w` solve the frozen problem $`-\partial_i(A^{ij} \partial_j w) = 0` with the
boundary values of $`u`. The mean oscillation of $`\nabla w` decays from $`B_r` to $`B_{\rho}` with
exponent $`n + 3`, and this transfers to $`u` up to the energy distance
$`\int_{B_r} \|\nabla u - \nabla w\|^2`
({name}`TauCeti.PDE.setIntegral_norm_gradient_sub_setAverage_sq_le_add_of_frozen`). Since $`u`
solves the frozen equation with the field $`G - c + (A - a) \nabla u`, that distance is at most
$`(2 / \lambda^2) \left(\int_{B_r} \theta^2 \|\nabla u\|^2 + \int_{B_r} \|G - c\|^2\right)`
({name}`TauCeti.PDE.UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le`). For the averaged
form, Hölder's inequality with exponents $`q'` and $`q` bounds $`\int \theta^2 \|\nabla u\|^2` by
$`\left(\int \theta^{2q'}\right)^{1/q'} \left(\int \|\nabla u\|^{2q}\right)^{1/q}`, and
$`\theta^{2q'} \le K^{2q' - 1} \theta` because $`0 \le \theta \le K`
({name}`TauCeti.integral_sq_mul_norm_sq_le_of_ae_le`).

## References

* N. V. Krylov, _Parabolic and elliptic equations with VMO coefficients_, Comm. Partial
  Differential Equations *32* (2007), 453–475 (mean oscillation estimates for divergence-form
  equations with coefficients of vanishing mean oscillation).
* N. V. Krylov, _Lectures on Elliptic and Parabolic Equations in Sobolev Spaces_, AMS, 2008.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Section 5.3 (comparison with the frozen problem).
-/

public section

open InnerProductSpace MeasureTheory Metric TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {x₀ c : EuclideanSpace ℝ (Fin (n + 1))} {ρ r lam Lam K : ℝ}

/-- *Krylov's mean oscillation estimate for the gradient.* Let $`u \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly on an open set
$`\Omega \subseteq \mathbb{R}^{n+1}`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`, let $`\operatorname{ball}(x_0, r) \subseteq \Omega`, and let
{lean}`A` be a constant matrix, uniformly elliptic with constants $`0 < \lambda \le \Lambda`.
Suppose that {lean}`a` is measurable on $`B_r = \operatorname{ball}(x_0, r)` and that the deviation
$`\theta(x) = \|a(x) - A\|`, in the operator norm of the attached bilinear forms, is bounded there.
Then for $`0 < \rho \le r` and every constant vector {lean}`c` with $`G - c \in L^2(B_r)`, the
square mean oscillation $`\psi(t) = \int_{B_t} \|\nabla u - (\nabla u)_{B_t}\|^2` satisfies

$`\psi(\rho) \le 4 D (\rho / r)^{n + 3} \psi(r) + (2 (4 D + 2) / \lambda^2) \left(\int_{B_r} \theta^2 \|\nabla u\|^2 + \int_{B_r} \|G - c\|^2\right)`,

with $`D = 2^{3n + 13} (n + 2)^2 (\Lambda / \lambda)^{(n + 3) / 2}`. For $`a = A` this is
{name}`TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_forall_energyFormH1_eq`,
up to the factor $`2`. -/
theorem setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_norm_matrixBilinearForm_sub_le
    (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ r)))
    (haK : ∀ x ∈ ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    {u : W1p volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (hball : ball x₀ r ⊆ Omega) (hGc : MemLp (fun x => G x - c) 2 (volume.restrict (ball x₀ r)))
    (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ y in ball x₀ ρ, W1p.gradient u y‖ ^ 2 ≤
      4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ (n + 3) *
          (∫ x in ball x₀ r, ‖W1p.gradient u x - ⨍ y in ball x₀ r, W1p.gradient u y‖ ^ 2) +
        2 * (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
          ((∫ x in ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ^ 2 *
              ‖W1p.gradient u x‖ ^ 2) +
            ∫ x in ball x₀ r, ‖G x - c‖ ^ 2) := by
  have hr : 0 < r := hρ.trans_le hρr
  have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
  have hB : (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) ≤ Omega := hball
  -- The replacement `w` of `u` on `B_r` for the frozen operator.
  obtain ⟨w, huw, hw0⟩ := hA.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero
    (Omega := ⟨ball x₀ r, isOpen_ball⟩) aestronglyMeasurable_const subset_rfl (W1p.restrictL hB u)
  have hAu : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 :=
    fun ξ => (le_abs_self _).trans
      (abs_toQuadraticForm'_le_of_abs_dotProduct_mulVec_le (hA.upper_bound hx₀) ξ)
  -- The mean oscillation of `∇u` decays up to the energy distance from `w`, and that distance is
  -- controlled by the coefficient deviation and the data.
  have hdec := setIntegral_norm_gradient_sub_setAverage_sq_le_add_of_frozen (u := u) hA.pos
    (hA.lower_bound hx₀) hAu hw0 hball hρ hρr
  have hcomp := UniformlyEllipticOn.setIntegral_norm_gradient_sub_sq_le
    (Omega := Omega) (B := ⟨ball x₀ r, isOpen_ball⟩) hA hB ha haK hu hGc huw hw0
  simp only [Opens.coe_mk] at hcomp
  have hD : (2 : ℝ) ^ (3 * (n + 1) + 10) * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 *
      √(Lam / lam) ^ (n + 1 + 2) = 2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3) := by
    push_cast
    ring
  rw [hD] at hdec
  refine hdec.trans (le_of_le_of_eq (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hcomp (by positivity))) ?_)
  ring

/-- *Krylov's mean oscillation estimate for the gradient, averaged form.* Let $`u \in H^1(\Omega)`
solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly on an open set
$`\Omega \subseteq \mathbb{R}^{n+1}`, let $`\operatorname{ball}(x_0, r) \subseteq \Omega`, and let
{lean}`A` be a constant matrix, uniformly elliptic with constants $`0 < \lambda \le \Lambda`.
Suppose that {lean}`a` is measurable on $`B_r = \operatorname{ball}(x_0, r)` with
$`\theta(x) = \|a(x) - A\| \le K` there, in the operator norm of the attached bilinear forms, and
that $`\nabla u \in L^{2q}(B_r)` for a pair of Hölder conjugate exponents $`q, q'`. Then for
$`0 < \rho \le r` and every constant vector {lean}`c` with $`G - c \in L^2(B_r)`

$`⨍_{B_\rho} \|\nabla u - (\nabla u)_{B_\rho}\|^2 \le 4 D (\rho / r)^2 ⨍_{B_r} \|\nabla u - (\nabla u)_{B_r}\|^2`
$`\quad + (2 (4 D + 2) / \lambda^2) (r / \rho)^{n + 1} \left(⨍_{B_r} \|G - c\|^2 + E\right)`

with
$`E = \left(K^{2q' - 1} ⨍_{B_r} \theta\right)^{1/q'} \left(⨍_{B_r} \|\nabla u\|^{2q}\right)^{1/q}`
and $`D = 2^{3n + 13} (n + 2)^2 (\Lambda / \lambda)^{(n + 3) / 2}`. Every average is invariant under
dilations, and the coefficients enter only through the mean deviation $`⨍_{B_r} \theta`. -/
theorem setAverage_ball_norm_gradient_sub_setAverage_sq_le_of_norm_matrixBilinearForm_sub_le
    (hA : UniformlyEllipticOn (ball x₀ r) (fun _ => A) lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ r)))
    (haK : ∀ x ∈ ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ K)
    {u : W1p volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (hball : ball x₀ r ⊆ Omega) (hGc : MemLp (fun x => G x - c) 2 (volume.restrict (ball x₀ r)))
    {q q' : ℝ} (hq : q.HolderConjugate q')
    (hgq : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (ENNReal.ofReal (2 * q)) (volume.restrict (ball x₀ r)))
    (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ⨍ x in ball x₀ ρ, ‖W1p.gradient u x - ⨍ y in ball x₀ ρ, W1p.gradient u y‖ ^ 2 ≤
      4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) * (ρ / r) ^ 2 *
          (⨍ x in ball x₀ r, ‖W1p.gradient u x - ⨍ y in ball x₀ r, W1p.gradient u y‖ ^ 2) +
        2 * (4 * (2 ^ (3 * n + 13) * (n + 2) ^ 2 * √(Lam / lam) ^ (n + 3)) + 2) / lam ^ 2 *
          (r / ρ) ^ (n + 1) *
          ((⨍ x in ball x₀ r, ‖G x - c‖ ^ 2) +
            (K ^ (2 * q' - 1) *
                ⨍ x in ball x₀ r, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) ^ q'⁻¹ *
              (⨍ x in ball x₀ r, ‖W1p.gradient u x‖ ^ (2 * q)) ^ q⁻¹) := by
  have hr : 0 < r := hρ.trans_le hρr
  set θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖
  have hθm : AEStronglyMeasurable θ (volume.restrict (ball x₀ r)) :=
    aestronglyMeasurable_norm_matrixBilinearForm_sub ha A
  have hθ : ∀ᵐ x ∂volume.restrict (ball x₀ r), 0 ≤ θ x ∧ θ x ≤ K :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx =>
      ⟨norm_nonneg (matrixBilinearForm (a x) - matrixBilinearForm A), haK x hx⟩
  have key :=
    setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_norm_matrixBilinearForm_sub_le
      hA ha haK hu hball hGc hρ hρr
  rw [← one_mul (∫ x in ball x₀ r, θ x ^ 2 * ‖W1p.gradient u x‖ ^ 2)] at key
  -- Pass to averages, using `|B_ρ| = (ρ / r)^(n + 1) |B_r|` and Hölder's inequality with
  -- exponents `q'` and `q` for the coefficient term `∫ θ² ‖∇u‖²` of the frozen comparison.
  have hV : 0 < volume.real (ball x₀ r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne
  have hVρ : volume.real (ball x₀ ρ) = (ρ / r) ^ (n + 1) * volume.real (ball x₀ r) := by
    simp only [Measure.addHaar_real_ball_of_pos _ _ hρ, Measure.addHaar_real_ball_of_pos _ _ hr,
      finrank_euclideanSpace_fin, div_pow]
    field_simp
  refine (setAverage_le_of_setIntegral_le_add_sq_mul_norm_sq hV (div_pos hρ hr) hVρ
    (by have := hA.pos; positivity) zero_le_one hq hθm hθ hgq key).trans_eq ?_
  rw [inv_div]
  ring

end PDE

end TauCeti
