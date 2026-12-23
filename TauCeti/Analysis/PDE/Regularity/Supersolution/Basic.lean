/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Sobolev.W1p.Truncation
import scripts.DocRoles

set_option doc.verso true

/-!
# Convex functions of supersolutions and the lower bound for positive supersolutions

Let $`a` be measurable and uniformly elliptic on $`\Omega \subseteq \mathbb{R}^n` with constants
$`0 < \lambda \le \Lambda`, and let $`u \in H^1(\Omega)` be a weak supersolution of the
divergence-form equation

$`-\partial_i(a^{ij} \partial_j u) \ge 0` in $`\Omega`,

meaning $`a(u, v) \ge 0` for every nonnegative $`v \in H^1_0(\Omega)`. If $`u \ge m` almost
everywhere and $`F` is convex and nonincreasing on $`[m, \infty)`, then $`F(u)` is a weak
*sub*solution: $`a(F(u), v) \le 0` for every nonnegative $`v \in H^1_0(\Omega)`. The weak gradient
of $`F(u)` is $`F'(u) \nabla u`, and the formal computation is

$`a(F(u), v) = \int F'(u) \langle a \nabla u, \nabla v \rangle = -a(u, -F'(u) v) - \int F''(u) v \langle a \nabla u, \nabla u \rangle \le 0`,

using $`-F'(u) v \ge 0` as a test function for the supersolution $`u`, and $`F'' \ge 0`. This is
only formal because $`-F'(u) v` need not lie in $`H^1_0(\Omega)` for a general $`v`; the proof
carries it out for $`v` a test function and extends the inequality by density (see the
implementation notes).

The main application is to the reciprocal $`t \mapsto 1/t` of a supersolution bounded below by a
positive constant. The reciprocal itself is not $`C^2` and does not vanish at $`0`, so it is
approached by the functions $`t \mapsto t / (t^2 + c^2)`: these are convex and nonincreasing on
$`[2c, \infty)`, so each $`u / (u^2 + c^2)` is a subsolution once $`2c \le m`, and De Giorgi's local
boundedness theorem for subsolutions bounds them from above, uniformly in $`c`. Letting $`c \to 0`
bounds $`u^{-1}`. More generally, a local $`L^p` upper bound for subsolutions transfers to a bound
for $`u^{-1}` in terms of its $`L^p` norm, for every $`p > 0`, without dependence on the lower bound
$`m`. This supplies the negative-power estimates in Moser's weak Harnack argument.

Under a Sobolev inequality $`\|v\|_q \le S \|\nabla v\|_2`, with $`\alpha = 1 - 2/q > 0`, the $`L^2`
form is

$`u^{-1} \le D S^{1/\alpha} R^{-1/\alpha} \|u^{-1}\|_{L^2(B(x_0, R))}` on $`B(x_0, R/2)`.

The scale-invariant estimates from negative powers are in
{module -checked}`TauCeti.Analysis.PDE.Regularity.Supersolution.Lp`.

## Main declarations

* {forward}`TauCeti.PDE.UniformlyEllipticOn.energyFormH1_contDiffComp_nonpos`: a convex
  nonincreasing function of a supersolution is a subsolution.
* {forward}`TauCeti.PDE.exists_ae_inv_value_le_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le`:
  the lower bound $`u^{-1} \le D S^{1/\alpha} R^{-1/\alpha} \|u^{-1}\|_{L^2(B(x_0, R))}` for
  positive supersolutions, under a Sobolev inequality $`\|v\|_q \le S \|\nabla v\|_2` on
  $`W^{1,2}_0(B(x_0, R))` with $`q > 2` and $`\alpha = 1 - 2/q`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.ae_inv_value_le_mul_setIntegral_rpow`: transfer of a
  local subsolution upper bound to a reciprocal supersolution bound at every positive exponent.

## Implementation notes

The test function $`-F'(u) v` is a product of two Sobolev functions, which need not lie in
$`H^1_0(\Omega)` for a general $`v`. It is first formed for a test function
$`\varphi \in C_c^{\infty}(\Omega)` as the positive part of $`-\varphi F'(u)`, and the inequality
$`a(F(u), \varphi^+) \le 0` obtained for it passes to every $`v \in H^1_0(\Omega)` in the form
$`a(F(u), v^+) \le 0`, by density of the test functions and continuity of $`v \mapsto v^+` on
$`H^1(\Omega)`.

The reciprocal is approached through the smooth functions $`t \mapsto t / (t^2 + c^2)`, which vanish
at $`0`, have bounded first and second derivatives, are convex and decreasing on
$`[\sqrt{3} c, \infty)`, and increase to $`1/t` as $`c \to 0`.

## References

* J. Moser, _On Harnack's theorem for elliptic differential equations_, Comm. Pure Appl. Math.
  14 (1961).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Chapter 8.
* Q. Han, F. Lin, _Elliptic Partial Differential Equations_, Chapter 4.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

/-! ### Convex nonincreasing functions of supersolutions -/

/-- The pointwise form of $`a(F(u), \varphi^+) \le -a(u, (-\varphi F'(u))^+)`. At a point where
$`\varphi = z`, $`F'(u) = d_1 \le 0`, $`F''(u) = d_2 \ge 0`, $`\nabla u = g` and
$`\nabla\varphi = q`, the gradient of $`\varphi^+` is {lean}`q` or $`0`, and that of
$`(-\varphi F'(u))^+` is $`-z d_2 g - d_1 q` or $`0`, according to the sign of $`\varphi`,
respectively of $`-\varphi F'(u)`. -/
private theorem matrixBilinearForm_ite_smul_le {A : Matrix ι ι ℝ}
    (hA : ∀ ξ, 0 ≤ matrixBilinearForm A ξ ξ) {z d₁ d₂ : ℝ} (hd₁ : d₁ ≤ 0) (hd₂ : 0 ≤ d₂)
    (g q : EuclideanSpace ℝ ι) :
    matrixBilinearForm A (if 0 < z then q else 0) (d₁ • g) ≤
      -matrixBilinearForm A (if 0 < -(z * d₁) then -(z * d₂) • g - d₁ • q else 0) g := by
  by_cases hz : 0 < z
  · by_cases hT : 0 < -(z * d₁)
    · rw [ite_eq_left hz, ite_eq_left hT]
      simp only [map_smul, map_sub, _root_.sub_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hz.le hd₂) (hA g)]
    · have hd : d₁ = 0 := by nlinarith
      rw [ite_eq_left hz, ite_eq_right hT, hd]
      simp
  · have hT : ¬ 0 < -(z * d₁) := by nlinarith
    rw [ite_eq_right hz, ite_eq_right hT]
    simp

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- The test function $`T = (-\varphi F'(u))^+` of the supersolution inequality is a nonnegative
element of $`H^1_0(\Omega)`, and its weak gradient is
$`-\varphi F''(u) \nabla u - F'(u) \nabla\varphi` where $`-\varphi F'(u) > 0` and $`0` elsewhere. -/
private theorem exists_nonneg_mem_w1p0Submodule_gradient_posPart_neg_smul_deriv
    (u : W1p mu Omega 2) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {M' : ℝ≥0}
    (hM' : ∀ t, ‖deriv (deriv F) t‖₊ ≤ M') (φ : 𝓓(Omega, ℝ)) :
    ∃ T : W1p mu Omega 2, T ∈ w1p0Submodule mu Omega 2 ∧
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value T x) ∧
      ∀ᵐ x ∂mu.restrict Omega, W1p.gradient T x =
        if 0 < -(φ x * deriv F (W1p.value u x)) then
          -(φ x * deriv (deriv F) (W1p.value u x)) • W1p.gradient u x -
            deriv F (W1p.value u x) • ∇ (φ : EuclideanSpace ℝ ι → ℝ) x else 0 := by
  have hp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  -- `T₀ = -φ F'(u)`, with weak gradient `-φ F''(u) ∇u - F'(u) ∇φ`.
  have hdF : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.1 hF).2.2
  set T₀ := -W1p.testFunctionSMulComp hp φ hdF hM' u
  have hvalT₀ : ∀ᵐ x ∂mu.restrict Omega, W1p.value T₀ x = -(φ x * deriv F (W1p.value u x)) := by
    filter_upwards [W1p.value_neg_ae (W1p.testFunctionSMulComp hp φ hdF hM' u),
      W1p.value_testFunctionSMulComp_ae hp φ hdF hM' u] with x h₁ h₂
    rw [h₁, Pi.neg_apply, h₂]
  have hgradT₀ : ∀ᵐ x ∂mu.restrict Omega, W1p.gradient T₀ x =
      -(φ x * deriv (deriv F) (W1p.value u x)) • W1p.gradient u x -
        deriv F (W1p.value u x) • ∇ (φ : EuclideanSpace ℝ ι → ℝ) x := by
    filter_upwards [W1p.gradient_neg_ae (W1p.testFunctionSMulComp hp φ hdF hM' u),
      W1p.gradient_testFunctionSMulComp_ae hp φ hdF hM' u] with x h₁ h₂
    rw [h₁, Pi.neg_apply, h₂, neg_smul]
    abel
  refine ⟨W1p.posPart hp T₀, W1p.posPart_mem_w1p0Submodule hp
      ((w1p0Submodule mu Omega 2).toSubmodule.neg_mem
        (W1p.testFunctionSMulComp_mem_w1p0Submodule hp φ hdF hM' u)), ?_, ?_⟩
  · exact W1p.value_posPart_nonneg_ae hp T₀
  · filter_upwards [W1p.gradient_posPart_ae hp T₀, hvalT₀, hgradT₀] with x hgT hT₀ hgT₀
    rw [hgT, indicator_apply]
    simp only [mem_ofPred_eq, hT₀, hgT₀]

/-- The test-function case of
{forward}`TauCeti.PDE.UniformlyEllipticOn.energyFormH1_contDiffComp_nonpos`:
$`a(F(u), \varphi^+) \le 0` for every $`\varphi \in C_c^{\infty}(\Omega)`. The supersolution
inequality is tested against $`T = (-\varphi F'(u))^+`, and the energy densities of
$`a(F(u), \varphi^+)` and $`-a(u, T)` are compared pointwise. -/
private theorem energyFormH1_contDiffComp_posPart_ofTestFunction_nonpos
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {M M' : ℝ≥0} (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (hM' : ∀ t, ‖deriv (deriv F) t‖₊ ≤ M') (hF0 : F 0 = 0) {m : ℝ}
    (hum : ∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x)
    (hF' : ∀ t, m ≤ t → deriv F t ≤ 0) (hF'' : ∀ t, m ≤ t → 0 ≤ deriv (deriv F) t)
    (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 (W1p.contDiffComp ENNReal.ofNat_ne_top (hF.of_le one_le_two) hM hF0 u)
      (W1p.posPart ENNReal.ofNat_ne_top (W1p.ofTestFunctionₗ mu Omega 2 φ)) ≤ 0 := by
  have hp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  set w := W1p.contDiffComp hp (hF.of_le one_le_two) hM hF0 u
  set P := W1p.posPart hp (W1p.ofTestFunctionₗ mu Omega 2 φ)
  obtain ⟨T, hTmem, hTnonneg, hgradT⟩ :=
    exists_nonneg_mem_w1p0Submodule_gradient_posPart_neg_smul_deriv u hF hM' φ
  have hsup := hu ⟨T, hTmem⟩ hTnonneg
  simp only at hsup
  -- Compare the energy densities pointwise.
  have hmem : ∀ᵐ x ∂mu.restrict Omega, x ∈ (Omega : Set (EuclideanSpace ℝ ι)) :=
    ae_restrict_mem Omega.isOpen.measurableSet
  have hE (v₁ v₂ : W1p mu Omega 2) := h.integrable_energyIntegrand_jetField (b := 0) (c := 0)
    (beta := 0) (gamma := 0) ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => by simp) (fun _ _ => by simp) v₁ v₂
  rw [energyFormH1_def] at hsup ⊢
  refine (integral_mono_ae (hE w P) (hE u T).neg ?_).trans
    (by simp only [Pi.neg_apply, integral_neg]; linarith)
  filter_upwards [hmem, hum, W1p.gradient_contDiffComp_ae hp (hF.of_le one_le_two) hM hF0 u,
    W1p.gradient_posPart_ae hp (W1p.ofTestFunctionₗ mu Omega 2 φ),
    hgradT, testFunctionLp_apply_ae (mu := mu) 2 φ,
    gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx hux hgw hgP hT hφx hgφx
  have key := matrixBilinearForm_ite_smul_le (A := a x)
    (fun ξ => by rw [matrixBilinearForm_self]; exact h.quadraticForm_nonneg hx ξ)
    (z := φ x) (hF' _ hux) (hF'' _ hux) (W1p.gradient u x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
  have hP : W1p.gradient P x = if 0 < φ x then ∇ (φ : EuclideanSpace ℝ ι → ℝ) x else 0 := by
    rw [hgP, indicator_apply]
    simp only [mem_ofPred_eq, W1p.value_ofTestFunctionₗ, hφx, W1p.gradient_ofTestFunctionₗ, hgφx]
  simp only [energyIntegrand_apply, jetField_apply, Pi.zero_apply, Pi.neg_apply,
    driftForm_apply, massForm_apply, inner_zero_left, zero_mul, add_zero]
  rw [hgw, hP, hT]
  exact key

/-- *A convex nonincreasing function of a supersolution is a subsolution.* Let {lean}`a` be
measurable and uniformly elliptic on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak supersolution
of $`-\partial_i(a^{ij} \partial_j u) \ge 0`, that is $`a(u, v) \ge 0` for every nonnegative
$`v \in H^1_0(\Omega)`, with $`u \ge m` almost everywhere on $`\Omega`. Let {lean}`F` be $`C^2` with
bounded first and second derivatives and $`F(0) = 0`, so that $`F(u) \in H^1(\Omega)`
({name}`TauCeti.W1p.contDiffComp`), and suppose that $`F' \le 0` and $`F'' \ge 0` on $`[m, \infty)`.
Then $`F(u)` is a weak subsolution: $`a(F(u), v) \le 0` for every nonnegative
$`v \in H^1_0(\Omega)`.

The condition at $`0` and the global bounds on $`F'` and $`F''` only make $`F(u)` and the localized
products $`\varphi F'(u)`, for test functions $`\varphi \in C_c^{\infty}(\Omega)`, Sobolev
functions; the sign conditions are used on $`[m, \infty)` alone. -/
theorem UniformlyEllipticOn.energyFormH1_contDiffComp_nonpos
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {M M' : ℝ≥0} (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (hM' : ∀ t, ‖deriv (deriv F) t‖₊ ≤ M') (hF0 : F 0 = 0) {m : ℝ}
    (hum : ∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x)
    (hF' : ∀ t, m ≤ t → deriv F t ≤ 0) (hF'' : ∀ t, m ≤ t → 0 ≤ deriv (deriv F) t)
    (v : W1p0 mu Omega 2)
    (hv : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) :
    energyFormH1 a 0 0 (W1p.contDiffComp ENNReal.ofNat_ne_top (hF.of_le one_le_two) hM hF0 u)
      (v : W1p mu Omega 2) ≤ 0 := by
  have hp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  set w := W1p.contDiffComp hp (hF.of_le one_le_two) hM hF0 u
  have hcoeff := memLp_energyIntegrand_of_bounds (mu := mu) (Omega := Omega) (a := a)
    (b := 0) (c := 0) (beta := 0) (gamma := 0) h.upper_nonneg ha aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ hx η ξ => h.upper_bound hx η ξ) (fun _ _ => by simp)
    (fun _ _ => by simp)
  -- The set of `z` with `a(F(u), z⁺) ≤ 0` is closed and contains every test function.
  have hclosed : IsClosed {z : W1p mu Omega 2 | energyFormH1 a 0 0 w (W1p.posPart hp z) ≤ 0} := by
    simp only [← energyFormH1L_apply hcoeff]
    exact isClosed_le ((energyFormH1L hcoeff w).continuous.comp (W1p.continuous_posPart hp))
      continuous_const
  have hsub := w1p0Submodule_subset_of_isClosed hclosed fun φ =>
    energyFormH1_contDiffComp_posPart_ofTestFunction_nonpos h ha hu hF hM hM' hF0 hum hF' hF'' φ
  have := hsub v.property
  rwa [mem_ofPred_eq, W1p.posPart_eq_self_of_ae_nonneg hp hv] at this

/-! ### The lower bound for positive supersolutions -/

/-- The smooth approximation $`t / (t^2 + c^2)` of the reciprocal $`1/t`. -/
private def invApprox (c t : ℝ) : ℝ := t / (t ^ 2 + c ^ 2)

private theorem hasDerivAt_invApprox {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (invApprox c) ((c ^ 2 - t ^ 2) / (t ^ 2 + c ^ 2) ^ 2) t :=
  ((hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).add_const (c ^ 2)) (by positivity)).congr_deriv
    (by ring)

private theorem deriv_invApprox {c : ℝ} (hc : 0 < c) :
    deriv (invApprox c) = fun t => (c ^ 2 - t ^ 2) / (t ^ 2 + c ^ 2) ^ 2 :=
  funext fun t => (hasDerivAt_invApprox hc t).deriv

private theorem deriv_deriv_invApprox {c : ℝ} (hc : 0 < c) :
    deriv (deriv (invApprox c)) = fun t => 2 * t * (t ^ 2 - 3 * c ^ 2) / (t ^ 2 + c ^ 2) ^ 3 := by
  rw [deriv_invApprox hc]
  refine funext fun t => HasDerivAt.deriv ?_
  have h : t ^ 2 + c ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_pow 2 t).const_sub (c ^ 2)).div
    (((hasDerivAt_pow 2 t).add_const (c ^ 2)).fun_pow 2) (pow_ne_zero 2 h)).congr_deriv ?_
  field_simp
  ring

private theorem contDiff_invApprox {c : ℝ} (hc : 0 < c) : ContDiff ℝ 2 (invApprox c) := by
  unfold invApprox
  fun_prop (disch := intro; positivity)

private theorem abs_deriv_invApprox_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    |deriv (invApprox c) t| ≤ (c ^ 2)⁻¹ := by
  have hs : 0 < t ^ 2 + c ^ 2 := by positivity
  have h1 : |c ^ 2 - t ^ 2| ≤ t ^ 2 + c ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg c]
  rw [deriv_invApprox hc, abs_div, abs_of_pos (pow_pos hs 2)]
  calc |c ^ 2 - t ^ 2| / (t ^ 2 + c ^ 2) ^ 2 ≤ (t ^ 2 + c ^ 2) / (t ^ 2 + c ^ 2) ^ 2 := by
        gcongr
    _ = (t ^ 2 + c ^ 2)⁻¹ := by field_simp
    _ ≤ (c ^ 2)⁻¹ := by gcongr; nlinarith [sq_nonneg t]

private theorem abs_deriv_deriv_invApprox_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    |deriv (deriv (invApprox c)) t| ≤ 3 / c ^ 3 := by
  have hs : 0 < t ^ 2 + c ^ 2 := by positivity
  have h1 : |t ^ 2 - 3 * c ^ 2| ≤ 3 * (t ^ 2 + c ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg c]
  have h2 : 2 * |t| * c ≤ t ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (|t| - c), sq_abs t]
  rw [deriv_deriv_invApprox hc, abs_div, abs_of_pos (pow_pos hs 3),
    div_le_div_iff₀ (pow_pos hs 3) (pow_pos hc 3), abs_mul, abs_mul, abs_two]
  calc 2 * |t| * |t ^ 2 - 3 * c ^ 2| * c ^ 3 ≤ 2 * |t| * (3 * (t ^ 2 + c ^ 2)) * c ^ 3 := by
        gcongr
    _ = 3 * (t ^ 2 + c ^ 2) * ((2 * |t| * c) * c ^ 2) := by ring
    _ ≤ 3 * (t ^ 2 + c ^ 2) * ((t ^ 2 + c ^ 2) * (t ^ 2 + c ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg t]
    _ = 3 * (t ^ 2 + c ^ 2) ^ 3 := by ring

/-- $`t / (t^2 + c^2)` is nonincreasing on $`[2c, \infty)`. -/
private theorem deriv_invApprox_nonpos {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 2 * c ≤ t) :
    deriv (invApprox c) t ≤ 0 := by
  rw [deriv_invApprox hc]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

/-- $`t / (t^2 + c^2)` is convex on $`[2c, \infty)`. -/
private theorem deriv_deriv_invApprox_nonneg {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 2 * c ≤ t) :
    0 ≤ deriv (deriv (invApprox c)) t := by
  rw [deriv_deriv_invApprox hc]
  exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)

/-- $`0 \le t / (t^2 + c^2) \le 1/t` for $`t > 0`. -/
private theorem invApprox_mem_Icc {c t : ℝ} (ht : 0 < t) : invApprox c t ∈ Icc 0 t⁻¹ := by
  unfold invApprox
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ht]
  nlinarith [sq_nonneg c]

/-- $`t / (t^2 + c^2) \to 1/t` as $`c \to 0`. -/
private theorem tendsto_invApprox {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => invApprox (c k) t) atTop (𝓝 t⁻¹) := by
  unfold invApprox
  have hlim : Tendsto (fun k => t / (t ^ 2 + c k ^ 2)) atTop (𝓝 (t / (t ^ 2 + 0 ^ 2))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (hc.pow 2)) (by positivity)
  rwa [show t / (t ^ 2 + 0 ^ 2) = t⁻¹ by rw [zero_pow two_ne_zero, add_zero]; field_simp] at hlim

/-- A step of {forward}`UniformlyEllipticOn.ae_inv_value_le_mul_setIntegral_rpow`. If $`u \ge m > 0`
is a weak supersolution and every subsolution $`w` satisfies the bound {lean}`hsub`, then for
$`0 < c` with $`2c \le m`, almost everywhere on {lean}`ball x₀ (R / 2)` we have
$`u / (u^2 + c^2) \le K (\int_{B(x_0, R)} u^{-p})^{1/p}`. The method is that $`u / (u^2 + c^2)` is a
subsolution, so {lean}`hsub` applies, and it is dominated by $`u^{-1}` pointwise. -/
private theorem UniformlyEllipticOn.ae_invApprox_value_le_mul_setIntegral_rpow
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2))
    {m : ℝ} (hm : 0 < m) (hum : ∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x)
    {x₀ : EuclideanSpace ℝ ι} {R K p : ℝ}
    (hball : ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hhalf : ball x₀ (R / 2) ⊆ (Omega : Set (EuclideanSpace ℝ ι))) (hK : 0 ≤ K) (hp : 0 < p)
    (hsub : ∀ w : W1p mu Omega 2,
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 w (v : W1p mu Omega 2) ≤ 0) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value w x ≤ K *
          (∫ x in ball x₀ R, max (W1p.value w x) 0 ^ p ∂mu) ^ p⁻¹)
    (humB : ∀ᵐ x ∂mu.restrict (ball x₀ R), m ≤ W1p.value u x)
    (hint : Integrable (fun x => (W1p.value u x)⁻¹ ^ p) (mu.restrict (ball x₀ R)))
    {c : ℝ} (hc : 0 < c) (hcm : 2 * c ≤ m) :
    ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
      invApprox c (W1p.value u x) ≤
        K * (∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ p ∂mu) ^ p⁻¹ := by
  have hF := contDiff_invApprox hc
  have hF0 : invApprox c 0 = 0 := by simp [invApprox]
  -- The bounds on `F'` and `F''` in the form required by `TauCeti.W1p.contDiffComp`.
  have hM : ∀ t, ‖deriv (invApprox c) t‖₊ ≤ ((c ^ 2)⁻¹).toNNReal := fun t => by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
    exact abs_deriv_invApprox_le hc t
  have hM' : ∀ t, ‖deriv (deriv (invApprox c)) t‖₊ ≤ (3 / c ^ 3).toNNReal := fun t => by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
    exact abs_deriv_deriv_invApprox_le hc t
  have hval := W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (hF.of_le one_le_two) hM hF0 u
  have hw := hsub _ fun v hv => h.energyFormH1_contDiffComp_nonpos ha hu hF hM hM' hF0 hum
    (fun t ht => deriv_invApprox_nonpos hc (hcm.trans ht))
    (fun t ht => deriv_deriv_invApprox_nonneg hc (hcm.trans ht)) v hv
  have hle : ∫ x in ball x₀ R, max (W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top
        (hF.of_le one_le_two) hM hF0 u) x) 0 ^ p ∂mu ≤
      ∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ p ∂mu := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hint ?_
    filter_upwards [humB, ae_restrict_of_ae_restrict_of_subset hball hval] with x hx hvx
    have hux := invApprox_mem_Icc (c := c) (hm.trans_le hx)
    rw [hvx, max_eq_left hux.1]
    exact Real.rpow_le_rpow hux.1 hux.2 hp.le
  filter_upwards [hw, ae_restrict_of_ae_restrict_of_subset hhalf hval] with x hx hvx
  rw [← hvx]
  refine hx.trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (le_max_right _ _) p)
      hle (inv_nonneg.2 hp.le)) hK

/-- Transfer a local $`L^p` upper bound for weak subsolutions to a lower bound for positive
weak supersolutions. If every subsolution $`w` satisfies
$`w \le K (\int ((w)^+)^p)^{1/p}` on the half ball, then
$`u^{-1} \le K (\int u^{-p})^{1/p}` there, for every $`p > 0`.
The constant is unchanged and does not depend on the positive lower bound for {lean}`u`. -/
theorem UniformlyEllipticOn.ae_inv_value_le_mul_setIntegral_rpow
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a 0 0 u (v : W1p mu Omega 2))
    {m : ℝ} (hm : 0 < m) (hum : ∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x)
    {x₀ : EuclideanSpace ℝ ι} {R K p : ℝ} (hR : 0 < R)
    (hball : ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι))) (hK : 0 ≤ K) (hp : 0 < p)
    (hsub : ∀ w : W1p mu Omega 2,
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 w (v : W1p mu Omega 2) ≤ 0) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value w x ≤ K *
          (∫ x in ball x₀ R, max (W1p.value w x) 0 ^ p ∂mu) ^ p⁻¹) :
    ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
      (W1p.value u x)⁻¹ ≤ K * (∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ p ∂mu) ^ p⁻¹ := by
  have hhalf : ball x₀ (R / 2) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    (ball_subset_ball (half_le_self hR.le)).trans hball
  have humB : ∀ᵐ x ∂mu.restrict (ball x₀ R), m ≤ W1p.value u x :=
    ae_restrict_of_ae_restrict_of_subset hball hum
  -- `u⁻ᵖ ≤ m⁻ᵖ` is integrable on the ball, which has finite measure.
  have : IsFiniteMeasure (mu.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : Integrable (fun x => (W1p.value u x)⁻¹ ^ p) (mu.restrict (ball x₀ R)) := by
    have hmeas : AEMeasurable (fun x => (W1p.value u x)⁻¹ ^ p) (mu.restrict Omega) :=
      ((Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.inv).pow_const p
    refine (integrable_const ((m⁻¹) ^ p)).mono'
      (hmeas.aestronglyMeasurable.mono_measure (Measure.restrict_mono hball le_rfl)) ?_
    filter_upwards [humB] with x hx
    have hux : 0 < W1p.value u x := hm.trans_le hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) p)]
    exact Real.rpow_le_rpow (by positivity)
      (by simpa only [one_div] using one_div_le_one_div_of_le hm hx) hp.le
  -- The approximations `u / (u² + c²)`, with `c = m / (k + 2) ≤ m / 2`, are subsolutions.
  set c : ℕ → ℝ := fun k => m / ((k : ℝ) + 2)
  have hc : ∀ k, 0 < c k := fun k => by positivity
  have hcm : ∀ k, 2 * c k ≤ m := fun k => by
    simp only [c]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hbound : ∀ k, ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
      invApprox (c k) (W1p.value u x) ≤
        K * (∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ p ∂mu) ^ p⁻¹ := fun k =>
    h.ae_invApprox_value_le_mul_setIntegral_rpow ha hu hm hum hball hhalf hK hp hsub humB hint
      (hc k) (hcm k)
  filter_upwards [ae_all_iff.2 hbound, ae_restrict_of_ae_restrict_of_subset hhalf hum]
    with x hx hux
  have hlim : Tendsto c atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact le_of_tendsto' (tendsto_invApprox hlim (hm.trans_le hux)) hx

/-- *The lower bound for positive supersolutions under a Sobolev inequality.* Fix ellipticity
constants $`\lambda, \Lambda` and an exponent $`q > 2`, and let $`\alpha = 1 - 2/q`. There is
$`D > 0`, depending only on these (and the dimension), such that the following holds. Let $`a` be
measurable and uniformly elliptic on $`\Omega` with constants $`\lambda, \Lambda`, and let
$`u \in H^1(\Omega)` be a weak supersolution of $`-\partial_i(a^{ij} \partial_j u) \ge 0`, that is
$`a(u, v) \ge 0` for every nonnegative $`v \in H^1_0(\Omega)`, with $`u \ge m > 0` almost everywhere
on $`\Omega`. If $`B(x_0, R) \subseteq \Omega` and $`\|v\|_q \le S \|\nabla v\|_2` for every
$`v \in W^{1,2}_0(B(x_0, R))`, then

$`u^{-1} \le D S^{1/\alpha} R^{-1/\alpha} (\int_{B(x_0, R)} u^{-2})^{1/2}` almost everywhere on
$`B(x_0, R/2)`.

The constant does not depend on $`m` or on $`S`. -/
theorem exists_ae_inv_value_le_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le
    {q : ℝ≥0∞} (hq : 2 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {S : ℝ≥0} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2} {m : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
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
    exists_ae_value_le_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_of_forall_eLpNorm_le (mu := mu)
      (lam := lam) (Lam := Lam) hq
  refine ⟨D, hD, fun {S Omega a u m x₀ R} h ha hu hm hum hball hS => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 (by linarith : R / 2 ≤ 0)]
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow, inv_eq_one_div] using
    h.ae_inv_value_le_mul_setIntegral_rpow ha hu hm hum hR hball (by positivity)
      (by norm_num : (0 : ℝ) < 2) fun w hw => by
        simpa only [sub_zero, zero_add, Real.rpow_two, Real.sqrt_eq_rpow, inv_eq_one_div] using
          hbound (u := w) (k := 0) h ha hw hball hS

end PDE

end TauCeti
