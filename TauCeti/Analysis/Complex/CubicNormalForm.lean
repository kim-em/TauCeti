/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Algebra
import TauCeti.Analysis.Analytic.ConstantOrder.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.HolomorphicFunctions.DiscAlgebra
import TauCeti.Analysis.Complex.LocalNormalForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The holomorphic Chester-Friedman-Ursell cubic normal form

Let $`p(\alpha, t)` be a holomorphic function on $`E \times \mathbb{C}` (with $`E` a
finite-dimensional complex normed space) near $`(\alpha_0, t_0)` at which two critical points in
$`t` coalesce: $`\partial p/\partial t = \partial^2 p/\partial t^2 = 0` and
$`\partial^3 p/\partial t^3 \ne 0` at $`(\alpha_0, t_0)`. The theorem of Chester, Friedman and
Ursell (proved holomorphically in several variables by Levinson) provides a parameter-dependent
biholomorphic change of the integration variable $`t \mapsto w(\alpha, t)` near $`(\alpha_0, t_0)`
together with holomorphic coefficient functions $`\zeta(\alpha)` and $`\eta(\alpha)` near
$`\alpha_0` such that $`\zeta(\alpha_0) = 0`, $`\eta(\alpha_0) = p(\alpha_0, t_0)`,
$`w(\alpha_0, t_0) = 0`, $`\partial w/\partial t (\alpha_0, t_0) \ne 0`, and locally
$`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)`.

This reduction is the geometric heart of uniform Airy asymptotic approximations for contour
integrals with two coalescing saddle points: for an amplitude $`q(\alpha, t)` holomorphic near
$`(\alpha_0, t_0)`, on the portion of a contour inside the local chart, the substitution
$`u = w(\alpha, t)` with local inverse $`t = T(\alpha, u)` (see
{name}`AnalyticAt.exists_analyticAt_mul_deriv_eq` in
{module}`TauCeti.Analysis.Calculus.JointImplicitFunction`) transforms an oscillatory integral
$`\int \exp(-z p(\alpha, t)) q(\alpha, t) \, dt` into
$`\exp(-z \eta(\alpha)) \int \exp(-z (u^3 / 3 - \zeta(\alpha) u)) f(\alpha, u) \, du` over the image
contour, with holomorphic transformed amplitude
$`f(\alpha, u) = q(\alpha, T(\alpha, u)) \partial T/\partial u (\alpha, u)`, and the critical points
$`\partial p/\partial t = 0` near $`(\alpha_0, t_0)` map bijectively to the full root set
$`\{u \mid u^2 = \zeta(\alpha)\}` (over $`\mathbb{C}`, two distinct roots when
$`\zeta(\alpha) \ne 0` and one root when $`\zeta(\alpha) = 0`).

The existence of the cubic normal form requires only
$`\partial p/\partial t = \partial^2 p/\partial t^2 = 0` and $`\partial^3 p/\partial t^3 \ne 0`. For
a general normed parameter space $`E` over any nontrivially normed field $`\mathbb{k}` of
characteristic $`\ne 3`, given
$`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)` near
$`(\alpha_0, t_0)` with $`\zeta(\alpha_0) = 0`, $`w(\alpha_0, t_0) = 0`,
$`\partial w/\partial t (\alpha_0, t_0) \ne 0`, $`t \mapsto w(\alpha, t)` differentiable at $`t_0`
for $`\alpha` near $`\alpha_0`, $`\alpha \mapsto w(\alpha, t_0)` differentiable at $`\alpha_0`, and
$`\alpha \mapsto \partial w/\partial t (\alpha, t_0)` continuous at $`\alpha_0`, the totalized
Fréchet derivatives satisfy
$`\operatorname{fderiv}(\mathbb{k}, \alpha \mapsto \partial p/\partial t (\alpha, t_0), \alpha_0) = -(\partial w/\partial t (\alpha_0, t_0)) \cdot \operatorname{fderiv}(\mathbb{k}, \zeta, \alpha_0)`
({forward}`TauCeti.CubicNormalForm.fderiv_deriv_eq_neg_deriv_smul_fderiv`), with no
differentiability or continuity hypothesis on $`\zeta`; hence
$`\operatorname{fderiv}(\mathbb{k}, \zeta, \alpha_0) \ne 0` is equivalent to
$`\operatorname{fderiv}(\mathbb{k}, \alpha \mapsto \partial p/\partial t (\alpha, t_0), \alpha_0) \ne 0`
({forward}`TauCeti.CubicNormalForm.fderiv_ne_zero_iff_fderiv_deriv_ne_zero`). In one parameter
dimension, this specializes to the totalized derivative equality
$`\partial^2 p/\partial \alpha \partial t (\alpha_0, t_0) = -\zeta'(\alpha_0) \cdot \partial w/\partial t (\alpha_0, t_0)`
and the equivalence
$`\zeta'(\alpha_0) \ne 0 \leftrightarrow \partial^2 p/\partial \alpha \partial t (\alpha_0, t_0) \ne 0`
({forward}`TauCeti.CubicNormalForm.deriv_ne_zero_iff_deriv_deriv_ne_zero`). In the one-parameter
holomorphic setting over $`\mathbb{C}`, this condition governs whether $`\zeta` is a local
coordinate in $`\alpha` so that the critical points coalesce at the generic square-root rate
$`\sqrt{\alpha - \alpha_0}`.

## Main results

* {forward}`AnalyticAt.exists_deriv_eq_add_sq_mul`: local inflection curve $`\tau(\alpha)` with
  $`\partial^2 p/\partial t^2 (\alpha, \tau(\alpha)) = 0` and quadratic remainder
  $`\partial p/\partial t(\alpha, \tau(\alpha) + s) = c(\alpha) + s^2 \cdot U(\alpha, s)`.
* {forward}`AnalyticAt.exists_cubic_normal_form`, {forward}`TauCeti.exists_cubic_normal_form`: the
  holomorphic Chester-Friedman-Ursell cubic normal form
  $`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)` for an
  arbitrary finite-dimensional complex parameter space $`E`.
* {forward}`TauCeti.add_pow_three_div_three_sub_mul_add`,
  {forward}`TauCeti.exists_translated_cubic_normal_form`: equivalence with the translated cubic
  normal form $`u^3 / 3 + a(\alpha) u^2 + b(\alpha) u + c(\alpha)`.
* {forward}`TauCeti.CubicNormalForm.hasDerivAt_sq_sub_mul`,
  {forward}`TauCeti.CubicNormalForm.deriv_eq_sq_sub_mul_deriv`,
  {forward}`TauCeti.CubicNormalForm.deriv_eq_zero_iff_sq_eq`,
  {forward}`TauCeti.CubicNormalForm.eventuallyEq_deriv_sq_sub_mul_deriv`,
  {forward}`TauCeti.CubicNormalForm.eventually_deriv_eq_zero_iff_sq_eq`,
  {forward}`TauCeti.CubicNormalForm.exists_bijOn_deriv_eq_zero_sq_eq`,
  {forward}`TauCeti.CubicNormalForm.exists_bijOn_deriv_eq_zero_sq_eq_of_eq_zero`: derivative
  factorization $`\partial p/\partial t = (w^2 - \zeta) \partial w/\partial t`, critical-point
  correspondence
  $`\partial p/\partial t (\alpha, t) = 0 \leftrightarrow w(\alpha, t)^2 = \zeta(\alpha)`, and local
  bijection between the critical and root loci (including onto the full set of square roots near a
  centered point).
* {forward}`TauCeti.CubicNormalForm.hasDerivAt_deriv_deriv_two_mul_deriv_pow_three`,
  {forward}`TauCeti.CubicNormalForm.deriv_deriv_deriv_eq_two_mul_deriv_pow_three`,
  {forward}`TauCeti.CubicNormalForm.hasFDerivAt_deriv_neg_deriv_smul`,
  {forward}`TauCeti.CubicNormalForm.fderiv_deriv_eq_neg_deriv_smul_fderiv`,
  {forward}`TauCeti.CubicNormalForm.fderiv_ne_zero_iff_fderiv_deriv_ne_zero`,
  {forward}`TauCeti.CubicNormalForm.hasDerivAt_deriv_neg_mul_deriv`,
  {forward}`TauCeti.CubicNormalForm.deriv_deriv_eq_neg_deriv_mul_deriv`,
  {forward}`TauCeti.CubicNormalForm.deriv_ne_zero_iff_deriv_deriv_ne_zero`: jet identities
  $`\partial^3 p/\partial t^3 = 2 (\partial w/\partial t)^3` (under $`C^2` regularity over any
  normed field of characteristic $`\ne 3`) and
  $`D_\alpha(\partial p/\partial t) = -(\partial w/\partial t) \cdot D\zeta` (and its 1D
  specialization
  $`\partial^2 p/\partial \alpha \partial t = -\zeta'(\alpha_0) \, \partial w/\partial t`),
  characterizing nondegenerate square-root coalescence.

## References

* C. Chester, B. Friedman, F. Ursell, _An extension of the method of steepest descents_, Proc.
  Cambridge Philos. Soc. *53* (1957), 599-611.
* N. Levinson, _Transformation of an analytic function of several variables to a canonical form_,
  Duke Math. J. *28* (1961), 345-353.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press (1974), Chapter 9, §12.
* NIST Digital Library of Mathematical Functions, §2.4(v), equations (2.4.17)-(2.4.20),
  {url}`https://dlmf.nist.gov/2.4.v`.
-/

public section

open Complex Filter Metric Set Topology

namespace AnalyticAt

open TauCeti

/-! ### Local inflection decomposition -/

/-- *Local inflection curve and quadratic remainder of $`\partial p/\partial t`.* Let
$`p : E \times \mathbb{k} \to \mathbb{k}` (over {lean}`RCLike 𝕜`, with {lean}`E` a complete
{lean}`𝕜`-normed space) be analytic at $`(\alpha_0, t_0)` with
$`\partial^2 p/\partial t^2 (\alpha_0, t_0) = 0` and
$`\partial^3 p/\partial t^3 (\alpha_0, t_0) \ne 0`. Then there exist analytic functions $`\tau` and
$`c` at {lean}`α₀` and $`U` at $`(\alpha_0, 0)` such that $`\tau(\alpha_0) = t_0`,
$`\partial^2 p/\partial t^2 (\alpha, \tau(\alpha)) = 0` near {lean}`α₀`, and
$`\partial p/\partial t(\alpha, \tau(\alpha) + s) = c(\alpha) + s^2 \cdot U(\alpha, s)` near
$`(\alpha_0, 0)`, with $`c(\alpha_0) = \partial p/\partial t (\alpha_0, t_0)`,
$`\operatorname{fderiv}(\mathbb{k}, c, \alpha_0) = \operatorname{fderiv}(\mathbb{k}, \alpha \mapsto \partial p/\partial t (\alpha, t_0), \alpha_0)`,
and $`U(\alpha_0, 0) = \tfrac{1}{2} \partial^3 p/\partial t^3 (\alpha_0, t_0)`. -/
theorem exists_deriv_eq_add_sq_mul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {p : E × 𝕜 → 𝕜} {α₀ : E} {t₀ : 𝕜}
    (hp : AnalyticAt 𝕜 p (α₀, t₀))
    (h₂ : deriv (deriv fun t => p (α₀, t)) t₀ = 0)
    (h₃ : deriv (deriv (deriv fun t => p (α₀, t))) t₀ ≠ 0) :
    ∃ τ c : E → 𝕜, ∃ U : E × 𝕜 → 𝕜,
      AnalyticAt 𝕜 τ α₀ ∧ AnalyticAt 𝕜 c α₀ ∧ AnalyticAt 𝕜 U (α₀, 0) ∧
      τ α₀ = t₀ ∧ c α₀ = deriv (fun t => p (α₀, t)) t₀ ∧
      fderiv 𝕜 c α₀ = fderiv 𝕜 (fun α => deriv (fun t => p (α, t)) t₀) α₀ ∧
      U (α₀, 0) = deriv (deriv (deriv fun t => p (α₀, t))) t₀ / 2 ∧
      (∀ᶠ α in 𝓝 α₀, deriv (deriv fun t => p (α, t)) (τ α) = 0) ∧
      ∀ᶠ q in 𝓝 (α₀, 0),
        deriv (fun t => p (q.1, t)) (τ q.1 + q.2) = c q.1 + q.2 ^ 2 * U q := by
  set p₁ : E × 𝕜 → 𝕜 := fun q => deriv (fun t => p (q.1, t)) q.2
  set p₂ : E × 𝕜 → 𝕜 := fun q => deriv (deriv fun t => p (q.1, t)) q.2
  have hp₁ : AnalyticAt 𝕜 p₁ (α₀, t₀) := hp.deriv_snd
  have hp₂ : AnalyticAt 𝕜 p₂ (α₀, t₀) := hp₁.deriv_snd
  obtain ⟨τ, hτ, hτ0, hτeq, -⟩ := hp₂.exists_analyticAt_eventually_eq_zero_iff h₂ h₃
  dsimp only at hτ hτ0 hτeq
  set c : E → 𝕜 := fun α => p₁ (α, τ α)
  have hc : AnalyticAt 𝕜 c α₀ := hp₁.comp_of_eq (analyticAt_id.prod hτ) (by simp [hτ0])
  have hc_deriv : fderiv 𝕜 c α₀ = fderiv 𝕜 (fun α => p₁ (α, t₀)) α₀ := by
    have hp₁_at : HasFDerivAt p₁ (fderiv 𝕜 p₁ (α₀, τ α₀)) (α₀, τ α₀) :=
      (hτ0.symm ▸ hp₁.differentiableAt).hasFDerivAt
    have hzero : fderiv 𝕜 (fun t => p₁ (α₀, t)) (τ α₀) = 0 := by
      ext
      simpa [hτ0, p₁] using h₂
    simpa [c, hτ0] using
      hp₁_at.fderiv_comp_graph_eq_fderiv_slice_of_fderiv_right_eq_zero hτ.differentiableAt hzero
  set g : E × 𝕜 → 𝕜 := fun q => p₁ (q.1, τ q.1 + q.2)
  have hg : AnalyticAt 𝕜 g (α₀, 0) :=
    hp₁.comp_of_eq (analyticAt_fst.prod
      ((hτ.comp_of_eq analyticAt_fst rfl).add analyticAt_snd)) (by simp [hτ0])
  have hg_sub : AnalyticAt 𝕜 (fun q : E × 𝕜 => g q - c q.1) (α₀, 0) :=
    hg.sub (hc.comp_of_eq analyticAt_fst rfl)
  have hord : ∀ᶠ α in 𝓝 α₀, ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun s => g (α, s) - c α) 0 := by
    filter_upwards [hτeq, hg_sub.eventually_analyticAt_curry_right] with α hα hGα
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hGα]
    rintro (_ | _ | i) hi
    · simp [g, c]
    · simpa [g, p₁, deriv_comp_const_add] using hα
    · omega
  obtain ⟨U, hU, hGU⟩ := hg_sub.eventually_natCast_le_analyticOrderAt_iff.1 hord
  have hgeq : ∀ᶠ q in 𝓝 (α₀, 0), g q = c q.1 + q.2 ^ 2 * U q :=
    hGU.mono fun q hq => by simp only [sub_zero, smul_eq_mul] at hq; linear_combination hq
  have hU0' : U (α₀, 0) = deriv (deriv (deriv fun t => p (α₀, t))) t₀ / 2 := by
    have hgs : (fun s => g (α₀, s)) =ᶠ[𝓝 0] fun s => c α₀ + s ^ 2 * U (α₀, s) :=
      ((continuous_const.prodMk continuous_id).tendsto (0 : 𝕜)).eventually hgeq
    have hdd : iteratedDeriv 2 (fun s => g (α₀, s)) 0 = 2 * U (α₀, 0) := by
      rw [hgs.iteratedDeriv_eq 2, iteratedDeriv_const_add (by norm_num : 0 < 2)]
      simpa using TauCeti.iteratedDeriv_pow_sub_smul_self (n := 2) (a := (0 : 𝕜))
        hU.curry_right.contDiffAt
    have htrans : iteratedDeriv 2 (fun s => g (α₀, s)) 0 =
        deriv (deriv (deriv fun t => p (α₀, t))) t₀ := by
      simpa [g, hτ0, p₁, iteratedDeriv_succ', iteratedDeriv_one] using
        congrFun (iteratedDeriv_comp_const_add 2 (fun t => p₁ (α₀, t)) t₀) 0
    rw [← htrans, hdd, mul_div_cancel_left₀ _ two_ne_zero]
  exact ⟨τ, c, U, hτ, hc, hU, hτ0, by simp [c, p₁, hτ0], hc_deriv, hU0', hτeq, hgeq⟩

end AnalyticAt

namespace TauCeti

/-! ### Disc-algebra inverse function construction -/

section DiscAlgebraOperator

/-- Linearization
$`(\delta u, (\delta \zeta, \delta \eta)) \mapsto z^2 \cdot \delta u - \delta \zeta \cdot z + \delta \eta`
of the cubic normal-form operator at {lean}`(DiscAlgebra.coord 0 R, (0, 0))`. -/
private noncomputable def cubicLinearCLM (R : ℝ) :
    (discAlgebra 0 R × (ℂ × ℂ)) →L[ℂ] discAlgebra 0 R :=
  (ContinuousLinearMap.mul ℂ (discAlgebra 0 R) (DiscAlgebra.coord 0 R ^ 2)).comp (.fst ℂ _ _) -
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (DiscAlgebra.coord 0 R)).comp (.snd ℂ _ _) +
    (algebraMapCLM ℂ (discAlgebra 0 R)).comp ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ _ _))

private theorem cubicLinearCLM_apply_coe (R : ℝ) (x : discAlgebra 0 R × (ℂ × ℂ))
    (z : closedBall (0 : ℂ) R) :
    (cubicLinearCLM R x : C(closedBall (0 : ℂ) R, ℂ)) z =
      z.val ^ 2 * (x.1 : C(closedBall (0 : ℂ) R, ℂ)) z - x.2.1 * z.val + x.2.2 := by
  simp [cubicLinearCLM]

private theorem cubicLinearCLM_eq (R : ℝ) (δu : discAlgebra 0 R) (δζ δη : ℂ) :
    cubicLinearCLM R (δu, δζ, δη) =
      (DiscAlgebra.coord 0 R - algebraMap ℂ (discAlgebra 0 R) 0) *
        ((DiscAlgebra.coord 0 R - algebraMap ℂ (discAlgebra 0 R) 0) * δu +
          algebraMap ℂ (discAlgebra 0 R) (-δζ)) +
        algebraMap ℂ (discAlgebra 0 R) δη := by
  simp [cubicLinearCLM, Algebra.smul_def]
  ring

private theorem ker_cubicLinearCLM {R : ℝ} (hR : 0 < R) :
    LinearMap.ker (cubicLinearCLM R : (discAlgebra 0 R × (ℂ × ℂ)) →ₗ[ℂ] discAlgebra 0 R) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  rintro ⟨δu, δζ, δη⟩ hx
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have h_eq1 : (DiscAlgebra.coord 0 R - algebraMap ℂ (discAlgebra 0 R) 0) *
      ((DiscAlgebra.coord 0 R - algebraMap ℂ (discAlgebra 0 R) 0) * δu +
        algebraMap ℂ (discAlgebra 0 R) (-δζ)) +
      algebraMap ℂ (discAlgebra 0 R) δη = 0 := by
    rw [← cubicLinearCLM_eq, ← hx]
    rfl
  obtain ⟨hq₁, hη⟩ := (DiscAlgebra.coord_sub_algebraMap_mul_add_eq_iff h0).1 h_eq1
  simp only [map_zero, DiscAlgebra.extend_zero, Pi.zero_apply] at hq₁ hη
  obtain ⟨hδu, hζ⟩ := (DiscAlgebra.coord_sub_algebraMap_mul_add_eq_iff h0).1 hq₁
  simp only [map_zero, DiscAlgebra.extend_zero, Pi.zero_apply, neg_eq_zero] at hδu hζ
  simp [hδu, hζ, hη]

private noncomputable def cubicLinearEquiv {R : ℝ} (hR : 0 < R) :
    (discAlgebra 0 R × (ℂ × ℂ)) ≃L[ℂ] discAlgebra 0 R :=
  ContinuousLinearEquiv.ofBijective (cubicLinearCLM R) (ker_cubicLinearCLM hR) <| by
    rw [LinearMap.range_eq_top]
    intro u
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
    let u₁ : discAlgebra 0 R := DiscAlgebra.dslope h0 u
    let u₂ : discAlgebra 0 R := DiscAlgebra.dslope h0 u₁
    refine ⟨(u₂, (-DiscAlgebra.extend u₁ 0, DiscAlgebra.extend u 0)), ?_⟩
    rw [ContinuousLinearMap.coe_coe, cubicLinearCLM_eq, neg_neg,
      DiscAlgebra.coord_sub_algebraMap_mul_dslope_add h0 u₁,
      DiscAlgebra.coord_sub_algebraMap_mul_dslope_add h0 u]

/-- The nonlinear cubic normal-form operator $`(u, (\zeta, \eta)) \mapsto u^3 / 3 - \zeta u + \eta`
on {lean}`discAlgebra 0 R`. -/
private noncomputable def cubicMap (R : ℝ) (x : discAlgebra 0 R × (ℂ × ℂ)) : discAlgebra 0 R :=
  (3⁻¹ : ℂ) • x.1 ^ 3 - x.2.1 • x.1 + algebraMapCLM ℂ (discAlgebra 0 R) x.2.2

private theorem cubicMap_apply_coe (R : ℝ) (x : discAlgebra 0 R × (ℂ × ℂ))
    (z : closedBall (0 : ℂ) R) :
    (cubicMap R x : C(closedBall (0 : ℂ) R, ℂ)) z =
      ((x.1 : C(closedBall (0 : ℂ) R, ℂ)) z) ^ 3 / 3 -
        x.2.1 * (x.1 : C(closedBall (0 : ℂ) R, ℂ)) z + x.2.2 := by
  simp [cubicMap, div_eq_inv_mul]

private theorem analyticAt_cubicMap (R : ℝ) (x : discAlgebra 0 R × (ℂ × ℂ)) :
    AnalyticAt ℂ (cubicMap R) x := by
  have hu : AnalyticAt ℂ (fun y : discAlgebra 0 R × (ℂ × ℂ) => y.1) x :=
    (ContinuousLinearMap.fst ℂ (discAlgebra 0 R) (ℂ × ℂ)).analyticAt x
  have hζ : AnalyticAt ℂ (fun y : discAlgebra 0 R × (ℂ × ℂ) => y.2.1) x :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ (discAlgebra 0 R) (ℂ × ℂ))).analyticAt x
  have hη : AnalyticAt ℂ (fun y : discAlgebra 0 R × (ℂ × ℂ) =>
      algebraMapCLM ℂ (discAlgebra 0 R) y.2.2) x :=
    ((algebraMapCLM ℂ (discAlgebra 0 R)).comp
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ (discAlgebra 0 R) (ℂ × ℂ)))).analyticAt x
  exact (((hu.pow 3).const_smul (c := (3⁻¹ : ℂ))).sub (hζ.smul hu)).add hη

private theorem hasFDerivAt_cubicMap (R : ℝ) :
    HasFDerivAt (cubicMap R) (cubicLinearCLM R) (DiscAlgebra.coord 0 R, (0, 0)) := by
  set x₀ : discAlgebra 0 R × (ℂ × ℂ) := (DiscAlgebra.coord 0 R, (0, 0))
  have hu : HasFDerivAt (fun x : discAlgebra 0 R × (ℂ × ℂ) => x.1)
      (.fst ℂ (discAlgebra 0 R) (ℂ × ℂ)) x₀ :=
    (ContinuousLinearMap.fst ℂ (discAlgebra 0 R) (ℂ × ℂ)).hasFDerivAt
  have hu3 := (hu.pow 3).const_smul (3⁻¹ : ℂ)
  have hζ : HasFDerivAt (fun x : discAlgebra 0 R × (ℂ × ℂ) => x.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ (discAlgebra 0 R) (ℂ × ℂ))) x₀ :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (.snd ℂ (discAlgebra 0 R) (ℂ × ℂ))).hasFDerivAt
  have hη : HasFDerivAt (fun x : discAlgebra 0 R × (ℂ × ℂ) =>
      algebraMapCLM ℂ (discAlgebra 0 R) x.2.2)
      ((algebraMapCLM ℂ (discAlgebra 0 R)).comp
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ (discAlgebra 0 R) (ℂ × ℂ)))) x₀ :=
    ((algebraMapCLM ℂ (discAlgebra 0 R)).comp
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (.snd ℂ (discAlgebra 0 R) (ℂ × ℂ)))).hasFDerivAt
  refine ((hu3.sub (hζ.smul hu)).add hη).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δu, δζ, δη⟩
  apply Subtype.ext
  ext z
  rw [cubicLinearCLM_apply_coe, add_apply, sub_apply, add_apply]
  simp [x₀, ← Nat.cast_smul_eq_nsmul ℂ]

/-- Choose radii $`\delta, R > 0` so that {lean}`F` is jointly analytic on
{forward_lean}`ball 0 δ ×ˢ closedBall 0 R` and $`F(0, s) = s^3 / 3` on
{forward_lean}`closedBall 0 R`. -/
private theorem exists_analyticAt_ball_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : E × ℂ → ℂ} (hF : AnalyticAt ℂ F (0, 0))
    (hF0 : ∀ᶠ s in 𝓝 (0 : ℂ), F (0, s) = s ^ 3 / 3) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      (∀ β ∈ ball (0 : E) δ, ∀ s ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ F (β, s)) ∧
      ∀ s ∈ closedBall (0 : ℂ) R, F (0, s) = s ^ 3 / 3 := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 ((isOpen_analyticAt ℂ F).mem_nhds hF)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hF0
  set R : ℝ := min r₁ r₂ / 2
  have hR : 0 < R := half_pos (lt_min hr₁ hr₂)
  have hR_lt_r₁ : R < r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hR_lt_r₂ : R < r₂ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)
  refine ⟨R, R, hR, hR, fun β hβ s hs => hball₁ ?_, fun s hs => hball₂ ?_⟩
  · rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.1 hβ).trans hR_lt_r₁) ((mem_closedBall.1 hs).trans_lt hR_lt_r₁)
  · exact mem_ball.2 ((mem_closedBall.1 hs).trans_lt hR_lt_r₂)

/-- Local right inverse of {lean}`cubicMap R` sending $`\beta` near $`0` to
$`(W(\beta, \cdot), (\zeta_0(\beta), \eta_0(\beta)))` solving
$`\operatorname{cubicMap}(R, \Phi(\beta)) = F(\beta, \cdot)` on {lean}`closedBall 0 R`. -/
private theorem exists_analyticAt_cubicMap_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R)
    (hFδ : ∀ β ∈ ball (0 : E) δ, ∀ s ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ F (β, s))
    (hF0_cb : ∀ s ∈ closedBall (0 : ℂ) R, F (0, s) = s ^ 3 / 3) :
    ∃ Φ : E → discAlgebra 0 R × (ℂ × ℂ),
      AnalyticAt ℂ Φ 0 ∧ Φ 0 = (DiscAlgebra.coord 0 R, (0, 0)) ∧
      ∀ᶠ β in 𝓝 (0 : E), ∀ s : closedBall (0 : ℂ) R,
        (cubicMap R (Φ β) : C(closedBall (0 : ℂ) R, ℂ)) s = F (β, s.val) := by
  set x₀ : discAlgebra 0 R × (ℂ × ℂ) := (DiscAlgebra.coord 0 R, (0, 0))
  have hfderiv : fderiv ℂ (cubicMap R) x₀ = ↑(cubicLinearEquiv hR) := by
    rw [(hasFDerivAt_cubicMap R).fderiv, cubicLinearEquiv, ContinuousLinearEquiv.coe_ofBijective]
  obtain ⟨Θ, hΘ, hx₀_src, -, -, hΘsymm⟩ :=
    (analyticAt_cubicMap R x₀).exists_openPartialHomeomorph hfderiv univ_mem
  let slice : E → discAlgebra 0 R := fun β => DiscAlgebra.mkD 0 R (fun s => F (β, s)) 0
  have hslice_apply {β : E} (hβ : β ∈ ball (0 : E) δ) (s : closedBall (0 : ℂ) R) :
      (slice β : C(closedBall (0 : ℂ) R, ℂ)) s = F (β, s.val) :=
    DiscAlgebra.mkD_apply_of_analyticOnNhd (fun z hz => (hFδ β hβ z hz).curry_right) s
  have hslice_eq : slice 0 = cubicMap R x₀ := by
    apply Subtype.ext; ext s
    rw [hslice_apply (mem_ball_self hδ)]
    simpa [cubicMap_apply_coe, x₀] using hF0_cb s.val s.property
  have hslice_an : AnalyticAt ℂ slice 0 :=
    DiscAlgebra.analyticAt_mkD_of_analyticAt (hFδ 0 (mem_ball_self hδ))
  have hmem_tgt : slice 0 ∈ Θ.target := by rw [hslice_eq, ← hΘ]; exact Θ.map_source hx₀_src
  set Φ : E → discAlgebra 0 R × (ℂ × ℂ) := Θ.symm ∘ slice
  refine ⟨Φ, (hΘsymm _ hmem_tgt).comp hslice_an, ?_, ?_⟩
  · simpa only [Φ, Function.comp_apply, hslice_eq, ← hΘ] using Θ.left_inv hx₀_src
  · have hev_tgt : ∀ᶠ β in 𝓝 (0 : E), slice β ∈ Θ.target :=
      hslice_an.continuousAt.eventually (Θ.open_target.mem_nhds hmem_tgt)
    filter_upwards [hev_tgt, ball_mem_nhds 0 hδ] with β hβ_tgt hβ_δ s
    have hright : cubicMap R (Φ β) = slice β := by simpa [Φ, hΘ] using Θ.right_inv hβ_tgt
    rw [hright, hslice_apply hβ_δ s]

/-- Normalized cubic normal-form existence when $`F(0, s) = s^3 / 3` near $`s = 0`. -/
private theorem exists_cubic_normal_form_of_normalized {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} (hF : AnalyticAt ℂ F (0, 0))
    (hF0 : ∀ᶠ s in 𝓝 (0 : ℂ), F (0, s) = s ^ 3 / 3) :
    ∃ ζ₀ η₀ : E → ℂ, ∃ W : E × ℂ → ℂ,
      AnalyticAt ℂ ζ₀ 0 ∧ AnalyticAt ℂ η₀ 0 ∧ AnalyticAt ℂ W (0, 0) ∧
      ζ₀ 0 = 0 ∧ η₀ 0 = 0 ∧ W (0, 0) = 0 ∧ deriv (fun s => W (0, s)) 0 = 1 ∧
      ∀ᶠ q in 𝓝 ((0 : E), (0 : ℂ)), F q = W q ^ 3 / 3 - ζ₀ q.1 * W q + η₀ q.1 := by
  -- 1. Invert the disc-algebra operator on a small polydisc `ball 0 δ ×ˢ closedBall 0 R`.
  obtain ⟨δ, R, hδ, hR, hFδ, hF0_cb⟩ := exists_analyticAt_ball_closedBall hF hF0
  obtain ⟨Φ, hΦ_an, hΦ0, hΦ_eq⟩ := exists_analyticAt_cubicMap_eq hδ hR hFδ hF0_cb
  -- 2. Extract the coordinate change `W` and verify its normalization at `β = 0`.
  set W : E × ℂ → ℂ := fun q => DiscAlgebra.extend (Φ q.1).1 q.2
  have hW_an : AnalyticAt ℂ W (0, 0) :=
    DiscAlgebra.analyticAt_extend_of_analyticAt (mem_ball_self hR)
      (((ContinuousLinearMap.fst ℂ (discAlgebra 0 R) (ℂ × ℂ)).analyticAt _).comp hΦ_an)
  have hW0_slice : ∀ s ∈ closedBall (0 : ℂ) R, W (0, s) = s := fun s hs => by
    simp [W, hΦ0, hs]
  have hW_deriv : deriv (fun s => W (0, s)) 0 = 1 := by
    have heq : (fun s => W (0, s)) =ᶠ[𝓝 0] id := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hR] with s hs using hW0_slice s hs
    rw [heq.deriv_eq, deriv_id]
  -- 3. Read off the normal form pointwise on `ball 0 R` from `cubicMap R (Φ β) = F(β, ·)`.
  refine ⟨fun β => (Φ β).2.1, fun β => (Φ β).2.2, W,
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (.snd ℂ (discAlgebra 0 R) (ℂ × ℂ))).analyticAt _).comp hΦ_an,
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (.snd ℂ (discAlgebra 0 R) (ℂ × ℂ))).analyticAt _).comp hΦ_an,
    hW_an, by simp [hΦ0], by simp [hΦ0], hW0_slice 0 (mem_closedBall_self hR.le), hW_deriv, ?_⟩
  filter_upwards [prod_mem_nhds hΦ_eq (ball_mem_nhds 0 hR)] with ⟨β, s⟩ ⟨hβ, hs_R⟩
  have hval := hβ ⟨s, ball_subset_closedBall hs_R⟩
  rw [cubicMap_apply_coe] at hval
  simpa [W, DiscAlgebra.extend_apply _ ⟨s, ball_subset_closedBall hs_R⟩] using hval.symm

end DiscAlgebraOperator

/-! ### The holomorphic cubic normal form -/

/-- Local coordinate $`e` in $`t` at {lean}`t₀` normalizing the slice
$`p(\alpha_0, t) - p(\alpha_0, t_0)` to $`s^3 / 3`. -/
private theorem exists_slice_cubic_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E × ℂ → ℂ} {α₀ : E} {t₀ : ℂ} (hp : AnalyticAt ℂ p (α₀, t₀))
    (h₁ : deriv (fun t => p (α₀, t)) t₀ = 0)
    (h₂ : deriv (deriv fun t => p (α₀, t)) t₀ = 0)
    (h₃ : deriv (deriv (deriv fun t => p (α₀, t))) t₀ ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, t₀ ∈ e.source ∧ e t₀ = 0 ∧
      AnalyticAt ℂ e t₀ ∧ AnalyticAt ℂ e.symm 0 ∧ deriv e t₀ ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), p (α₀, e.symm s) - p (α₀, t₀) = s ^ 3 / 3 := by
  have hp₀ : AnalyticAt ℂ (fun t => p (α₀, t)) t₀ := hp.curry_right
  have hp₀_sub : AnalyticAt ℂ (fun t => p (α₀, t) - p (α₀, t₀)) t₀ :=
    hp₀.sub analyticAt_const
  have ho₀ : analyticOrderAt (fun t => p (α₀, t) - p (α₀, t₀)) t₀ = 3 := by
    have hiter : ∀ k, 0 < k →
        iteratedDeriv k (fun t => p (α₀, t) - p (α₀, t₀)) t₀ =
          iteratedDeriv k (fun t => p (α₀, t)) t₀ :=
      fun k hk => by
        simpa only [sub_eq_add_neg, add_comm] using
          iteratedDeriv_const_add hk (-p (α₀, t₀)) (f := fun t => p (α₀, t))
    refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hp₀_sub).2 ⟨?_, ?_⟩
    · intro k hk
      interval_cases k
      · simp
      · rw [hiter 1 (by decide), iteratedDeriv_one]
        exact h₁
      · rw [hiter 2 (by decide), iteratedDeriv_succ', iteratedDeriv_one]
        exact h₂
    · rw [hiter 3 (by decide), iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
      exact h₃
  have hord : analyticOrderAt (fun z => (3 * (p (α₀, z) - p (α₀, t₀))) -
      (3 * (p (α₀, t₀) - p (α₀, t₀)))) t₀ = 3 := by
    classical
    simpa [ho₀] using analyticOrderAt_fun_const_mul hp₀_sub (3 : ℂ)
  obtain ⟨e, ht₀_src, he_t₀, -, he_an, he_symm_an, he_pow⟩ :=
    ((analyticAt_const (v := (3 : ℂ))).mul
      (hp₀.sub analyticAt_const)).exists_openPartialHomeomorph_sub_eq_pow
      (by norm_num : 0 < 3) hord univ_mem
  have h0_tgt : (0 : ℂ) ∈ e.target := he_t₀ ▸ e.map_source ht₀_src
  have he_deriv_ne : deriv e t₀ ≠ 0 := by
    have hinv := e.isInvertible_fderiv ht₀_src (he_an t₀ ht₀_src).differentiableAt
      (he_t₀ ▸ (he_symm_an 0 h0_tgt).differentiableAt)
    rwa [← toSpanSingleton_deriv, ContinuousLinearMap.isInvertible_toSpanSingleton_iff] at hinv
  refine ⟨e, ht₀_src, he_t₀, he_an t₀ ht₀_src, he_symm_an 0 h0_tgt, he_deriv_ne, ?_⟩
  filter_upwards [e.open_target.mem_nhds h0_tgt] with s hs
  have h := he_pow (e.symm s) (e.map_target hs)
  rw [e.right_inv hs] at h
  simp only [Pi.mul_apply, Pi.sub_apply] at h
  linear_combination (3⁻¹ : ℂ) * h

end TauCeti

namespace AnalyticAt

open TauCeti

/-- *The analytic Chester-Friedman-Ursell cubic normal form.* If
$`p : E \times \mathbb{C} \to \mathbb{C}` (with {lean}`E` a finite-dimensional complex normed space)
is analytic at $`(\alpha_0, t_0)` with $`\partial p/\partial t (\alpha_0, t_0) = 0`,
$`\partial^2 p/\partial t^2 (\alpha_0, t_0) = 0`, and
$`\partial^3 p/\partial t^3 (\alpha_0, t_0) \ne 0`, then there exist functions $`\zeta` and $`\eta`
analytic at {lean}`α₀` and $`w` analytic at $`(\alpha_0, t_0)` with $`\zeta(\alpha_0) = 0`,
$`\eta(\alpha_0) = p(\alpha_0, t_0)`, $`w(\alpha_0, t_0) = 0`,
$`\partial w/\partial t (\alpha_0, t_0) \ne 0`, and
$`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)` near
$`(\alpha_0, t_0)`. -/
theorem exists_cubic_normal_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {p : E × ℂ → ℂ} {α₀ : E} {t₀ : ℂ} (hp : AnalyticAt ℂ p (α₀, t₀))
    (h₁ : deriv (fun t => p (α₀, t)) t₀ = 0)
    (h₂ : deriv (deriv fun t => p (α₀, t)) t₀ = 0)
    (h₃ : deriv (deriv (deriv fun t => p (α₀, t))) t₀ ≠ 0) :
    ∃ ζ η : E → ℂ, ∃ w : E × ℂ → ℂ,
      AnalyticAt ℂ ζ α₀ ∧ AnalyticAt ℂ η α₀ ∧ AnalyticAt ℂ w (α₀, t₀) ∧
      ζ α₀ = 0 ∧ η α₀ = p (α₀, t₀) ∧ w (α₀, t₀) = 0 ∧
      deriv (fun t => w (α₀, t)) t₀ ≠ 0 ∧
      ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1 := by
  obtain ⟨e, ht₀_src, he_t₀, he_an, he_symm_an, he_deriv_ne, he_pow⟩ :=
    exists_slice_cubic_coord hp h₁ h₂ h₃
  have he_symm0 : e.symm 0 = t₀ := he_t₀ ▸ e.left_inv ht₀_src
  set F : E × ℂ → ℂ := fun q => p (α₀ + q.1, e.symm q.2) - p (α₀, t₀)
  have hF : AnalyticAt ℂ F (0, 0) :=
    (hp.comp_of_eq (((analyticAt_const (v := α₀)).add analyticAt_fst).prod
      (he_symm_an.comp_of_eq analyticAt_snd rfl)) (by simp [he_symm0])).sub analyticAt_const
  have hF0 : ∀ᶠ s in 𝓝 (0 : ℂ), F (0, s) = s ^ 3 / 3 := by simpa [F] using he_pow
  obtain ⟨ζ₀, η₀, W, hζ₀, hη₀, hW, hζ₀0, hη₀0, hW0, hW_deriv, hFeq⟩ :=
    exists_cubic_normal_form_of_normalized hF hF0
  set w : E × ℂ → ℂ := fun q => W (q.1 - α₀, e q.2)
  have hw_an : AnalyticAt ℂ w (α₀, t₀) :=
    hW.comp_of_eq ((analyticAt_fst.sub analyticAt_const).prod
      (he_an.comp_of_eq analyticAt_snd rfl)) (by simp [he_t₀])
  have hw_deriv : deriv (fun t => w (α₀, t)) t₀ ≠ 0 := by
    set gW : ℂ → ℂ := fun s => W (0, s)
    have hgW : DifferentiableAt ℂ gW (e t₀) :=
      he_t₀ ▸ hW.curry_right.differentiableAt
    have hd := (hgW.hasDerivAt.comp t₀ he_an.differentiableAt.hasDerivAt).deriv
    simp only [Function.comp_def, gW] at hd
    have heq : (fun t => w (α₀, t)) = fun t => W (0, e t) := by ext t; simp [w]
    rw [heq, hd, he_t₀, hW_deriv, one_mul]
    exact he_deriv_ne
  refine ⟨fun α => ζ₀ (α - α₀), fun α => η₀ (α - α₀) + p (α₀, t₀), w,
    hζ₀.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self α₀),
    (hη₀.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self α₀)).add analyticAt_const,
    hw_an, by simp [hζ₀0], by simp [hη₀0], by simp [w, he_t₀, hW0], hw_deriv, ?_⟩
  have hmap : ContinuousAt (fun q : E × ℂ => (q.1 - α₀, e q.2)) (α₀, t₀) :=
    (continuousAt_fst.sub continuousAt_const).prodMk
      (he_an.continuousAt.comp continuousAt_snd)
  have hnhds : ∀ᶠ q in 𝓝 (α₀, t₀),
      (q.1 - α₀, e q.2) ∈ {r | F r = W r ^ 3 / 3 - ζ₀ r.1 * W r + η₀ r.1} := by
    refine hmap.eventually ?_
    simpa [he_t₀] using hFeq
  filter_upwards [hnhds, prod_mem_nhds univ_mem (e.open_source.mem_nhds ht₀_src)]
    with ⟨α, t⟩ hq ⟨_, ht_src⟩
  dsimp [F] at hq
  rw [add_sub_cancel, e.left_inv ht_src] at hq
  dsimp [w]
  linear_combination hq

end AnalyticAt

namespace TauCeti

/-- *The Chester-Friedman-Ursell holomorphic cubic normal form* (DLMF 2.4.18). Let
$`p : E \times \mathbb{C} \to \mathbb{C}` (with {lean}`E` a finite-dimensional complex normed space)
be complex differentiable on a neighbourhood {lean}`U` of $`(\alpha_0, t_0)` with
$`\partial p/\partial t (\alpha_0, t_0) = 0`, $`\partial^2 p/\partial t^2 (\alpha_0, t_0) = 0`, and
$`\partial^3 p/\partial t^3 (\alpha_0, t_0) \ne 0`. Then there exist $`\zeta` and $`\eta` complex
differentiable near {lean}`α₀` and $`w` complex differentiable near $`(\alpha_0, t_0)` with
$`\zeta(\alpha_0) = 0`, $`\eta(\alpha_0) = p(\alpha_0, t_0)`, $`w(\alpha_0, t_0) = 0`,
$`\partial w/\partial t (\alpha_0, t_0) \ne 0`, and
$`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)` near
$`(\alpha_0, t_0)`. -/
theorem exists_cubic_normal_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {p : E × ℂ → ℂ} {U : Set (E × ℂ)} {α₀ : E} {t₀ : ℂ}
    (hU : U ∈ 𝓝 (α₀, t₀)) (hp : DifferentiableOn ℂ p U)
    (h₁ : deriv (fun t => p (α₀, t)) t₀ = 0)
    (h₂ : deriv (deriv fun t => p (α₀, t)) t₀ = 0)
    (h₃ : deriv (deriv (deriv fun t => p (α₀, t))) t₀ ≠ 0) :
    ∃ ζ η : E → ℂ, ∃ w : E × ℂ → ℂ,
      ζ α₀ = 0 ∧ η α₀ = p (α₀, t₀) ∧ w (α₀, t₀) = 0 ∧
      (∀ᶠ α in 𝓝 α₀, DifferentiableAt ℂ ζ α ∧ DifferentiableAt ℂ η α) ∧
      deriv (fun t => w (α₀, t)) t₀ ≠ 0 ∧
      ∀ᶠ q in 𝓝 (α₀, t₀),
        DifferentiableAt ℂ w q ∧ p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1 := by
  obtain ⟨ζ, η, w, hζ, hη, hw, hζ0, hη0, hw0, hdw, hpq⟩ :=
    (hp.analyticAt_of_finiteDimensional hU).exists_cubic_normal_form h₁ h₂ h₃
  refine ⟨ζ, η, w, hζ0, hη0, hw0, ?_, hdw, ?_⟩
  · filter_upwards [hζ.eventually_analyticAt, hη.eventually_analyticAt] with α hζα hηα
    exact ⟨hζα.differentiableAt, hηα.differentiableAt⟩
  · filter_upwards [hw.eventually_analyticAt, hpq] with q hwq heq
    exact ⟨hwq.differentiableAt, heq⟩

/-- Algebraic translation identity relating the depressed cubic $`w^3 / 3 - \zeta \cdot w + \eta`
(with $`w = u + a`) and DLMF's general cubic $`u^3 / 3 + a \cdot u^2 + b \cdot u + c` (DLMF 2.4.18),
over any field of characteristic $`\ne 3`. -/
theorem add_pow_three_div_three_sub_mul_add {K : Type*} [Field K] [NeZero (3 : K)]
    (u a b c : K) :
    (u + a) ^ 3 / 3 - (a ^ 2 - b) * (u + a) + (c - a * b + 2 * a ^ 3 / 3) =
      u ^ 3 / 3 + a * u ^ 2 + b * u + c := by
  have h3 : (3 : K) ≠ 0 := NeZero.ne 3
  field_simp [h3]
  ring

/-- *Translated cubic normal form* (DLMF 2.4.18). Given any holomorphic shift
$`a : E \to \mathbb{C}` near {lean}`α₀` (with {lean}`E` finite-dimensional over $`\mathbb{C}`),
translating $`w` by $`-a(\alpha)` writes $`p(\alpha, t)` in the form
$`u(\alpha, t)^3 / 3 + a(\alpha) \cdot u(\alpha, t)^2 + b(\alpha) \cdot u(\alpha, t) + c(\alpha)`.
-/
theorem exists_translated_cubic_normal_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {p : E × ℂ → ℂ} {U : Set (E × ℂ)} {a : E → ℂ}
    {α₀ : E} {t₀ : ℂ} (hU : U ∈ 𝓝 (α₀, t₀)) (hp : DifferentiableOn ℂ p U)
    (h₁ : deriv (fun t => p (α₀, t)) t₀ = 0)
    (h₂ : deriv (deriv fun t => p (α₀, t)) t₀ = 0)
    (h₃ : deriv (deriv (deriv fun t => p (α₀, t))) t₀ ≠ 0)
    (ha : ∀ᶠ α in 𝓝 α₀, DifferentiableAt ℂ a α) :
    ∃ b c : E → ℂ, ∃ u : E × ℂ → ℂ,
      b α₀ = a α₀ ^ 2 ∧ c α₀ = p (α₀, t₀) + a α₀ ^ 3 / 3 ∧ u (α₀, t₀) = -a α₀ ∧
      (∀ᶠ α in 𝓝 α₀, DifferentiableAt ℂ b α ∧ DifferentiableAt ℂ c α) ∧
      deriv (fun t => u (α₀, t)) t₀ ≠ 0 ∧
      ∀ᶠ q in 𝓝 (α₀, t₀),
        DifferentiableAt ℂ u q ∧
          p q = u q ^ 3 / 3 + a q.1 * u q ^ 2 + b q.1 * u q + c q.1 := by
  obtain ⟨ζ, η, w, hζ0, hη0, hw0, hζη, hdw, hw⟩ := exists_cubic_normal_form hU hp h₁ h₂ h₃
  refine ⟨fun α => a α ^ 2 - ζ α, fun α => η α - a α * ζ α + a α ^ 3 / 3,
    fun q => w q - a q.1, by simp [hζ0], by simp [hζ0, hη0], by simp [hw0], ?_,
    by simpa [deriv_sub_const] using hdw, ?_⟩
  · filter_upwards [ha, hζη] with α haα ⟨hζα, hηα⟩
    exact ⟨(haα.fun_pow 2).fun_sub hζα, by
      simpa only [div_eq_mul_inv] using
        (hηα.fun_sub (haα.fun_mul hζα)).fun_add ((haα.fun_pow 3).mul_const (3 : ℂ)⁻¹)⟩
  · filter_upwards [hw, continuousAt_fst.eventually ha] with q ⟨hwq, hpq⟩ haq
    refine ⟨hwq.sub (haq.comp q differentiableAt_fst), ?_⟩
    rw [hpq]
    ring

/-! ### Critical points, jet identities, and nondegeneracy -/

namespace CubicNormalForm

/-- Differentiating $`g(s) = u(s)^3 / 3 - \zeta \cdot u(s) + c` at {lean}`t` gives
{lean}`HasDerivAt g ((u t ^ 2 - ζ) * u') t` whenever {lean}`HasDerivAt u u' t`, over any
nontrivially normed field of characteristic $`\ne 3`. -/
theorem hasDerivAt_sq_sub_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)]
    {g u : 𝕜 → 𝕜} {t u' ζ c : 𝕜} (hu : HasDerivAt u u' t)
    (hgu : ∀ᶠ s in 𝓝 t, g s = u s ^ 3 / 3 - ζ * u s + c) :
    HasDerivAt g ((u t ^ 2 - ζ) * u') t := by
  have hd : HasDerivAt (fun s => u s ^ 3 / 3 - ζ * u s + c)
      (((3 : ℕ) * u t ^ (3 - 1) * u') / 3 - ζ * u') t :=
    (((hu.pow 3).div_const 3).sub (hu.const_mul ζ)).add_const c
  have hval : ((3 : ℕ) * u t ^ (3 - 1) * u') / 3 - ζ * u' = (u t ^ 2 - ζ) * u' := by
    push_cast; field_simp
  exact (hval ▸ hd).congr_of_eventuallyEq hgu

/-- Differentiating $`g(s) = u(s)^3 / 3 - \zeta \cdot u(s) + c` at {lean}`t` factors $`g'(t)` as
$`(u(t)^2 - \zeta) \cdot u'(t)`, over any nontrivially normed field of characteristic $`\ne 3`. -/
theorem deriv_eq_sq_sub_mul_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)]
    {g u : 𝕜 → 𝕜} {t ζ c : 𝕜} (hu : DifferentiableAt 𝕜 u t)
    (hgu : ∀ᶠ s in 𝓝 t, g s = u s ^ 3 / 3 - ζ * u s + c) :
    deriv g t = (u t ^ 2 - ζ) * deriv u t :=
  (hasDerivAt_sq_sub_mul hu.hasDerivAt hgu).deriv

/-- At any point where $`u'(t) \ne 0` and $`g(s) = u(s)^3 / 3 - \zeta \cdot u(s) + c` near
{lean}`t`, the critical-point equation $`g'(t) = 0` is equivalent to $`u(t)^2 = \zeta`. -/
theorem deriv_eq_zero_iff_sq_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)]
    {g u : 𝕜 → 𝕜} {t ζ c : 𝕜} (hdu : deriv u t ≠ 0)
    (hgu : ∀ᶠ s in 𝓝 t, g s = u s ^ 3 / 3 - ζ * u s + c) :
    deriv g t = 0 ↔ u t ^ 2 = ζ := by
  rw [deriv_eq_sq_sub_mul_deriv (differentiableAt_of_deriv_ne_zero hdu) hgu, mul_eq_zero,
    or_iff_left hdu, sub_eq_zero]

private theorem eventuallyEq_deriv_sq_sub_mul_deriv_of_tendsto {X 𝕜 : Type*} [TopologicalSpace X]
    [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)] {p w : X × 𝕜 → 𝕜} {ζ η : X → 𝕜}
    {α₀ : X} {t₀ : 𝕜} {l : Filter (X × 𝕜)} (hl : Tendsto id l (𝓝 (α₀, t₀)))
    (hw : ∀ᶠ q in l, DifferentiableAt 𝕜 (fun t => w (q.1, t)) q.2)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    (fun q : X × 𝕜 => deriv (fun t => p (q.1, t)) q.2) =ᶠ[l]
      fun q : X × 𝕜 => (w q ^ 2 - ζ q.1) * deriv (fun t => w (q.1, t)) q.2 := by
  filter_upwards [hw, hl.eventually hpw.eventually_nhds] with q hqw hqp
  exact deriv_eq_sq_sub_mul_deriv hqw
    (by simpa using (Continuous.prodMk_right q.1).continuousAt.eventually hqp)

/-- Near $`(\alpha_0, t_0)`, if $`t \mapsto w(\alpha, t)` is slice-differentiable on a neighbourhood
and $`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)` near
$`(\alpha_0, t_0)`, then
$`\partial p/\partial t (\alpha, t) = (w(\alpha, t)^2 - \zeta(\alpha)) \cdot \partial w/\partial t (\alpha, t)`
near $`(\alpha_0, t_0)`, over any nontrivially normed field of characteristic $`\ne 3`. -/
theorem eventuallyEq_deriv_sq_sub_mul_deriv {X 𝕜 : Type*} [TopologicalSpace X]
    [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)] {p w : X × 𝕜 → 𝕜} {ζ η : X → 𝕜}
    {α₀ : X} {t₀ : 𝕜}
    (hw : ∀ᶠ q in 𝓝 (α₀, t₀), DifferentiableAt 𝕜 (fun t => w (q.1, t)) q.2)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    (fun q : X × 𝕜 => deriv (fun t => p (q.1, t)) q.2) =ᶠ[𝓝 (α₀, t₀)]
      fun q : X × 𝕜 => (w q ^ 2 - ζ q.1) * deriv (fun t => w (q.1, t)) q.2 :=
  eventuallyEq_deriv_sq_sub_mul_deriv_of_tendsto tendsto_id hw hpw

/-- Near $`(\alpha_0, t_0)`, if $`\partial w/\partial t (\alpha, t) \ne 0` on a neighbourhood of
$`(\alpha_0, t_0)`, then critical points $`\partial p/\partial t (\alpha, t) = 0` of a cubic normal
form $`p = w^3 / 3 - \zeta \cdot w + \eta` correspond to the square roots
$`w(\alpha, t)^2 = \zeta(\alpha)`. -/
theorem eventually_deriv_eq_zero_iff_sq_eq {X 𝕜 : Type*} [TopologicalSpace X]
    [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)] {p w : X × 𝕜 → 𝕜} {ζ η : X → 𝕜}
    {α₀ : X} {t₀ : 𝕜}
    (hdw : ∀ᶠ q in 𝓝 (α₀, t₀), deriv (fun t => w (q.1, t)) q.2 ≠ 0)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    ∀ᶠ q in 𝓝 (α₀, t₀), deriv (fun t => p (q.1, t)) q.2 = 0 ↔ w q ^ 2 = ζ q.1 := by
  filter_upwards [hdw, eventuallyEq_deriv_sq_sub_mul_deriv
    (hdw.mono fun _ => differentiableAt_of_deriv_ne_zero) hpw] with q hq_ne hqp
  rw [hqp, mul_eq_zero, or_iff_left hq_ne, sub_eq_zero]

/-- *Local bijection between critical points and square roots.* Near $`(\alpha_0, t_0)` where
{lean}`w` is analytic with $`\partial w/\partial t (\alpha_0, t_0) \ne 0` and
$`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)`, there is an
analytic local inverse $`T` of {lean}`w` at {lean}`(α₀, w (α₀, t₀))` with
$`T (\alpha_0, w (\alpha_0, t_0)) = t_0`, together with neighbourhoods
$`U \in \mathcal{N} (\alpha_0, t_0)` and $`V \in \mathcal{N} (\alpha_0, w (\alpha_0, t_0))` on which
$`(\alpha, t) \mapsto (\alpha, w (\alpha, t))` and $`(\alpha, u) \mapsto (\alpha, T (\alpha, u))`
are mutually inverse ({name}`Set.InvOn`) and restrict to a bijection ({name}`Set.BijOn`) between the
critical locus $`\{q \in U \mid \partial p/\partial t \, (q) = 0\}` and the root locus
$`\{u \in V \mid u_2^2 = \zeta(u_1)\}`. -/
theorem exists_bijOn_deriv_eq_zero_sq_eq {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NeZero (3 : 𝕜)] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {p w : E × 𝕜 → 𝕜} {ζ η : E → 𝕜} {α₀ : E} {t₀ : 𝕜}
    (hw : AnalyticAt 𝕜 w (α₀, t₀)) (hdw : deriv (fun t => w (α₀, t)) t₀ ≠ 0)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    ∃ T : E × 𝕜 → 𝕜, ∃ U ∈ 𝓝 (α₀, t₀), ∃ V ∈ 𝓝 (α₀, w (α₀, t₀)),
      AnalyticAt 𝕜 T (α₀, w (α₀, t₀)) ∧ T (α₀, w (α₀, t₀)) = t₀ ∧
      Set.MapsTo (fun q : E × 𝕜 => (q.1, w q)) U V ∧
      Set.MapsTo (fun u : E × 𝕜 => (u.1, T u)) V U ∧
      Set.InvOn (fun u : E × 𝕜 => (u.1, T u)) (fun q : E × 𝕜 => (q.1, w q)) U V ∧
      Set.BijOn (fun q : E × 𝕜 => (q.1, w q))
        (U ∩ {q | deriv (fun t => p (q.1, t)) q.2 = 0}) (V ∩ {u | u.2 ^ 2 = ζ u.1}) := by
  have df : HasStrictFDerivAt w (fderiv 𝕜 w (α₀, t₀)) (α₀, t₀) := hw.hasStrictFDerivAt
  have hinv : (fderiv 𝕜 w (α₀, t₀) ∘L .inr 𝕜 E 𝕜).IsInvertible :=
    hw.differentiableAt.isInvertible_fderiv_comp_inr_iff.2 hdw
  have hS : {q : E × 𝕜 | deriv (fun t => p (q.1, t)) q.2 = 0 ↔ w q ^ 2 = ζ q.1} ∈ 𝓝 (α₀, t₀) :=
    eventually_deriv_eq_zero_iff_sq_eq (hw.deriv_snd.continuousAt.eventually_ne hdw) hpw
  obtain ⟨U, hU_mem, V, hV_mem, hU_sub, hV_maps, hinv_UV, hbij_UV⟩ :=
    df.exists_nhds_bijOn_jointImplicitFunctionOfProdDomain hinv hS
  have h2 : Set.MapsTo (fun q : E × 𝕜 => (q.1, w q))
      (U ∩ {q | deriv (fun t => p (q.1, t)) q.2 = 0}) {u | u.2 ^ 2 = ζ u.1} :=
    fun q ⟨hqU, hq_crit⟩ => (hU_sub hqU).1 hq_crit
  have h3 : U ∩ (fun q : E × 𝕜 => (q.1, w q)) ⁻¹' {u | u.2 ^ 2 = ζ u.1} ⊆
      U ∩ {q | deriv (fun t => p (q.1, t)) q.2 = 0} :=
    fun q ⟨hqU, hq_sq⟩ => ⟨hqU, (hU_sub hqU).2 hq_sq⟩
  have hbij := hbij_UV.inter_mapsTo h2 h3
  rw [← inter_assoc, inter_self] at hbij
  exact ⟨df.jointImplicitFunctionOfProdDomain hinv, U, hU_mem, V, hV_mem,
    df.analyticAt_jointImplicitFunctionOfProdDomain hinv hw,
    df.jointImplicitFunctionOfProdDomain_apply_self hinv,
    hbij_UV.mapsTo, hV_maps, hinv_UV, hbij⟩

/-- *Centered local bijection onto all square roots.* Under the hypotheses of
{name}`exists_bijOn_deriv_eq_zero_sq_eq`, if in addition {lean}`ζ` is continuous at {lean}`α₀`,
{lean}`ζ α₀ = 0`, and {lean}`w (α₀, t₀) = 0`, then there exist neighbourhoods
$`A \in \mathcal{N} \alpha_0` and $`W \in \mathcal{N} t_0` such that for every $`\alpha \in A`,
$`t \mapsto w (\alpha, t)` and $`u \mapsto T (\alpha, u)` are inverse ({name}`Set.InvOn`) and
$`t \mapsto w (\alpha, t)` restricts to a bijection ({name}`Set.BijOn`) between
$`\{t \in W \mid \partial p/\partial t (\alpha, t) = 0\}` and the full set
$`\{u \mid u^2 = \zeta \alpha\}` of square roots of $`\zeta \alpha`. -/
theorem exists_bijOn_deriv_eq_zero_sq_eq_of_eq_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NeZero (3 : 𝕜)] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {p w : E × 𝕜 → 𝕜} {ζ η : E → 𝕜} {α₀ : E} {t₀ : 𝕜}
    (hw : AnalyticAt 𝕜 w (α₀, t₀)) (hdw : deriv (fun t => w (α₀, t)) t₀ ≠ 0)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1)
    (hζc : ContinuousAt ζ α₀) (hζ0 : ζ α₀ = 0) (hw0 : w (α₀, t₀) = 0) :
    ∃ T : E × 𝕜 → 𝕜, ∃ A ∈ 𝓝 α₀, ∃ W ∈ 𝓝 t₀,
      AnalyticAt 𝕜 T (α₀, 0) ∧ T (α₀, 0) = t₀ ∧
      ∀ α ∈ A,
        Set.MapsTo (fun u : 𝕜 => T (α, u)) {u | u ^ 2 = ζ α} W ∧
        Set.InvOn (fun u : 𝕜 => T (α, u)) (fun t : 𝕜 => w (α, t)) W {u | u ^ 2 = ζ α} ∧
        Set.BijOn (fun t : 𝕜 => w (α, t))
          (W ∩ {t | deriv (fun s => p (α, s)) t = 0}) {u | u ^ 2 = ζ α} := by
  obtain ⟨T, U₀, hU₀, V₀, hV₀, hTa, hT0, _, _, hinvOn₀, hbij₁⟩ :=
    exists_bijOn_deriv_eq_zero_sq_eq hw hdw hpw
  have hbij₂ := hbij₁.symm (hinvOn₀.mono inter_subset_left inter_subset_left).symm
  rw [hw0] at hV₀ hTa hT0
  obtain ⟨A₀, hA₀, W, hW, hAW_sub⟩ := mem_nhds_prod_iff.1 hU₀
  have hV₁ : V₀ ∩ (fun u : E × 𝕜 => (u.1, T u)) ⁻¹' (A₀ ×ˢ W) ∈ 𝓝 (α₀, (0 : 𝕜)) :=
    inter_mem hV₀ ((continuousAt_fst.prodMk hTa.continuousAt).preimage_mem_nhds
      (by simpa [hT0] using prod_mem_nhds hA₀ hW))
  obtain ⟨A₁, hA₁, V₂, hV₂, hAV_sub⟩ := mem_nhds_prod_iff.1 hV₁
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1 hV₂
  have hζ_lt : ∀ᶠ α in 𝓝 α₀, ‖ζ α‖ < r ^ 2 :=
    (hζc.eventually (by rw [hζ0]; exact ball_mem_nhds (0 : 𝕜) (sq_pos_of_pos hr))).mono
      fun _ h => by simpa [mem_ball_zero_iff] using h
  have hball {α : E} {u : 𝕜} (hα : ‖ζ α‖ < r ^ 2) (hu : u ^ 2 = ζ α) : u ∈ ball (0 : 𝕜) r := by
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (by rwa [← norm_pow, hu])
  refine ⟨T, A₀ ∩ A₁ ∩ {α | ‖ζ α‖ < r ^ 2}, inter_mem (inter_mem hA₀ hA₁) hζ_lt, W, hW,
    hTa, hT0, fun α hα => ?_⟩
  have hT_maps : Set.MapsTo (fun u : 𝕜 => T (α, u)) {u | u ^ 2 = ζ α} W := fun u hu =>
    (hAV_sub (Set.mk_mem_prod hα.1.2 (hr_ball (hball hα.2 hu)))).2.2
  have hinv_W : Set.InvOn (fun u : 𝕜 => T (α, u)) (fun t : 𝕜 => w (α, t)) W {u | u ^ 2 = ζ α} :=
    ⟨fun t ht => by simpa using congrArg Prod.snd (hinvOn₀.1 (hAW_sub (Set.mk_mem_prod hα.1.1 ht))),
      fun u hu => by
        simpa using congrArg Prod.snd
          (hinvOn₀.2 (hAV_sub (Set.mk_mem_prod hα.1.2 (hr_ball (hball hα.2 hu)))).1)⟩
  have hmaps₁ : Set.MapsTo (fun t : 𝕜 => w (α, t))
      (W ∩ {t | deriv (fun s => p (α, s)) t = 0}) {u | u ^ 2 = ζ α} := fun t ht =>
    (hbij₁.mapsTo ⟨hAW_sub ⟨hα.1.1, ht.1⟩, ht.2⟩).2
  have hmaps₂ : Set.MapsTo (fun u : 𝕜 => T (α, u))
      {u | u ^ 2 = ζ α} (W ∩ {t | deriv (fun s => p (α, s)) t = 0}) := fun u hu =>
    have huV₁ := hAV_sub (Set.mk_mem_prod hα.1.2 (hr_ball (hball hα.2 hu)))
    ⟨huV₁.2.2, (hbij₂.mapsTo ⟨huV₁.1, hu⟩).2⟩
  exact ⟨hT_maps, hinv_W, (hinv_W.mono inter_subset_left Subset.rfl).bijOn hmaps₁ hmaps₂⟩

/-- For a one-variable germ $`g(t) = u(t)^3 / 3 + c` with {lean}`u` twice continuously
differentiable at {lean}`t₀` and $`u(t_0) = 0`, {lean}`deriv (deriv g)` has derivative
$`2 \cdot u'(t_0)^3` at {lean}`t₀`, over any nontrivially normed field of characteristic $`\ne 3`.
-/
theorem hasDerivAt_deriv_deriv_two_mul_deriv_pow_three {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] {g u : 𝕜 → 𝕜} {t₀ c : 𝕜}
    (hu0 : u t₀ = 0) (hu : ContDiffAt 𝕜 2 u t₀)
    (hgu : ∀ᶠ t in 𝓝 t₀, g t = u t ^ 3 / 3 + c) :
    HasDerivAt (deriv (deriv g)) (2 * deriv u t₀ ^ 3) t₀ := by
  have hu1 : ContDiffAt 𝕜 1 (deriv u) t₀ := hu.derivWithin (by norm_num)
  have hu2 : ContDiffAt 𝕜 0 (deriv (deriv u)) t₀ := hu1.derivWithin (by norm_num)
  have hu_ev : ∀ᶠ t in 𝓝 t₀, ContDiffAt 𝕜 2 u t := hu.eventually (by simp)
  have hd₁ : deriv g =ᶠ[𝓝 t₀] fun t => u t ^ 2 * deriv u t := by
    filter_upwards [hgu.eventually_nhds, hu_ev] with t ht hut
    simpa using deriv_eq_sq_sub_mul_deriv (ζ := 0) (hut.differentiableAt (by norm_num))
      (by simpa using ht)
  have hd₂ : deriv (deriv g) =ᶠ[𝓝 t₀]
      fun t => 2 * u t * deriv u t ^ 2 + u t ^ 2 * deriv (deriv u) t := by
    filter_upwards [hd₁.eventually_nhds, hu_ev] with t ht hut
    rw [Filter.EventuallyEq.deriv_eq ht]
    have hu't : DifferentiableAt 𝕜 (deriv u) t :=
      (hut.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 : HasDerivAt (fun s => u s ^ 2) ((2 : ℕ) * u t ^ (2 - 1) * deriv u t) t :=
      (hut.differentiableAt (by norm_num)).hasDerivAt.pow 2
    rw [(h1.fun_mul hu't.hasDerivAt).deriv]
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring
  have h_left : HasDerivAt (fun t => 2 * u t * deriv u t ^ 2) (2 * deriv u t₀ ^ 3) t₀ := by
    have hu0_d : HasDerivAt u (deriv u t₀) t₀ := (hu.differentiableAt (by norm_num)).hasDerivAt
    have hu1_d : HasDerivAt (deriv u) (deriv (deriv u) t₀) t₀ :=
      (hu1.differentiableAt (by norm_num)).hasDerivAt
    have h := (hu0_d.const_mul 2).fun_mul (hu1_d.fun_pow 2)
    have hval : 2 * deriv u t₀ * deriv u t₀ ^ 2 +
        2 * u t₀ * ((2 : ℕ) * deriv u t₀ ^ (2 - 1) * deriv (deriv u) t₀) =
        2 * deriv u t₀ ^ 3 := by
      rw [hu0]; ring
    rwa [hval] at h
  -- Only `C²` regularity of `u` is assumed, so we avoid differentiating `deriv (deriv u)` at `t₀`.
  have h_right : HasDerivAt (fun t => u t ^ 2 * deriv (deriv u) t) 0 t₀ := by
    have h := ((hu.differentiableAt (by norm_num)).hasDerivAt.pow 2).smul_of_eq_zero
      hu2.continuousAt (by simp [hu0])
    simpa [hu0] using h
  simpa [add_zero] using (h_left.fun_add h_right).congr_of_eventuallyEq hd₂

/-- For a one-variable germ $`g(t) = u(t)^3 / 3 + c` with {lean}`u` twice continuously
differentiable at {lean}`t₀` and $`u(t_0) = 0`, the third derivative of {lean}`g` at {lean}`t₀` is
$`2 \cdot u'(t_0)^3`, over any nontrivially normed field of characteristic $`\ne 3`. -/
theorem deriv_deriv_deriv_eq_two_mul_deriv_pow_three {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] {g u : 𝕜 → 𝕜} {t₀ c : 𝕜}
    (hu0 : u t₀ = 0) (hu : ContDiffAt 𝕜 2 u t₀)
    (hgu : ∀ᶠ t in 𝓝 t₀, g t = u t ^ 3 / 3 + c) :
    deriv (deriv (deriv g)) t₀ = 2 * deriv u t₀ ^ 3 :=
  (hasDerivAt_deriv_deriv_two_mul_deriv_pow_three hu0 hu hgu).deriv

/-- Along $`t = t_0`, $`\partial p/\partial t (\alpha, t_0)` agrees near {lean}`α₀` with
$`(w(\alpha, t_0)^2 - \zeta(\alpha)) \cdot \partial w/\partial t (\alpha, t_0)`, for any parameter
space {lean}`X`. -/
private theorem eventuallyEq_deriv_snd_slice {X 𝕜 : Type*} [TopologicalSpace X]
    [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)] {p w : X × 𝕜 → 𝕜} {ζ η : X → 𝕜}
    {α₀ : X} {t₀ : 𝕜}
    (hw : ∀ᶠ α in 𝓝 α₀, DifferentiableAt 𝕜 (fun t => w (α, t)) t₀)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    (fun α => deriv (fun t => p (α, t)) t₀) =ᶠ[𝓝 α₀]
      fun α => (w (α, t₀) ^ 2 - ζ α) * deriv (fun t => w (α, t)) t₀ :=
  eventuallyEq_deriv_sq_sub_mul_deriv_of_tendsto
    (l := Filter.map (fun α => (α, t₀)) (𝓝 α₀))
    (Continuous.prodMk_left t₀).continuousAt.tendsto hw hpw

/-- *Mixed-derivative {name}`HasFDerivAt` identity for the cubic normal form.* For any cubic normal
form $`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)` with
parameter space {lean}`E` over a nontrivially normed field {lean}`𝕜` of characteristic $`\ne 3`,
where $`t \mapsto w(\alpha, t)` is differentiable at {lean}`t₀` for $`\alpha` near {lean}`α₀`,
$`\alpha \mapsto w(\alpha, t_0)` is differentiable at {lean}`α₀`,
$`\alpha \mapsto \partial w/\partial t (\alpha, t_0)` is continuous at {lean}`α₀`,
$`\zeta(\alpha_0) = 0`, $`w(\alpha_0, t_0) = 0`, and {lean}`HasFDerivAt ζ ζ' α₀`, the slice
$`\alpha \mapsto \partial p/\partial t (\alpha, t_0)` is differentiable at {lean}`α₀` with Fréchet
derivative $`-(\partial w/\partial t (\alpha_0, t_0)) \cdot \zeta'`. -/
theorem hasFDerivAt_deriv_neg_deriv_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p w : E × 𝕜 → 𝕜} {ζ η : E → 𝕜} {α₀ : E} {t₀ : 𝕜} {ζ' : E →L[𝕜] 𝕜}
    (hζ0 : ζ α₀ = 0) (hw0 : w (α₀, t₀) = 0) (hζ : HasFDerivAt ζ ζ' α₀)
    (hw : ∀ᶠ α in 𝓝 α₀, DifferentiableAt 𝕜 (fun t => w (α, t)) t₀)
    (hw_fst : DifferentiableAt 𝕜 (fun α => w (α, t₀)) α₀)
    (hdw_fst : ContinuousAt (fun α => deriv (fun t => w (α, t)) t₀) α₀)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    HasFDerivAt (fun α => deriv (fun t => p (α, t)) t₀)
      (-(deriv (fun t => w (α₀, t)) t₀) • ζ') α₀ := by
  have hh' : HasFDerivAt (fun α => w (α, t₀) ^ 2) (0 : E →L[𝕜] 𝕜) α₀ := by
    refine (hw_fst.hasFDerivAt.pow 2).congr_fderiv ?_
    ext x
    simp [hw0]
  have hprod : HasFDerivAt
      (fun α => (w (α, t₀) ^ 2 - ζ α) * deriv (fun t => w (α, t)) t₀)
      (-(deriv (fun t => w (α₀, t)) t₀) • ζ') α₀ := by
    refine ((hh'.fun_sub hζ).smul_of_eq_zero hdw_fst (by simp [hw0, hζ0])).congr_fderiv ?_
    ext x
    simp [mul_comm]
  exact hprod.congr_of_eventuallyEq (eventuallyEq_deriv_snd_slice hw hpw)

/-- *Mixed-derivative {name}`fderiv` identity for the cubic normal form.* Under the regularity
hypotheses of {name}`hasFDerivAt_deriv_neg_deriv_smul` with
$`\partial w/\partial t (\alpha_0, t_0) \ne 0`, one has
$`\operatorname{fderiv}(\mathbb{k}, \alpha \mapsto \partial p/\partial t (\alpha, t_0), \alpha_0) = -(\partial w/\partial t (\alpha_0, t_0)) \cdot \operatorname{fderiv}(\mathbb{k}, \zeta, \alpha_0)`
as totalized {name}`fderiv` values (requiring no differentiability or continuity hypothesis on
{lean}`ζ`). -/
theorem fderiv_deriv_eq_neg_deriv_smul_fderiv {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p w : E × 𝕜 → 𝕜} {ζ η : E → 𝕜} {α₀ : E} {t₀ : 𝕜}
    (hζ0 : ζ α₀ = 0) (hw0 : w (α₀, t₀) = 0)
    (hdw : deriv (fun t => w (α₀, t)) t₀ ≠ 0)
    (hw : ∀ᶠ α in 𝓝 α₀, DifferentiableAt 𝕜 (fun t => w (α, t)) t₀)
    (hw_fst : DifferentiableAt 𝕜 (fun α => w (α, t₀)) α₀)
    (hdw_fst : ContinuousAt (fun α => deriv (fun t => w (α, t)) t₀) α₀)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    fderiv 𝕜 (fun α => deriv (fun t => p (α, t)) t₀) α₀ =
      -(deriv (fun t => w (α₀, t)) t₀) • fderiv 𝕜 ζ α₀ := by
  by_cases hζd : DifferentiableAt 𝕜 ζ α₀
  · exact (hasFDerivAt_deriv_neg_deriv_smul hζ0 hw0 hζd.hasFDerivAt hw hw_fst hdw_fst hpw).fderiv
  have hh : DifferentiableAt 𝕜 (fun α => w (α, t₀) ^ 2) α₀ := hw_fst.pow 2
  rw [(eventuallyEq_deriv_snd_slice hw hpw).fderiv_eq]
  have hnot : ¬DifferentiableAt 𝕜
      (fun α => (w (α, t₀) ^ 2 - ζ α) * deriv (fun t => w (α, t)) t₀) α₀ := fun hfd => by
    have hmul : DifferentiableAt 𝕜
        (fun α => ((w (α, t₀) ^ 2 - ζ α) * deriv (fun t => w (α, t)) t₀) *
          (deriv (fun t => w (α, t)) t₀)⁻¹) α₀ :=
      (hfd.hasFDerivAt.smul_of_eq_zero (hdw_fst.inv₀ hdw) (by simp [hw0, hζ0])).differentiableAt
    have hζ_eq : ζ =ᶠ[𝓝 α₀] fun α =>
        w (α, t₀) ^ 2 - ((w (α, t₀) ^ 2 - ζ α) * deriv (fun t => w (α, t)) t₀) *
          (deriv (fun t => w (α, t)) t₀)⁻¹ :=
      (hdw_fst.eventually_ne hdw).mono fun α hgα => by
        dsimp only
        rw [mul_assoc, mul_inv_cancel₀ hgα, mul_one, sub_sub_cancel]
    exact hζd ((hh.fun_sub hmul).congr_of_eventuallyEq hζ_eq)
  rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hζd]
  ext x
  simp

/-- *Multivariate nondegeneracy criterion.* In any cubic normal form
$`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)` over a normed
space {lean}`E` and nontrivially normed field {lean}`𝕜` of characteristic $`\ne 3`, where
$`t \mapsto w(\alpha, t)` is differentiable at {lean}`t₀` for $`\alpha` near {lean}`α₀`,
$`\alpha \mapsto w(\alpha, t_0)` is differentiable at {lean}`α₀`,
$`\alpha \mapsto \partial w/\partial t (\alpha, t_0)` is continuous at {lean}`α₀`,
$`\zeta(\alpha_0) = 0`, $`w(\alpha_0, t_0) = 0`, and $`\partial w/\partial t (\alpha_0, t_0) \ne 0`,
one has {lean}`fderiv 𝕜 ζ α₀ ≠ 0` if and only if
$`\operatorname{fderiv}(\mathbb{k}, \alpha \mapsto \partial p/\partial t (\alpha, t_0), \alpha_0) \ne 0`.
-/
theorem fderiv_ne_zero_iff_fderiv_deriv_ne_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p w : E × 𝕜 → 𝕜} {ζ η : E → 𝕜} {α₀ : E} {t₀ : 𝕜}
    (hζ0 : ζ α₀ = 0) (hw0 : w (α₀, t₀) = 0)
    (hdw : deriv (fun t => w (α₀, t)) t₀ ≠ 0)
    (hw : ∀ᶠ α in 𝓝 α₀, DifferentiableAt 𝕜 (fun t => w (α, t)) t₀)
    (hw_fst : DifferentiableAt 𝕜 (fun α => w (α, t₀)) α₀)
    (hdw_fst : ContinuousAt (fun α => deriv (fun t => w (α, t)) t₀) α₀)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    fderiv 𝕜 ζ α₀ ≠ 0 ↔ fderiv 𝕜 (fun α => deriv (fun t => p (α, t)) t₀) α₀ ≠ 0 := by
  rw [fderiv_deriv_eq_neg_deriv_smul_fderiv hζ0 hw0 hdw hw hw_fst hdw_fst hpw]
  have h : -(deriv (fun t => w (α₀, t)) t₀) • fderiv 𝕜 ζ α₀ = 0 ↔ fderiv 𝕜 ζ α₀ = 0 := by
    simp [ContinuousLinearMap.ext_iff, hdw]
  exact h.not.symm

/-- *Mixed-derivative {name}`HasDerivAt` identity for the cubic normal form.* Specialization of
{name}`hasFDerivAt_deriv_neg_deriv_smul` to a one-dimensional parameter $`E = \mathbb{k}`: when
{lean}`HasDerivAt ζ ζ' α₀`, the slice $`\alpha \mapsto \partial p/\partial t (\alpha, t_0)` has
derivative $`-\zeta' \cdot \partial w/\partial t(\alpha_0, t_0)` at {lean}`α₀`. -/
theorem hasDerivAt_deriv_neg_mul_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)]
    {p w : 𝕜 × 𝕜 → 𝕜} {ζ η : 𝕜 → 𝕜} {α₀ t₀ ζ' : 𝕜}
    (hζ0 : ζ α₀ = 0) (hw0 : w (α₀, t₀) = 0) (hζ : HasDerivAt ζ ζ' α₀)
    (hw : ∀ᶠ α in 𝓝 α₀, DifferentiableAt 𝕜 (fun t => w (α, t)) t₀)
    (hw_fst : DifferentiableAt 𝕜 (fun α => w (α, t₀)) α₀)
    (hdw_fst : ContinuousAt (fun α => deriv (fun t => w (α, t)) t₀) α₀)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    HasDerivAt (fun α => deriv (fun t => p (α, t)) t₀)
      (-ζ' * deriv (fun t => w (α₀, t)) t₀) α₀ := by
  have h :=
    (hasFDerivAt_deriv_neg_deriv_smul hζ0 hw0 hζ.hasFDerivAt hw hw_fst hdw_fst hpw).hasDerivAt
  simpa [mul_comm] using h

/-- *Mixed-derivative {name}`deriv` identity for the cubic normal form.* Specialization of
{name}`fderiv_deriv_eq_neg_deriv_smul_fderiv` to a one-dimensional parameter $`E = \mathbb{k}`: when
$`\partial w/\partial t (\alpha_0, t_0) \ne 0`,
$`\partial^2 p/\partial \alpha \partial t (\alpha_0, t_0) = -\zeta'(\alpha_0) \cdot \partial w/\partial t (\alpha_0, t_0)`
(requiring no continuity or differentiability hypothesis on {lean}`ζ`). See
{name}`hasDerivAt_deriv_neg_mul_deriv` for the {name}`HasDerivAt` form when {lean}`ζ` is
differentiable. -/
theorem deriv_deriv_eq_neg_deriv_mul_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] {p w : 𝕜 × 𝕜 → 𝕜} {ζ η : 𝕜 → 𝕜} {α₀ t₀ : 𝕜}
    (hζ0 : ζ α₀ = 0) (hw0 : w (α₀, t₀) = 0)
    (hdw : deriv (fun t => w (α₀, t)) t₀ ≠ 0)
    (hw : ∀ᶠ α in 𝓝 α₀, DifferentiableAt 𝕜 (fun t => w (α, t)) t₀)
    (hw_fst : DifferentiableAt 𝕜 (fun α => w (α, t₀)) α₀)
    (hdw_fst : ContinuousAt (fun α => deriv (fun t => w (α, t)) t₀) α₀)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    deriv (fun α => deriv (fun t => p (α, t)) t₀) α₀ =
      -deriv ζ α₀ * deriv (fun t => w (α₀, t)) t₀ := by
  have h := congrArg (fun L : 𝕜 →L[𝕜] 𝕜 => L 1)
    (fderiv_deriv_eq_neg_deriv_smul_fderiv hζ0 hw0 hdw hw hw_fst hdw_fst hpw)
  simpa [fderiv_apply_one_eq_deriv, mul_comm] using h

/-- *Nondegeneracy criterion for square-root coalescence.* In any cubic normal form
$`p(\alpha, t) = w(\alpha, t)^3 / 3 - \zeta(\alpha) \cdot w(\alpha, t) + \eta(\alpha)` over a
nontrivially normed field of characteristic $`\ne 3`, where $`t \mapsto w(\alpha, t)` is
differentiable at {lean}`t₀` for $`\alpha` near {lean}`α₀`, $`\alpha \mapsto w(\alpha, t_0)` is
differentiable at {lean}`α₀`, $`\alpha \mapsto \partial w/\partial t (\alpha, t_0)` is continuous at
{lean}`α₀`, $`\zeta(\alpha_0) = 0`, $`w(\alpha_0, t_0) = 0`, and
$`\partial w/\partial t (\alpha_0, t_0) \ne 0`, one has $`\zeta'(\alpha_0) \ne 0` if and only if
$`\partial^2 p/\partial \alpha \partial t (\alpha_0, t_0) \ne 0`. -/
theorem deriv_ne_zero_iff_deriv_deriv_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (3 : 𝕜)] {p w : 𝕜 × 𝕜 → 𝕜} {ζ η : 𝕜 → 𝕜} {α₀ t₀ : 𝕜}
    (hζ0 : ζ α₀ = 0) (hw0 : w (α₀, t₀) = 0)
    (hdw : deriv (fun t => w (α₀, t)) t₀ ≠ 0)
    (hw : ∀ᶠ α in 𝓝 α₀, DifferentiableAt 𝕜 (fun t => w (α, t)) t₀)
    (hw_fst : DifferentiableAt 𝕜 (fun α => w (α, t₀)) α₀)
    (hdw_fst : ContinuousAt (fun α => deriv (fun t => w (α, t)) t₀) α₀)
    (hpw : ∀ᶠ q in 𝓝 (α₀, t₀), p q = w q ^ 3 / 3 - ζ q.1 * w q + η q.1) :
    deriv ζ α₀ ≠ 0 ↔ deriv (fun α => deriv (fun t => p (α, t)) t₀) α₀ ≠ 0 := by
  rw [deriv_deriv_eq_neg_deriv_mul_deriv hζ0 hw0 hdw hw hw_fst hdw_fst hpw,
    mul_ne_zero_iff, neg_ne_zero]
  exact ⟨fun hne => ⟨hne, hdw⟩, fun hne => hne.1⟩

end CubicNormalForm

/-! ### Canonical and degenerate coalescing critical-point examples -/

-- For the canonical Airy potential `p(α, t) = t ^ 3 / 3 - α * t`, the critical points satisfy
-- `t ^ 2 = α`, coalescing at rate `√α` as `α → 0`.
example {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)] (α t : 𝕜) :
    deriv (fun s : 𝕜 => s ^ 3 / 3 - α * s) t = 0 ↔ t ^ 2 = α :=
  CubicNormalForm.deriv_eq_zero_iff_sq_eq (u := id) (c := 0) (by simp) (.of_forall fun _ => by simp)

-- The canonical Airy potential `p(α, t) = t ^ 3 / 3 - α * t` has nonvanishing mixed derivative
-- `∂²p/∂α∂t (0, 0) = -1`.
example {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)] :
    deriv (fun α : 𝕜 => deriv (fun t : 𝕜 => t ^ 3 / 3 - α * t) 0) 0 = -1 := by
  have h := CubicNormalForm.deriv_deriv_eq_neg_deriv_mul_deriv
    (p := fun q : 𝕜 × 𝕜 => q.2 ^ 3 / 3 - q.1 * q.2) (w := Prod.snd) (ζ := id) (η := 0)
    rfl rfl (by simp) (.of_forall fun _ => differentiableAt_id) (differentiableAt_const _)
    (by simp [continuousAt_const]) (.of_forall fun _ => by simp)
  simpa using h

-- For `p(α, t) = t ^ 3 / 3 + α ^ 2 * t`, the mixed derivative `∂²p/∂α∂t` vanishes at `(0, 0)`,
-- so any cubic normal form has `ζ'(0) = 0`.
example {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NeZero (3 : 𝕜)] :
    deriv (fun α : 𝕜 => deriv (fun t : 𝕜 => t ^ 3 / 3 + α ^ 2 * t) 0) 0 = 0 := by
  have h := CubicNormalForm.deriv_deriv_eq_neg_deriv_mul_deriv
    (p := fun q : 𝕜 × 𝕜 => q.2 ^ 3 / 3 + q.1 ^ 2 * q.2) (w := Prod.snd)
    (ζ := fun α => -(α ^ 2)) (η := 0) (α₀ := 0) (t₀ := 0)
    (by simp) rfl (by simp) (.of_forall fun _ => differentiableAt_id)
    (differentiableAt_const _) (by simp [continuousAt_const]) (.of_forall fun _ => by simp)
  simpa using h

-- For `p(α, t) = t ^ 3 / 3 + α ^ 2 * t`, the critical points are `t = ±i * α`, coalescing
-- linearly in `α` rather than at rate `√α`.
example (α t : ℂ) :
    deriv (fun s : ℂ => s ^ 3 / 3 + α ^ 2 * s) t = 0 ↔
      t = Complex.I * α ∨ t = -(Complex.I * α) := by
  have h := CubicNormalForm.deriv_eq_zero_iff_sq_eq (u := id) (ζ := -(α ^ 2)) (c := 0)
    (g := fun s : ℂ => s ^ 3 / 3 + α ^ 2 * s) (t := t) (by simp)
    (.of_forall fun _ => by simp)
  have hsq : -(α ^ 2) = (Complex.I * α) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [h, id_eq, hsq, sq_eq_sq_iff_eq_or_eq_neg]

end TauCeti
