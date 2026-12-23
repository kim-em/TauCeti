/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.HermitianBarrier
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
import scripts.DocRoles

set_option doc.verso true

/-!
# The gradient term of the Hermitian barrier at solutions of the Dirac equation

Let $`V` be flat four-space with a constant orthogonal complex structure $`J` and Kähler form
$`\omega`, let $`u_0` be a constant unit spinor in the canonical eigenspace,
$`P_{\alpha} u_0 = u_0`, and let the real curvature $`F = -db` of a connection $`d + i b` satisfy
Taubes's curvature equation $`F + \star F = (r / 4) \omega - q(\Psi) - \eta` for the spinor
$`\Psi = \sqrt{r} (\alpha u_0 + \beta)`, with $`\beta` in the complementary eigenspace,
$`P_{\alpha} \beta = 0`. If $`\Psi` solves the flat Dirac equation, the Hermitian part
$`B(v, v) = F(v, J v)` of the curvature satisfies the barrier identity

$`\Delta (B(v, v)) = (|\Psi|^2 / 2) B(v, v) + \operatorname{Im} \langle \nabla_{J v} \Psi, \nabla_v \Psi \rangle + (d \delta \eta)(v, J v)`

({name}`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_of_flatDirac_eq_zero`), and the
minimum principle bounds $`B` from below as soon as the gradient term and the forcing term are
bounded above
({name (full := TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero)}`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero`,
in the namespace TauCeti.SeibergWitten). This file bounds the gradient term by the covariant
derivative of $`\beta`.

*The splitting.* The covariant derivative of $`\Psi` is
$`\sqrt{r} ((\nabla_w \alpha) u_0 + \nabla_w \beta)`, and $`\nabla_w \beta` stays in the
complementary eigenspace, which is orthogonal to $`u_0`. So the cross terms drop out, and with
$`\theta = \bar\partial_a \alpha (v)` and $`\partial_a \alpha (v) = \nabla_v \alpha - \theta`,

$`\operatorname{Im} \langle \nabla_{J v} \Psi, \nabla_v \Psi \rangle = r (|\theta|^2 - |\partial_a \alpha (v)|^2) + r \operatorname{Im} \langle \nabla_{J v} \beta, \nabla_v \beta \rangle`

({forward}`TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_eq`). No Dirac equation is
used here. On the canonical line, $`\beta = 0` and $`\theta = 0`, this is the gradient term
$`-r |\nabla_v \alpha|^2` of the barrier identity for flat limits.

*The bound.* The Dirac equation bounds $`\bar\partial_a \alpha` by the covariant derivative of
$`\beta`, $`\|\bar\partial_a \alpha\| \le |\nabla \beta|` with
$`|\nabla \beta|^2 = \sum_k |\nabla_{e_k} \beta|^2`
({name}`TauCeti.SeibergWitten.norm_mul_norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero`). Since
$`u_0` is constant, this estimate applies in any orthonormal basis, with no rank assumption on the
positive half-spinors. As $`J` is an isometry, both $`|\theta|^2` and
$`\operatorname{Im} \langle \nabla_{J v} \beta, \nabla_v \beta \rangle` are bounded above by
$`|\nabla \beta|^2 |v|^2`. Hence

$`\operatorname{Im} \langle \nabla_{J v} \Psi, \nabla_v \Psi \rangle \le -r |\partial_a \alpha (v)|^2 + 2 r |\nabla \beta|^2 |v|^2`

({forward}`TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero`):
the gradient term is negative up to a multiple of $`r |\nabla \beta|^2`, the quantity that Taubes's
coarse gradient bound $`|\nabla_a \alpha|^2 + r |\nabla \beta|^2 \le C r w_+ + C` controls.

*The lower bound.* Consequently, over a compact set $`K` in a ball of radius $`R_0`, if
$`2 r |\nabla \beta|^2 + (d \delta \eta)(v, J v) \le k` for unit vectors $`v` and $`B \ge m` on the
frontier of $`K`, then $`B(v, v) \ge (\min(m, 0) - k R_0^2 / 8) |v|^2` on $`K`, the zeros of
$`\alpha` included
({forward (full := TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le)}`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le`,
in the namespace TauCeti.SeibergWitten). Through the least eigenvalue
$`\langle \omega, F \rangle / 2 - |F^-| / \sqrt{2}` of $`B` this gives Taubes's refined bound on the
anti-self-dual curvature,
$`|F^-| \le (r / (4 \sqrt{2})) (w_+ + |\beta|^2) + |\eta| / 2 + \sqrt{2} (k R_0^2 / 8 - \min(m, 0))`,
$`w_+ = \max(1 - |\alpha|^2, 0)`
({forward}`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_sum_norm_covariantDeriv_sq_le`).

As in {module}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.HermitianBarrier`, the model is
flat: $`J` and $`u_0` are constant and there is no background curvature.

## Main results

* {forward}`TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_eq`: the splitting of the
  gradient term along the canonical line and its complement.
* {forward}`TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero`:
  the bound
  $`\operatorname{Im} \langle \nabla_{J v} \Psi, \nabla_v \Psi \rangle \le -r |\partial_a \alpha (v)|^2 + 2 r |\nabla \beta|^2 |v|^2`
  at solutions of the Dirac equation.
* {forward (full := TauCeti.SeibergWitten.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le)}`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le`,
  in TauCeti.SeibergWitten: the lower bound on the Hermitian part of the curvature from a bound on
  $`2 r |\nabla \beta|^2` and the forcing.
* {forward}`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_sum_norm_covariantDeriv_sq_le`: the
  resulting refined bound on the anti-self-dual curvature.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Proposition 3.4, the refined curvature
  estimate).
-/

public section

open CliffordAlgebra Module Complex Filter Metric InnerProductSpace Laplacian
open scoped RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [hV : Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {u₀ : positiveHalfSpinors o ρ}
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {β : V → positiveHalfSpinors o ρ} {r : ℝ}

/-! ### The splitting of the gradient term -/

/-- The covariant derivative of $`\Psi = \sqrt{r} (\alpha u_0 + \beta)` is
$`\sqrt{r} ((\nabla_w \alpha) u_0 + \nabla_w \beta)`. -/
private theorem covariantDeriv_sqrt_smul_add_apply {x : V} (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) (w : V) :
    covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x w =
      ((√r : ℝ) : ℂ) • (covariantDeriv b α x w • u₀ + covariantDeriv b β x w) := by
  rw [covariantDeriv_const_smul, covariantDeriv_add (hα.smul_const u₀) hβ, _root_.smul_apply,
    _root_.add_apply, covariantDeriv_smul_const hα]

variable [FiniteDimensional ℂ W]
  {J : AlmostComplexStructure V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)

include hρ hu₀ hu₀₁ in
/-- *The gradient term of the Hermitian barrier, split along the canonical line.* Let {lean}`u₀` be
a unit spinor in the canonical eigenspace, $`P_{\alpha} u_0 = u_0`, and suppose
$`P_{\alpha} \beta = 0` near {lean}`x`. Put $`\Psi = \sqrt{r} (\alpha u_0 + \beta)` with $`r \ge 0`.
With $`\theta = \bar\partial_a \alpha (v)` and $`\partial_a \alpha (v) = \nabla_v \alpha - \theta`,

$`\operatorname{Im} \langle \nabla_{J v} \Psi, \nabla_v \Psi \rangle = r (|\theta|^2 - |\partial_a \alpha (v)|^2) + r \operatorname{Im} \langle \nabla_{J v} \beta, \nabla_v \beta \rangle`

at {lean}`x`, for every vector {lean}`v`. -/
theorem im_inner_covariantDeriv_sqrt_smul_add_eq (hr : 0 ≤ r) {x : V}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
    (hβP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ J.kahlerForm (β y) = 0) (v : V) :
    (⟪covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x (J v),
        covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x v⟫_ℂ).im =
      r * (‖covariantDBar J b α x v‖ ^ 2 -
          ‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2) +
        r * (⟪covariantDeriv b β x (J v), covariantDeriv b β x v⟫_ℂ).im := by
  -- The covariant derivative of `β` stays orthogonal to `u₀`.
  have hP (w : V) : cliffordProjection o ρ J.kahlerForm (covariantDeriv b β x w) = 0 := by
    rw [← covariantDeriv_continuousLinearMap_comp _ hβ,
      covariantDeriv_eq_zero_of_eventuallyEq hβP, zero_apply]
  have h₁ (w : V) : ⟪u₀, covariantDeriv b β x w⟫_ℂ = 0 :=
    inner_eq_zero_of_cliffordProjection o hρ hu₀ (hP w)
  have h₂ (w : V) : ⟪covariantDeriv b β x w, u₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h₁, map_zero]
  have hu : ⟪u₀, u₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₀₁]
    simp
  have hs : starRingEnd ℂ ((√r : ℝ) : ℂ) * ((√r : ℝ) : ℂ) = r := by
    rw [conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt hr]
  -- `Im (∇_v α conj (∇_{J v} α)) = |θ|² - |∂_a α (v)|²`.
  have hα' : (covariantDeriv b α x v * starRingEnd ℂ (covariantDeriv b α x (J v))).im =
      ‖covariantDBar J b α x v‖ ^ 2 -
        ‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2 := by
    have h := im_conj_covariantDeriv_mul_covariantDeriv_apply J b α x v
    rw [← conj_conj (covariantDeriv b α x v), ← map_mul, conj_im, conj_conj]
    linarith
  rw [covariantDeriv_sqrt_smul_add_apply hα hβ, covariantDeriv_sqrt_smul_add_apply hα hβ,
    inner_smul_left, inner_smul_right, ← mul_assoc, hs]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h₁, h₂, hu,
    mul_zero, mul_one, add_zero, zero_add, im_ofReal_mul, add_im]
  rw [hα']
  ring

/-! ### The bound at solutions of the Dirac equation -/

variable (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {κ : Type*} [Fintype κ]
  (e : OrthonormalBasis κ ℝ V)

include hQ hρ hu₀ hu₀₁ hJ

/-- The flat Dirac equation for $`\alpha u_0 + \beta`, with {lean}`u₀` constant, bounds
$`\bar\partial_a \alpha` on a vector by the covariant derivative of {lean}`β`:
$`|\bar\partial_a \alpha (v)|^2 \le |\nabla \beta|^2 |v|^2`. -/
private theorem norm_covariantDBar_apply_sq_le_of_flatDirac_eq_zero {x : V}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
    (hD : flatDirac ρ b (fun y ↦ α y • (u₀ : W) + (β y : W)) x = 0) (v : V) :
    ‖covariantDBar J b α x v‖ ^ 2 ≤ (∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) * ‖v‖ ^ 2 := by
  have hS : 0 ≤ ∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2 := by positivity
  have hcoe (w : V) : covariantDeriv b (fun y ↦ (β y : W)) x w = covariantDeriv b β x w :=
    covariantDeriv_continuousLinearMap_comp (positiveHalfSpinors o ρ).subtypeL hβ w
  have hβ' : DifferentiableAt ℝ (fun y ↦ (β y : W)) x :=
    ((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).differentiableAt.comp x hβ
  rw [flatDirac_eq_sum ρ e, covariantDeriv_add (hα.smul_const (u₀ : W)) hβ'] at hD
  simp only [_root_.add_apply, covariantDeriv_smul_const hα, hcoe] at hD
  have hθ := norm_mul_norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero hQ hJ e hρ hu₀
    (covariantDeriv b α x) (covariantDBar_apply J b α x) hD
  simp only [hu₀₁, mul_one, Submodule.norm_coe] at hθ
  calc ‖covariantDBar J b α x v‖ ^ 2 ≤ (‖covariantDBar J b α x‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((covariantDBar J b α x).le_opNorm v) 2
    _ ≤ √(∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) ^ 2 * ‖v‖ ^ 2 := by
        rw [mul_pow]
        gcongr
    _ = (∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) * ‖v‖ ^ 2 := by rw [Real.sq_sqrt hS]

/-- *The gradient term of the Hermitian barrier at solutions of the Dirac equation.* Let {lean}`u₀`
be a unit spinor in the canonical eigenspace. Suppose $`P_{\alpha} \beta = 0` near {lean}`x` and let
$`\Psi = \sqrt{r} (\alpha u_0 + \beta)`, $`r \ge 0`, solve the flat Dirac equation at {lean}`x`.
With $`\partial_a \alpha = \nabla_a \alpha - \bar\partial_a \alpha` and
$`|\nabla \beta|^2 = \sum_k |\nabla_{e_k} \beta|^2`,

$`\operatorname{Im} \langle \nabla_{J v} \Psi, \nabla_v \Psi \rangle \le -r |\partial_a \alpha (v)|^2 + 2 r |\nabla \beta|^2 |v|^2`

at {lean}`x`, for every vector {lean}`v`. -/
theorem im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero (hr : 0 ≤ r) {x : V}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
    (hβP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ J.kahlerForm (β y) = 0)
    (hD : flatDirac ρ b
      (fun y ↦ (((((√r : ℝ) : ℂ) • (α y • u₀ + β y) : positiveHalfSpinors o ρ)) : W)) x = 0)
    (v : V) :
    (⟪covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x (J v),
        covariantDeriv b (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) x v⟫_ℂ).im ≤
      -r * ‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2 +
        2 * r * (∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [im_inner_covariantDeriv_sqrt_smul_add_eq hρ hu₀ hu₀₁ hr hα hβ hβP v]
  rcases hr.eq_or_lt with rfl | hr'
  · simp
  set S := ∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2
  -- Read in `W`, `α u₀ + β` solves the Dirac equation at `x`.
  have hD' : flatDirac ρ b (fun y ↦ α y • (u₀ : W) + (β y : W)) x = 0 := by
    have hfun : (fun y ↦ (((((√r : ℝ) : ℂ) • (α y • u₀ + β y) : positiveHalfSpinors o ρ)) : W)) =
        ((√r : ℝ) : ℂ) • fun y ↦ α y • (u₀ : W) + (β y : W) := by
      funext y
      simp
    rw [hfun, flatDirac_smul] at hD
    exact (smul_eq_zero.1 hD).resolve_left (by simpa using (Real.sqrt_pos.2 hr').ne')
  have hθv := norm_covariantDBar_apply_sq_le_of_flatDirac_eq_zero hQ hρ hu₀ hu₀₁ hJ e
    hα hβ hD' v
  -- `J` is an isometry, and the operator norm of `∇β` is at most `|∇β|`.
  have hJv := AlmostComplexStructure.norm_apply hJ v
  have hop : ‖covariantDeriv b β x‖ ^ 2 ≤ S :=
    ContinuousLinearMap.opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis _ e
  have hββ : (⟪covariantDeriv b β x (J v), covariantDeriv b β x v⟫_ℂ).im ≤ S * ‖v‖ ^ 2 := by
    calc (⟪covariantDeriv b β x (J v), covariantDeriv b β x v⟫_ℂ).im
        ≤ ‖covariantDeriv b β x (J v)‖ * ‖covariantDeriv b β x v‖ :=
          (im_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (‖covariantDeriv b β x‖ * ‖J v‖) * (‖covariantDeriv b β x‖ * ‖v‖) :=
          mul_le_mul ((covariantDeriv b β x).le_opNorm _) ((covariantDeriv b β x).le_opNorm _)
            (norm_nonneg _) (by positivity)
      _ = ‖covariantDeriv b β x‖ ^ 2 * ‖v‖ ^ 2 := by rw [hJv]; ring
      _ ≤ S * ‖v‖ ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left hθv hr'.le, mul_le_mul_of_nonneg_left hββ hr'.le]

/-! ### The lower bound on the Hermitian part of the curvature -/

/-- *The lower bound on the Hermitian part of the curvature from a bound on $`r |\nabla \beta|^2`.*
Let $`0 \le r`, and on an open set {lean}`U` let $`\Psi = \sqrt{r} (\alpha u_0 + \beta)` solve the
flat Dirac equation, for a unit spinor {lean}`u₀` in the canonical eigenspace and a field {lean}`β`
in its complement. Let the real curvature $`F = -db` satisfy
$`F + \star F = (r / 4) \omega - q(\Psi) - \eta`, with {lean}`b` of class $`C^3` and {lean}`α`,
{lean}`β` of class $`C^2` on {lean}`U`. Let $`K \subseteq U` be compact and contained in the closed
ball of radius {lean}`R₀` about {lean}`y₀`, and suppose that
$`2 r |\nabla \beta|^2 + (d \delta \eta)(v, J v) \le k` for unit vectors {lean}`v` over {lean}`K`,
where $`|\nabla \beta|^2 = \sum_k |\nabla_{e_k} \beta|^2` and $`k \ge 0`. If the Hermitian part $`B`
of $`F` satisfies $`B(v, v) \ge m` for unit vectors {lean}`v` over the frontier of {lean}`K`, then
$`B(v, v) \ge (\min(m, 0) - k R_0^2 / 8) \|v\|^2` for every {lean}`v` over all of {lean}`K`, the
zeros of {lean}`α` included. -/
theorem min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le
    (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) (hβ : ContDiffOn ℝ 2 β U)
    (hβP : ∀ y ∈ U, cliffordProjection o ρ J.kahlerForm (β y) = 0) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, flatDirac ρ b
      (fun z ↦ (((((√r : ℝ) : ℂ) • (α z • u₀ + β z) : positiveHalfSpinors o ρ)) : W)) y = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar (by rw [hV.out]) ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ (by rw [hV.out]) (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) :
          ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      2 * r * ∑ i, ‖covariantDeriv b β y (e i)‖ ^ 2 +
        extDeriv (o.codifferential (l := 2) (by rw [hV.out]) fun z ↦
          alternatingFormEquiv V 2 (η z)) y ![v, J v] ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, (min m 0 - k * R₀ ^ 2 / 8) * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v := by
  have hΨ : ContDiffOn ℝ 2 (fun y ↦ ((√r : ℝ) : ℂ) • (α y • u₀ + β y)) U :=
    ((hα.smul contDiffOn_const).add hβ).const_smul _
  refine min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero hQ
    (by rw [hV.out]) hρ (by rw [hV.out]) hU hb hΨ hD hF hK hKU hKR hk (fun y hy v hv ↦ ?_) hbdry
  -- The gradient term is at most `2 r |∇β|²` on unit vectors.
  have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU hy)
  have h := im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero hQ hρ hu₀ hu₀₁ hJ e
    hr ((hα.differentiableOn (by norm_num)).differentiableAt hyU)
    ((hβ.differentiableOn (by norm_num)).differentiableAt hyU) (eventually_of_mem hyU hβP)
    (hD y (hKU hy)) v
  rw [mem_sphere_zero_iff_norm.1 hv, one_pow, mul_one] at h
  have : 0 ≤ r * ‖covariantDeriv b α y v - covariantDBar J b α y v‖ ^ 2 := by positivity
  linarith [hRK y hy v hv]

/-- *The refined anti-self-dual curvature bound from a bound on $`r |\nabla \beta|^2`.* Under the
hypotheses of
{name}`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le`, the
anti-self-dual part $`F^- = (F - \star F) / 2` of the real curvature $`F = -db` satisfies

$`\|F^-\| \le (r / (4 \sqrt{2})) (w_+ + |\beta|^2) + \|\eta\| / 2 + \sqrt{2} (k R_0^2 / 8 - \min(m, 0))`,
$`w_+ = \max(1 - |\alpha|^2, 0)`,

at every point of {lean}`K`, the zeros of {lean}`α` included. -/
theorem norm_smul_sub_hodgeStar_le_of_sum_norm_covariantDeriv_sq_le
    (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) (hβ : ContDiffOn ℝ 2 β U)
    (hβP : ∀ y ∈ U, cliffordProjection o ρ J.kahlerForm (β y) = 0) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, flatDirac ρ b
      (fun z ↦ (((((√r : ℝ) : ℂ) • (α z • u₀ + β z) : positiveHalfSpinors o ρ)) : W)) y = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar (by rw [hV.out]) ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ (by rw [hV.out]) (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) :
          ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      2 * r * ∑ i, ‖covariantDeriv b β y (e i)‖ ^ 2 +
        extDeriv (o.codifferential (l := 2) (by rw [hV.out]) fun z ↦
          alternatingFormEquiv V 2 (η z)) y ![v, J v] ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v) :
    ∀ ⦃y⦄, y ∈ K → ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (-extDeriv b y) -
        o.hodgeStar (by rw [hV.out]) ((alternatingFormEquiv V 2).symm (-extDeriv b y)))‖ ≤
      r / (4 * √2) * (max (1 - ‖α y‖ ^ 2) 0 + ‖β y‖ ^ 2) + ‖η y‖ / 2 +
        √2 * (k * R₀ ^ 2 / 8 - min m 0) := by
  intro y hy
  have hB := min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_sum_norm_covariantDeriv_sq_le hQ hρ
    hu₀ hu₀₁ hJ e hr hU hb hα hβ hβP hD hF hK hKU hKR hk hRK hbdry hy
  obtain ⟨f, he, h₀, h₂₃⟩ := exists_orthonormalBasis_of_cliffordProjection_apply_eq_self
    hQ hJ hu₀ (by intro h; simp [h] at hu₀₁)
  -- The lower bound `B ≥ -C g` with `C = k R₀² / 8 - min m 0` feeds the pointwise bound.
  have h := norm_smul_sub_hodgeStar_le_mul_max_add h₀ h₂₃ hQ (by rw [hV.out]) he
    (φ := α y • u₀) (β := β y) (F := (alternatingFormEquiv V 2).symm (-extDeriv b y))
    (η := η y) (by rw [map_smul, hu₀]) (hβP y (hKU hy)) hr (hF y (hKU hy))
    (C := k * R₀ ^ 2 / 8 - min m 0) fun v ↦ by convert hB v using 1; ring
  rwa [norm_smul (α y), hu₀₁, mul_one] at h

end TauCeti.SeibergWitten
