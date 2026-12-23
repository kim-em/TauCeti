/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.BarrierGradient
import TauCeti.Analysis.Calculus.DifferentialForm.Curl
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.FlatChart
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermitian barrier coupled with $`r |\beta|^2`

Let $`V` be flat four-space with a constant orthogonal complex structure $`J` and Kähler form
$`\omega`, let $`u_0` be a constant unit spinor on the canonical line, $`P_{\alpha} u_0 = u_0`, and
let the real curvature $`F = -db` of a connection $`d + i b` satisfy Taubes's curvature equation
$`F + \star F = (r / 4) \omega - q(\sqrt{r} \chi) - \eta` for the normalized spinor
$`\chi = \alpha u_0 + \beta`, with $`\beta` in the complementary line, $`P_{\alpha} \beta = 0`, and
$`\sqrt{r} \chi` a solution of the flat Dirac equation. The Hermitian part $`B(v, v) = F(v, J v)` of
the curvature satisfies the barrier identity

$`\Delta (B(v, v)) = (r |\chi|^2 / 2) B(v, v) + \operatorname{Im} \langle \nabla_{J v} \Psi, \nabla_v \Psi \rangle + (d \delta \eta)(v, J v)`,
$`\Psi = \sqrt{r} \chi`,

whose gradient term is at most $`2 r |\nabla\beta|^2 |v|^2`
({name}`TauCeti.SeibergWitten.im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero`).
Taubes's coarse bounds only give $`r |\nabla\beta|^2 \le C r w_+ + C`, so this source is not bounded
independently of $`r`, and the minimum principle applied to $`B` alone does not give a lower bound
uniform in $`r`. This file absorbs the gradient term into a coupled tensor.

*The component $`\beta`.* Projecting the forced Weitzenböck equation
$`\nabla^*\nabla\chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + C(i\eta) \chi / 2 = 0`
({name}`TauCeti.SeibergWitten.sum_covariantDeriv_eq_of_add_hodgeStar_eq`) onto the complementary
line gives $`\nabla^*\nabla\beta + (r / 4) (|\chi|^2 + 1) \beta + P_{\beta} C(i\eta) \chi / 2 = 0`,
and so

$`\Delta |\beta|^2 = 2 |\nabla\beta|^2 + (r / 2) (|\chi|^2 + 1) |\beta|^2 + \operatorname{Re} \langle \beta, C(i\eta) \chi \rangle`

({name}`TauCeti.SeibergWitten.laplacian_norm_sq_cliffordProjection_neg_eq_of_add_hodgeStar_eq`),
with $`|\nabla\beta|^2 = \sum_k |\nabla_{e_k} \beta|^2`.

*The coupled tensor.* The Hermitian part of $`\omega` is the metric, so the Hermitian part of
$`F - r |\beta|^2 \omega` is $`B(v, v) - r |\beta|^2 |v|^2`. In its Laplacian the term
$`2 r |\nabla\beta|^2 |v|^2` of $`r |v|^2 \Delta |\beta|^2` cancels the bound on the gradient term
exactly, and the potential term $`(r^2 / 2) (|\chi|^2 + 1) |\beta|^2 |v|^2` exceeds the matching
part $`(r^2 |\chi|^2 / 2) |\beta|^2 |v|^2` of the potential of the barrier identity by
$`(r^2 / 2) |\beta|^2 |v|^2`, which absorbs the forcing term
$`r \operatorname{Re} \langle \beta, C(i\eta) \chi \rangle |v|^2` up to $`|\eta|^2 |\chi|^2 |v|^2`.
So

$`\Delta (B(v, v) - r |\beta|^2 |v|^2) \le (r |\chi|^2 / 2) (B(v, v) - r |\beta|^2 |v|^2) + (d \delta \eta)(v, J v) + |\eta|^2 |\chi|^2 |v|^2`

({forward}`TauCeti.SeibergWitten.laplacian_hermitianForm_sub_smul_kahlerForm_apply_self_le`): the
coupled tensor is a supersolution of $`\Delta - r |\chi|^2 / 2` up to a source bounded by the
forcing alone, with no derivative of $`\beta` left.

*The lower bound.* The minimum principle for the Hermitian part of a field of two-forms (Hamilton's
maximum principle for symmetric tensors, with a barrier through the zeros of $`\alpha`) then gives,
over a compact set $`K` in a ball of radius $`R_0`, if
$`(d \delta \eta)(v, J v) + |\eta|^2 |\chi|^2 \le k` for unit vectors and
$`B(v, v) - r |\beta|^2 \ge m` on unit vectors over the frontier of $`K`,

$`B(v, v) \ge (r |\beta|^2 + \min(m, 0) - k R_0^2 / 8) |v|^2`  on $`K`

({forward (full := TauCeti.SeibergWitten.mul_norm_sq_add_min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero)}`mul_norm_sq_add_min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero`,
in the namespace TauCeti.SeibergWitten). Through the least eigenvalue
$`\langle \omega, F \rangle / 2 - |F^-| / \sqrt{2}` of $`B` and the $`\omega`-component
$`\langle \omega, F \rangle / 2 = (r / 8) (1 - |\alpha|^2 + |\beta|^2) - \langle \omega, \eta \rangle / 4`
of the curvature equation, this is Taubes's refined bound on the anti-self-dual curvature, with no
hypothesis on the derivatives of $`\beta`:

$`|F^-| \le (r / (4 \sqrt{2})) w_+ + |\eta| / 2 + \sqrt{2} (k R_0^2 / 8 - \min m 0)`,
$`w_+ = \max(1 - |\alpha|^2, 0)`

({forward}`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_flatDirac_eq_zero`). The term
$`r |\beta|^2` in the lower bound on $`B` more than pays for the contribution $`(r / 8) |\beta|^2`
of $`\beta` to $`\langle \omega, F \rangle / 2`. With Taubes's coarse bounds
$`|\chi|^2 \le 1 + C / r` and $`r |\beta|^2 \le C`, the constants $`k` and $`m` are bounded
independently of $`r` whenever the forcing and the curvature on the frontier of $`K` are.

As in {module}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.HermitianBarrier`, the model is
flat: $`J` and $`u_0` are constant and there is no background curvature.

## Main results

* {forward}`TauCeti.SeibergWitten.laplacian_hermitianForm_sub_smul_kahlerForm_apply_self_le`: the
  coupled tensor $`B - r |\beta|^2 g` is a supersolution up to the forcing.
* {forward (full := TauCeti.SeibergWitten.mul_norm_sq_add_min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero)}`mul_norm_sq_add_min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero`:
  the lower bound $`B \ge (r |\beta|^2 + \min(m, 0) - k R_0^2 / 8) g` on $`K`, the zeros of
  $`\alpha` included.
* {forward}`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le_of_flatDirac_eq_zero`: Taubes's refined
  anti-self-dual curvature bound in the flat model.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Proposition 3.4, the refined curvature
  estimate) and Section 2 (the projected Weitzenböck equations).
* R. S. Hamilton, _Four-manifolds with positive curvature operator_, J. Differential Geom. 24
  (1986), 153–179, §4.
-/

public section

open CliffordAlgebra Module Complex Filter Metric InnerProductSpace Laplacian
open scoped RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {β : V → positiveHalfSpinors o ρ} {r : ℝ}

/-! ### The coupled tensor -/

include hQ hρ in
/-- The forcing term of the equation for $`|\beta|^2` is absorbed by its potential:
$`-r \operatorname{Re} \langle \beta, C(i\eta) \chi \rangle \le (r^2 / 2) |\beta|^2 + |\eta|^2 |\chi|^2`
for $`r \ge 0`, since $`|C(i\eta) \chi| \le \sqrt{2} |\eta| |\chi|`. -/
private theorem neg_mul_re_inner_cliffordRestriction_le (hr : 0 ≤ r)
    (β : positiveHalfSpinors o ρ) (η : ⋀[ℝ]^2 V) (χ : positiveHalfSpinors o ρ) :
    -(r * (⟪β, cliffordRestriction o ρ η χ⟫_ℂ).re) ≤ r ^ 2 / 2 * ‖β‖ ^ 2 + ‖η‖ ^ 2 * ‖χ‖ ^ 2 := by
  have hre := neg_le_of_abs_le (abs_re_inner_cliffordRestriction_apply_le o hQ hρ η χ β)
  have hsq : (√2 * ‖η‖ * ‖χ‖) ^ 2 = 2 * (‖η‖ ^ 2 * ‖χ‖ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  nlinarith [mul_le_mul_of_nonneg_left hre hr, sq_nonneg (r * ‖β‖ - √2 * ‖η‖ * ‖χ‖)]

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ in
/-- The identity for $`|\beta|^2` that enters the Laplacian of the coupled tensor, multiplied by
{lean}`r`:
$`r \Delta |\beta|^2 = r (2 |\nabla\beta|^2 + (r / 2) (|\chi|^2 + 1) |\beta|^2 + \operatorname{Re} \langle \beta, C(i\eta) \chi \rangle)`
at {lean}`x`, for $`\chi = \alpha u_0 + \beta` with $`\sqrt{r} \chi` a solution of the flat Dirac
and curvature equations. For $`r > 0` this is the projected Weitzenböck identity for
$`\beta = P_{\beta} \chi`; for $`r = 0` both sides vanish. -/
private theorem mul_laplacian_norm_sq_eq_of_flatDirac_eq_zero (hr : 0 ≤ r) {x : V}
    (hb : DifferentiableAt ℝ b x) (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x)
    (hβP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ J.kahlerForm (β y) = 0) {η : ⋀[ℝ]^2 V}
    (hD : flatDirac ρ b
      (fun y ↦ (((((√r : ℝ) : ℂ) • (α y • u₀ + β y) : positiveHalfSpinors o ρ)) : W)) =ᶠ[𝓝 x] 0)
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α x • u₀ + β x)) : ⋀[ℝ]^2 V) - η) :
    r * Δ (fun y ↦ ‖β y‖ ^ 2) x = r * (2 * ∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2 +
      r / 2 * (‖α x • u₀ + β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 +
        (⟪β x, cliffordRestriction o ρ η (α x • u₀ + β x)⟫_ℂ).re) := by
  rcases hr.eq_or_lt with h0 | hr'
  · simp [← h0]
  set χ : V → positiveHalfSpinors o ρ := fun y ↦ α y • u₀ + β y
  have hχ : ContDiffAt ℝ 2 χ x := (hα.smul contDiffAt_const).add hβ
  -- For `r > 0` the normalized spinor solves the Dirac equation and the curvature equation.
  have hD₁ : flatDirac ρ b (fun y ↦ ((χ y : positiveHalfSpinors o ρ) : W)) =ᶠ[𝓝 x] 0 :=
    hD.mono fun y hy ↦ by
      have hfun : (fun z ↦ (((((√r : ℝ) : ℂ) • χ z : positiveHalfSpinors o ρ)) : W)) =
          ((√r : ℝ) : ℂ) • fun z ↦ ((χ z : positiveHalfSpinors o ρ) : W) := by
        funext z
        simp
      rw [hfun, flatDirac_smul] at hy
      exact (smul_eq_zero.1 hy).resolve_left (by simpa using (Real.sqrt_pos.2 hr').ne')
  have hF₁ : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
      o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
        (r / 4) • J.kahlerForm - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η := by
    rw [hF, quadraticTwoForm_sqrt_smul o ρ hkl hr, Submodule.coe_smul]
  -- Near `x`, `β = P_β χ`, since `P_β u₀ = 0` and `P_β β = β`, so the projected Weitzenböck
  -- identity for `P_β χ` is the identity for `β`.
  have hβχ : β =ᶠ[𝓝 x] fun y ↦ cliffordProjection o ρ (-J.kahlerForm) (χ y) :=
    hβP.mono fun y hy ↦ by
      simp only [χ, map_add, map_smul, cliffordProjection_neg_apply, hu₀, hy, sub_self,
        sub_zero, smul_zero, zero_add]
  have h := laplacian_norm_sq_cliffordProjection_neg_eq_of_add_hodgeStar_eq o hQ hkl hρ h₂
    (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he)
    (AlmostComplexStructure.norm_kahlerForm_sq_eq_two
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)) hχ hb hD₁ hF₁ e
  have hβx : cliffordProjection o ρ (-J.kahlerForm) (χ x) = β x := hβχ.self_of_nhds.symm
  have hΔ : Δ (fun y ↦ ‖β y‖ ^ 2) x =
      Δ (fun y ↦ ‖cliffordProjection o ρ (-J.kahlerForm) (χ y)‖ ^ 2) x :=
    (laplacian_congr_nhds (hβχ.mono fun y hy ↦ by simp only [hy])).self_of_nhds
  rw [← covariantDeriv_congr_of_eventuallyEq hβχ, hβx, ← hΔ] at h
  linear_combination 2 * r * h

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- *The coupled tensor $`B - r |\beta|^2 g` is a supersolution up to the forcing.* Let $`r \ge 0`,
let {lean}`u₀` be a unit spinor of the canonical line, let {lean}`β` lie in the complementary line
near {lean}`x`, and let $`\Psi = \sqrt{r} (\alpha u_0 + \beta)` solve the flat Dirac equation near
{lean}`x`, with the real curvature $`F = -db` satisfying
$`F + \star F = (r / 4) \omega - q(\Psi) - \eta` near {lean}`x`, {lean}`b` of class $`C^3` and
{lean}`α`, {lean}`β` of class $`C^2` at {lean}`x`. With $`\chi = \alpha u_0 + \beta`, for every
vector {lean}`v`, at {lean}`x`,

$`\Delta (B(v, v) - r |\beta|^2 |v|^2) \le (r |\chi|^2 / 2) (B(v, v) - r |\beta|^2 |v|^2) + (d \delta \eta)(v, J v)`
$`+ |\eta|^2 |\chi|^2 |v|^2`,

where $`B(v, v) - r |\beta|^2 |v|^2` is the Hermitian part of $`F - r |\beta|^2 \omega`. -/
theorem laplacian_hermitianForm_sub_smul_kahlerForm_apply_self_le
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {x : V} (hb : ContDiffAt ℝ 3 b x)
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x)
    (hβP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ J.kahlerForm (β y) = 0) {η : V → ⋀[ℝ]^2 V}
    (hD : flatDirac ρ b
      (fun y ↦ (((((√r : ℝ) : ℂ) • (α y • u₀ + β y) : positiveHalfSpinors o ρ)) : W)) =ᶠ[𝓝 x] 0)
    (hF : ∀ᶠ y in 𝓝 x, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    (v : V) :
    Δ (fun y ↦ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y) -
        (r * ‖β y‖ ^ 2) • J.kahlerForm) v v) x ≤
      r * ‖α x • u₀ + β x‖ ^ 2 / 2 * J.hermitianForm
          ((alternatingFormEquiv V 2).symm (-extDeriv b x) - (r * ‖β x‖ ^ 2) • J.kahlerForm) v v +
        extDeriv (o.codifferential hkl' fun y ↦ alternatingFormEquiv V 2 (η y)) x ![v, J v] +
        ‖η x‖ ^ 2 * ‖α x • u₀ + β x‖ ^ 2 * ‖v‖ ^ 2 := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  set F : V → ⋀[ℝ]^2 V := fun y ↦ (alternatingFormEquiv V 2).symm (-extDeriv b y)
  set χ : V → positiveHalfSpinors o ρ := fun y ↦ α y • u₀ + β y
  have hχ : ContDiffAt ℝ 2 χ x := (hα.smul contDiffAt_const).add hβ
  have hΨ : ContDiffAt ℝ 2 (fun y ↦ ((√r : ℝ) : ℂ) • χ y) x := hχ.const_smul _
  have hsq : ‖((√r : ℝ) : ℂ)‖ ^ 2 = r := by
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr]
  -- The three identities: the barrier identity, the gradient term and the identity for `|β|²`,
  -- which enters multiplied by `r`.
  have hB := laplacian_hermitianForm_apply_self_eq_of_flatDirac_eq_zero hQ hkl hρ hkl' hb hΨ hD
    hF v
  have hG := im_inner_covariantDeriv_sqrt_smul_add_le_of_flatDirac_eq_zero hQ hρ hu₀ hu₀₁ hJ e
    hr (hα.differentiableAt (by norm_num)) (hβ.differentiableAt (by norm_num)) hβP
    hD.self_of_nhds v
  have hβ₂ := mul_laplacian_norm_sq_eq_of_flatDirac_eq_zero hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hr
    (hb.differentiableAt (by norm_num)) hα hβ hβP hD hF.self_of_nhds
  -- The Laplacian of the coupled tensor.
  have hF₂ : ContDiffAt ℝ 2 (fun y ↦ J.hermitianForm (F y) v v) x :=
    J.contDiffAt_hermitianForm_apply
      (contDiffAt_alternatingFormEquiv_symm_neg_extDeriv hb (r := 2) (by norm_num))
      contDiffAt_const contDiffAt_const
  let := InnerProductSpace.rclikeToReal ℂ (positiveHalfSpinors o ρ)
  have hβn : ContDiffAt ℝ 2 (fun y ↦ ‖β y‖ ^ 2) x := hβ.norm_sq ℝ
  have hβn' : ContDiffAt ℝ 2 ((r * ‖v‖ ^ 2) • fun y ↦ ‖β y‖ ^ 2) x := by
    rw [Pi.smul_def]
    exact hβn.const_smul _
  have hfun : (fun y ↦ J.hermitianForm (F y - (r * ‖β y‖ ^ 2) • J.kahlerForm) v v) =
      (fun y ↦ J.hermitianForm (F y) v v) - (r * ‖v‖ ^ 2) • fun y ↦ ‖β y‖ ^ 2 := by
    funext y
    rw [AlmostComplexStructure.hermitianForm_sub_smul_kahlerForm_apply_self hJ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, hF₂.laplacian_sub hβn', laplacian_smul _ hβn, smul_eq_mul,
    AlmostComplexStructure.hermitianForm_sub_smul_kahlerForm_apply_self hJ, hB]
  -- The forcing on `β` is absorbed by the potential.
  have hη := neg_mul_re_inner_cliffordRestriction_le hQ hρ hr (β x) (η x) (χ x)
  have hΨn : ‖((√r : ℝ) : ℂ) • χ x‖ ^ 2 = r * ‖χ x‖ ^ 2 := by rw [norm_smul, mul_pow, hsq]
  have hv : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have hS : 0 ≤ r * ‖covariantDeriv b α x v - covariantDBar J b α x v‖ ^ 2 := by positivity
  simp only [χ] at hG hη hΨn ⊢
  rw [hΨn]
  -- Multiplied by `|v|²`, the term `2 r |∇β|²` of `r Δ |β|²` cancels the bound `hG` on the
  -- gradient term, and the forcing is absorbed by `hη`.
  have hβ₂v := congrArg (· * ‖v‖ ^ 2) hβ₂
  have hηv := mul_le_mul_of_nonneg_left hη hv
  linarith [hG, hβ₂v, hηv, hS]

/-! ### Taubes's lower bound on the Hermitian part of the curvature -/

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- *The lower bound on the Hermitian part of the curvature, with no bound on $`\nabla\beta`.* Let
$`0 \le r`, and on an open set {lean}`U` let $`\Psi = \sqrt{r} (\alpha u_0 + \beta)` solve the flat
Dirac equation, for a unit spinor {lean}`u₀` of the canonical line and a field {lean}`β` of spinors
in the complementary line, and let the real curvature $`F = -db` satisfy
$`F + \star F = (r / 4) \omega - q(\Psi) - \eta`, with {lean}`b` of class $`C^3` and {lean}`α`,
{lean}`β` of class $`C^2` on {lean}`U`. Let $`K \subseteq U` be compact and contained in the closed
ball of radius {lean}`R₀` about {lean}`y₀`, and suppose that
$`(d \delta \eta)(v, J v) + |\eta|^2 |\chi|^2 \le k` for unit vectors {lean}`v` over {lean}`K`,
where $`\chi = \alpha u_0 + \beta` and $`k \ge 0`. If the Hermitian part $`B` of $`F` satisfies
$`B(v, v) - r |\beta|^2 \ge m` for unit vectors {lean}`v` over the frontier of {lean}`K`, then

$`B(v, v) \ge (r |\beta|^2 + \min(m, 0) - k R_0^2 / 8) |v|^2`

for every {lean}`v` over all of {lean}`K`, the zeros of {lean}`α` included. -/
theorem mul_norm_sq_add_min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) (hβ : ContDiffOn ℝ 2 β U)
    (hβP : ∀ y ∈ U, cliffordProjection o ρ J.kahlerForm (β y) = 0) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, flatDirac ρ b
      (fun z ↦ (((((√r : ℝ) : ℂ) • (α z • u₀ + β z) : positiveHalfSpinors o ρ)) : W)) y = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      extDeriv (o.codifferential hkl' fun z ↦ alternatingFormEquiv V 2 (η z)) y ![v, J v] +
        ‖η y‖ ^ 2 * ‖α y • u₀ + β y‖ ^ 2 ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v - r * ‖β y‖ ^ 2) :
    ∀ ⦃y⦄, y ∈ K → ∀ v, (r * ‖β y‖ ^ 2 + min m 0 - k * R₀ ^ 2 / 8) * ‖v‖ ^ 2 ≤
      J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  have h8 : 2 * (finrank ℝ V : ℝ) = 8 := by
    rw [(Fact.out : finrank ℝ V = 4)]
    norm_num
  set F : V → ⋀[ℝ]^2 V := fun y ↦ (alternatingFormEquiv V 2).symm (-extDeriv b y)
  have hF₂ := contDiffOn_alternatingFormEquiv_symm_neg_extDeriv hU hb (r := 2) (by norm_num)
  let := InnerProductSpace.rclikeToReal ℂ (positiveHalfSpinors o ρ)
  have hβn : ContDiffOn ℝ 2 (fun y ↦ r * ‖β y‖ ^ 2) U := contDiffOn_const.mul (hβ.norm_sq ℝ)
  -- The coupled tensor `F - r |β|² ω`, whose Hermitian part is `B - r |β|² g`.
  have hG₂ : ContDiffOn ℝ 2 (fun y ↦ F y - (r * ‖β y‖ ^ 2) • J.kahlerForm) U :=
    hF₂.sub (hβn.smul contDiffOn_const)
  have hGv (y : V) (v : V) : J.hermitianForm (F y - (r * ‖β y‖ ^ 2) • J.kahlerForm) v v =
      J.hermitianForm (F y) v v - r * ‖β y‖ ^ 2 * ‖v‖ ^ 2 :=
    AlmostComplexStructure.hermitianForm_sub_smul_kahlerForm_apply_self hJ _ _ v
  have key := J.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_le_mul_add
    (F := fun y ↦ F y - (r * ‖β y‖ ^ 2) • J.kahlerForm)
    (c := fun y ↦ r * ‖α y • u₀ + β y‖ ^ 2 / 2) hK hKR hk (hG₂.continuousOn.mono hKU)
    (fun y hy _ _ _ _ ↦ hG₂.contDiffAt (hU.mem_nhds (hKU (interior_subset hy))))
    (fun _ _ _ _ _ _ ↦ by positivity) (fun y hy v hv _ _ ↦ by
      have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU (interior_subset hy))
      refine ⟨fun _ ↦ v, rfl, Eventually.of_forall fun _ ↦ hv, contDiffAt_const, ?_⟩
      have hv₁ : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
      have h := laplacian_hermitianForm_sub_smul_kahlerForm_apply_self_le hQ hkl he h₀ h₂₃ h₂ hρ
        hu₀ hu₀₁ hkl' hr (hb.contDiffAt hyU) (hα.contDiffAt hyU) (hβ.contDiffAt hyU)
        (eventually_of_mem hyU hβP) (eventually_of_mem hyU hD) (eventually_of_mem hyU hF) v
      rw [hv₁, one_pow, mul_one] at h
      linarith [hRK y (interior_subset hy) v hv]) (fun y hy v hv ↦ by
      rw [hGv, mem_sphere_zero_iff_norm.1 hv, one_pow, mul_one]
      exact hbdry hy hv)
  intro y hy v
  have h := key hy v
  rw [h8, hGv] at h
  linarith

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- *Taubes's refined anti-self-dual curvature bound in the flat model.* Under the hypotheses of
{name}`mul_norm_sq_add_min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero`, the
anti-self-dual part $`F^- = (F - \star F) / 2` of the real curvature $`F = -db` satisfies

$`\|F^-\| \le (r / (4 \sqrt{2})) w_+ + \|\eta\| / 2 + \sqrt{2} (k R_0^2 / 8 - \min m 0)`,
$`w_+ = \max(1 - |\alpha|^2, 0)`,

at every point of {lean}`K`, the zeros of {lean}`α` included. No bound on the derivatives of
{lean}`β` enters. -/
theorem norm_smul_sub_hodgeStar_le_of_flatDirac_eq_zero
    (hkl' : 1 + 1 + 2 = finrank ℝ V) (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hb : ContDiffOn ℝ 3 b U) (hα : ContDiffOn ℝ 2 α U) (hβ : ContDiffOn ℝ 2 β U)
    (hβP : ∀ y ∈ U, cliffordProjection o ρ J.kahlerForm (β y) = 0) {η : V → ⋀[ℝ]^2 V}
    (hD : ∀ y ∈ U, flatDirac ρ b
      (fun z ↦ (((((√r : ℝ) : ℂ) • (α z • u₀ + β z) : positiveHalfSpinors o ρ)) : W)) y = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀ + β y)) : ⋀[ℝ]^2 V) - η y)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {y₀ : V} {R₀ k m : ℝ}
    (hKR : K ⊆ closedBall y₀ R₀) (hk : 0 ≤ k)
    (hRK : ∀ y ∈ K, ∀ v ∈ sphere (0 : V) 1,
      extDeriv (o.codifferential hkl' fun z ↦ alternatingFormEquiv V 2 (η z)) y ![v, J v] +
        ‖η y‖ ^ 2 * ‖α y • u₀ + β y‖ ^ 2 ≤ k)
    (hbdry : ∀ ⦃y⦄, y ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm ((alternatingFormEquiv V 2).symm (-extDeriv b y)) v v - r * ‖β y‖ ^ 2) :
    ∀ ⦃y⦄, y ∈ K → ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (-extDeriv b y) -
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)))‖ ≤
      r / (4 * √2) * max (1 - ‖α y‖ ^ 2) 0 + ‖η y‖ / 2 +
        √2 * (k * R₀ ^ 2 / 8 - min m 0) := by
  intro y hy
  have hB := mul_norm_sq_add_min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_flatDirac_eq_zero hQ
    hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ hkl' hr hU hb hα hβ hβP hD hF hK hKU hKR hk hRK hbdry hy
  -- The lower bound `B ≥ (r |β|² - C) g`, `C = k R₀² / 8 - min m 0`, feeds the pointwise bound.
  have h := norm_smul_sub_hodgeStar_le_mul_max_add h₀ h₂₃ hQ hkl he
    (φ := α y • u₀) (β := β y) (F := (alternatingFormEquiv V 2).symm (-extDeriv b y))
    (η := η y) (by rw [map_smul, hu₀]) (hβP y (hKU hy)) hr (hF y (hKU hy))
    (C := k * R₀ ^ 2 / 8 - min m 0 - r * ‖β y‖ ^ 2) fun v ↦ by convert hB v using 1; ring
  rw [norm_smul (α y), hu₀₁, mul_one] at h
  -- The term `r |β|²` of the lower bound pays for the contribution of `β` to `⟪ω, F⟫ / 2`.
  have hβr : r / (4 * √2) * ‖β y‖ ^ 2 ≤ √2 * (r * ‖β y‖ ^ 2) := by
    have hrb : 0 ≤ r * ‖β y‖ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  linarith [h, hβr]

end TauCeti.SeibergWitten
