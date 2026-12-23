/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
import scripts.DocRoles

set_option doc.verso true

/-!
# The projected Weitzenböck equations in a flat chart

Let $`\chi` be the normalized spinor of a solution of Taubes's large-parameter Seiberg–Witten
equations on a flat chart of an oriented four-space $`V`, a $`C^2` field of positive half-spinors
solving the Dirac equation $`D \chi = 0` for the connection $`d + i b`, whose real curvature
$`F = -db` satisfies

$`F + \star F = (r / 4) \omega - r q(\chi) - \eta`

at the point $`x`, with $`\omega` self-dual of norm $`\sqrt{2}`. Taubes splits
$`\chi = \varphi + \beta` along the two eigenlines of the Clifford action of $`\omega`,
$`\varphi = P_{\alpha} \chi` and $`\beta = P_{\beta} \chi`, where $`P_{\alpha}` is
$`\operatorname{cliffordProjection}(o, \rho, \omega)` and $`P_{\beta} = 1 - P_{\alpha}` is
$`\operatorname{cliffordProjection}(o, \rho, -\omega)`. In the flat chart both projections are
constant, so they commute with the covariant derivative, and projecting the forced Weitzenböck
equation
$`\nabla^*\nabla \chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + C(i\eta) \chi / 2 = 0`
({name}`TauCeti.SeibergWitten.sum_covariantDeriv_eq_of_add_hodgeStar_eq`) gives the two projected
equations, with $`\sum_k \nabla_{e_k} \nabla_{e_k} = -\nabla^*\nabla` in an orthonormal basis
$`(e_k)`:

$`\sum_k \nabla_{e_k} \nabla_{e_k} \varphi = (r / 4) (|\chi|^2 - 1) \varphi + P_{\alpha} C(i\eta) \chi / 2`
({forward}`TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq`),
$`\sum_k \nabla_{e_k} \nabla_{e_k} \beta = (r / 4) (|\chi|^2 + 1) \beta + P_{\beta} C(i\eta) \chi / 2`
({forward}`TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_neg_eq_of_add_hodgeStar_eq`).

The term $`(r / 2) \beta` drops out of the first equation and doubles the constant of the second:
this is where the asymmetry between the two lines of $`W^+` enters. Pairing with $`\varphi` and
$`\beta`, with
$`\Delta |\sigma|^2 / 2 = \operatorname{Re} \langle \sigma, \sum_k \nabla_{e_k} \nabla_{e_k} \sigma \rangle + \sum_k |\nabla_{e_k} \sigma|^2`
({name}`TauCeti.SeibergWitten.laplacian_norm_sq_eq`) for the Euclidean Laplacian
$`\Delta = \operatorname{div} \circ \operatorname{grad}`, gives the exact identities

$`\Delta |\varphi|^2 / 2 = \sum_k |\nabla_{e_k} \varphi|^2 + (r / 4) (|\chi|^2 - 1) |\varphi|^2 + \operatorname{Re} \langle \varphi, C(i\eta) \chi \rangle / 2`,
$`\Delta |\beta|^2 / 2 = \sum_k |\nabla_{e_k} \beta|^2 + (r / 4) (|\chi|^2 + 1) |\beta|^2 + \operatorname{Re} \langle \beta, C(i\eta) \chi \rangle / 2`,

and, since $`|\chi|^2 = |\varphi|^2 + |\beta|^2` and
$`|\operatorname{Re} \langle \sigma, C(i\eta) \chi \rangle| \le \sqrt{2} |\eta| |\chi| |\sigma|`
({name}`TauCeti.SeibergWitten.abs_re_inner_cliffordRestriction_apply_le`), Taubes's two projected
inequalities, with a constant $`\sqrt{2} |\eta| / 2` independent of $`r`:

$`|-\Delta |\varphi|^2 / 2 + \sum_k |\nabla_{e_k} \varphi|^2 + (r / 4) (|\varphi|^2 + |\beta|^2 - 1) |\varphi|^2| \le (\sqrt{2} / 2) |\eta| |\varphi| (|\varphi| + |\beta|)`,
$`|-\Delta |\beta|^2 / 2 + \sum_k |\nabla_{e_k} \beta|^2 + (r / 4) (|\varphi|^2 + |\beta|^2 + 1) |\beta|^2| \le (\sqrt{2} / 2) |\eta| |\beta| (|\varphi| + |\beta|)`.

These are the inequalities that the coarse bounds take as hypotheses, here derived from the
equations in a flat chart. In the Euclidean setting of the vacuum decay estimate
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.VacuumDecay")}`TauCeti.SeibergWitten.one_sub_sq_le_div_add_mul_exp`,
the inequality for $`\varphi` gives its hypothesis hW with $`a = |\varphi|`, $`b = |\beta|` and
$`da^2 = \sum_k |\nabla_{e_k} \varphi|^2` (for $`\varphi = \alpha u_0` with $`u_0` a constant unit
spinor, $`\sum_k |\nabla_{e_k} \varphi|^2 = \sum_k |\nabla_{e_k} \alpha|^2`), any $`db \ge 0` and
any constant $`C \ge \sqrt{2} |\eta| / 2`. On a curved manifold the projections are not parallel and
their derivatives couple the two equations; that case, starting from the vector equation, is
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Weitzenbock`.

## Main results

All in the namespace TauCeti.SeibergWitten:

* {forward (full := TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq)}`sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq`,
  {forward (full := TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_neg_eq_of_add_hodgeStar_eq)}`sum_covariantDeriv_cliffordProjection_neg_eq_of_add_hodgeStar_eq`:
  the projected equations for $`\varphi` and $`\beta`.
* {forward (full := TauCeti.SeibergWitten.laplacian_norm_sq_cliffordProjection_eq_of_add_hodgeStar_eq)}`laplacian_norm_sq_cliffordProjection_eq_of_add_hodgeStar_eq`,
  {forward (full := TauCeti.SeibergWitten.laplacian_norm_sq_cliffordProjection_neg_eq_of_add_hodgeStar_eq)}`laplacian_norm_sq_cliffordProjection_neg_eq_of_add_hodgeStar_eq`:
  the identities for $`\Delta |\varphi|^2` and $`\Delta |\beta|^2`.
* {forward (full := TauCeti.SeibergWitten.abs_neg_laplacian_norm_sq_div_two_add_le_canonical)}`abs_neg_laplacian_norm_sq_div_two_add_le_canonical`,
  {forward (full := TauCeti.SeibergWitten.abs_neg_laplacian_norm_sq_div_two_add_le_complement)}`abs_neg_laplacian_norm_sq_div_two_add_le_complement`:
  Taubes's projected inequalities.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(d) and Section 2.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace InnerProductSpace Topology

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {ω : ⋀[ℝ]^2 V} (hω : o.hodgeStar hkl ω = ω) (hω₂ : ‖ω‖ ^ 2 = 2)
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {χ : V → positiveHalfSpinors o ρ} {x : V}

/-! ### The rough Laplacian of a field of positive spinors -/

include hQ hρ h₂ in
/-- The forced Weitzenböck equation for a field of positive half-spinors, as an identity in $`W^+`:
$`\sum_k \nabla_{e_k} \nabla_{e_k} \chi = (r / 4) (|\chi|^2 - 1) \chi + (r / 2) P_{\beta} \chi + C(i\eta) \chi / 2`.
-/
private theorem sum_covariantDeriv_eq_of_add_hodgeStar_eq_positiveHalfSpinors
    (hχ : ContDiffAt ℝ 2 χ x) (hb : DifferentiableAt ℝ b x)
    (hD : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0) {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • ω - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    ∑ k, covariantDeriv b (fun y ↦ covariantDeriv b χ y (e k)) x (e k) =
      (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • cliffordProjection o ρ (-ω) (χ x) +
        (2⁻¹ : ℝ) • cliffordRestriction o ρ η (χ x) := by
  -- Commute the sum past the inclusion `W⁺ → W`, normalized to the coercion `Subtype.val`.
  have hι := sum_covariantDeriv_covariantDeriv_continuousLinearMap_comp
    (positiveHalfSpinors o ρ).subtypeL hχ hb e
  simp only [Submodule.subtypeL_apply] at hι
  have hψ : ContDiffAt ℝ 2 (fun y ↦ (χ y : W)) x := by
    simpa [Function.comp_def] using
      hχ.continuousLinearMap_comp ((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ)
  apply Subtype.val_injective
  rw [← sum_covariantDeriv_eq_of_add_hodgeStar_eq o hQ hkl hρ h₂ hψ hb hD rfl hF e, hι]

/-! ### The projected equations -/

include hQ hρ h₂ hω hω₂ in
/-- *The projected Weitzenböck equation for the canonical component.* Let {lean}`χ` be a $`C^2`
field of positive half-spinors solving the Dirac equation near {lean}`x`, whose curvature $`F = -db`
satisfies $`F + \star F = (r / 4) \omega - r q(\chi) - \eta` at {lean}`x`, with {lean}`ω` self-dual
of norm $`\sqrt{2}`. Then its component $`\varphi = P_{\alpha} \chi` on the canonical line
satisfies, at {lean}`x`, in any orthonormal basis,

$`\sum_k \nabla_{e_k} \nabla_{e_k} \varphi = (r / 4) (|\chi|^2 - 1) \varphi + P_{\alpha} C(i\eta) \chi / 2`.
-/
theorem sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq
    (hχ : ContDiffAt ℝ 2 χ x) (hb : DifferentiableAt ℝ b x)
    (hD : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0) {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • ω - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    ∑ k, covariantDeriv b
        (fun y ↦ covariantDeriv b (fun z ↦ cliffordProjection o ρ ω (χ z)) y (e k)) x (e k) =
      (r / 4 * (‖χ x‖ ^ 2 - 1)) • cliffordProjection o ρ ω (χ x) +
        (2⁻¹ : ℝ) • cliffordProjection o ρ ω (cliffordRestriction o ρ η (χ x)) := by
  rw [sum_covariantDeriv_covariantDeriv_continuousLinearMap_comp _ hχ hb e,
    sum_covariantDeriv_eq_of_add_hodgeStar_eq_positiveHalfSpinors o hQ hkl hρ h₂ hχ hb hD hF e]
  simp only [map_add, ContinuousLinearMap.map_smul_of_tower,
    cliffordProjection_cliffordProjection_neg_apply o ρ hQ hkl hω hω₂, smul_zero, add_zero]

include hQ hρ h₂ hω hω₂ in
/-- *The projected Weitzenböck equation for the complementary component.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq`, the
component $`\beta = P_{\beta} \chi` of {lean}`χ` on the complementary line satisfies, at {lean}`x`,
in any orthonormal basis,

$`\sum_k \nabla_{e_k} \nabla_{e_k} \beta = (r / 4) (|\chi|^2 + 1) \beta + P_{\beta} C(i\eta) \chi / 2`.
-/
theorem sum_covariantDeriv_cliffordProjection_neg_eq_of_add_hodgeStar_eq
    (hχ : ContDiffAt ℝ 2 χ x) (hb : DifferentiableAt ℝ b x)
    (hD : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0) {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • ω - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    ∑ k, covariantDeriv b
        (fun y ↦ covariantDeriv b (fun z ↦ cliffordProjection o ρ (-ω) (χ z)) y (e k)) x (e k) =
      (r / 4 * (‖χ x‖ ^ 2 + 1)) • cliffordProjection o ρ (-ω) (χ x) +
        (2⁻¹ : ℝ) • cliffordProjection o ρ (-ω) (cliffordRestriction o ρ η (χ x)) := by
  rw [sum_covariantDeriv_covariantDeriv_continuousLinearMap_comp _ hχ hb e,
    sum_covariantDeriv_eq_of_add_hodgeStar_eq_positiveHalfSpinors o hQ hkl hρ h₂ hχ hb hD hF e]
  simp only [map_add, ContinuousLinearMap.map_smul_of_tower,
    cliffordProjection_neg_cliffordProjection_neg_apply o ρ hQ hkl hω hω₂]
  module

/-! ### The Laplacians of $`|\varphi|^2` and $`|\beta|^2` -/

include hρ in
/-- Pairing the projected equation with its own component: for a projection $`P` fixing
$`\sigma = P \psi`, self-adjoint by {lean}`hρ`,
$`\operatorname{Re} \langle \sigma, c \sigma + P z / 2 \rangle = c |\sigma|^2 + \operatorname{Re} \langle \sigma, z \rangle / 2`.
-/
private theorem re_inner_smul_add_smul_cliffordProjection {ω' : ⋀[ℝ]^2 V}
    {σ : positiveHalfSpinors o ρ} (hσ : cliffordProjection o ρ ω' σ = σ) (c : ℝ)
    (z : positiveHalfSpinors o ρ) :
    (⟪σ, c • σ + (2⁻¹ : ℝ) • cliffordProjection o ρ ω' z⟫_ℂ).re =
      c * ‖σ‖ ^ 2 + (⟪σ, z⟫_ℂ).re / 2 := by
  have hsym := (isSelfAdjoint_cliffordProjection o ω' hρ).isSymmetric σ z
  simp only [ContinuousLinearMap.coe_coe, hσ] at hsym
  have hσσ : (⟪σ, σ⟫_ℂ).re = ‖σ‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [inner_add_right, inner_smul_right_eq_smul, inner_smul_right_eq_smul, ← hsym]
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hσσ]
  ring

include hQ hρ h₂ hω hω₂ in
/-- *The Laplacian of $`|\varphi|^2` for the canonical component.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq`, the
component $`\varphi = P_{\alpha} \chi` satisfies, at {lean}`x`, in any orthonormal basis,

$`\Delta |\varphi|^2 / 2 = \sum_k |\nabla_{e_k} \varphi|^2 + (r / 4) (|\chi|^2 - 1) |\varphi|^2 + \operatorname{Re} \langle \varphi, C(i\eta) \chi \rangle / 2`.
-/
theorem laplacian_norm_sq_cliffordProjection_eq_of_add_hodgeStar_eq
    (hχ : ContDiffAt ℝ 2 χ x) (hb : DifferentiableAt ℝ b x)
    (hD : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0) {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • ω - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    Δ (fun y ↦ ‖cliffordProjection o ρ ω (χ y)‖ ^ 2) x / 2 =
      ∑ k, ‖covariantDeriv b (fun y ↦ cliffordProjection o ρ ω (χ y)) x (e k)‖ ^ 2 +
        r / 4 * (‖χ x‖ ^ 2 - 1) * ‖cliffordProjection o ρ ω (χ x)‖ ^ 2 +
        (⟪cliffordProjection o ρ ω (χ x), cliffordRestriction o ρ η (χ x)⟫_ℂ).re / 2 := by
  have hφ : ContDiffAt ℝ 2 (fun y ↦ cliffordProjection o ρ ω (χ y)) x :=
    hχ.continuousLinearMap_comp ((cliffordProjection o ρ ω).restrictScalars ℝ)
  rw [laplacian_norm_sq_eq hφ hb e, Finset.sum_add_distrib, ← Complex.re_sum, ← inner_sum,
    sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq o hQ hkl hρ h₂ hω hω₂ hχ hb hD hF
      e,
    re_inner_smul_add_smul_cliffordProjection o hρ
      (cliffordProjection_cliffordProjection_apply o ρ hQ hkl hω hω₂ (χ x))]
  ring

include hQ hρ h₂ hω hω₂ in
/-- *The Laplacian of $`|\beta|^2` for the complementary component.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq`, the
component $`\beta = P_{\beta} \chi` satisfies, at {lean}`x`, in any orthonormal basis,

$`\Delta |\beta|^2 / 2 = \sum_k |\nabla_{e_k} \beta|^2 + (r / 4) (|\chi|^2 + 1) |\beta|^2 + \operatorname{Re} \langle \beta, C(i\eta) \chi \rangle / 2`.
-/
theorem laplacian_norm_sq_cliffordProjection_neg_eq_of_add_hodgeStar_eq
    (hχ : ContDiffAt ℝ 2 χ x) (hb : DifferentiableAt ℝ b x)
    (hD : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0) {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • ω - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    Δ (fun y ↦ ‖cliffordProjection o ρ (-ω) (χ y)‖ ^ 2) x / 2 =
      ∑ k, ‖covariantDeriv b (fun y ↦ cliffordProjection o ρ (-ω) (χ y)) x (e k)‖ ^ 2 +
        r / 4 * (‖χ x‖ ^ 2 + 1) * ‖cliffordProjection o ρ (-ω) (χ x)‖ ^ 2 +
        (⟪cliffordProjection o ρ (-ω) (χ x), cliffordRestriction o ρ η (χ x)⟫_ℂ).re / 2 := by
  have hβ : ContDiffAt ℝ 2 (fun y ↦ cliffordProjection o ρ (-ω) (χ y)) x :=
    hχ.continuousLinearMap_comp ((cliffordProjection o ρ (-ω)).restrictScalars ℝ)
  rw [laplacian_norm_sq_eq hβ hb e, Finset.sum_add_distrib, ← Complex.re_sum, ← inner_sum,
    sum_covariantDeriv_cliffordProjection_neg_eq_of_add_hodgeStar_eq o hQ hkl hρ h₂ hω hω₂ hχ hb
      hD hF e,
    re_inner_smul_add_smul_cliffordProjection o hρ
      (cliffordProjection_neg_cliffordProjection_neg_apply o ρ hQ hkl hω hω₂ (χ x))]
  ring

/-! ### Taubes's projected inequalities -/

include hQ hρ in
/-- From a projected identity to a projected inequality: if
$`L / 2 = S + c |\sigma|^2 + \operatorname{Re} \langle \sigma, C(i\eta) \psi \rangle / 2`, then,
since $`|\psi| \le |P_{\alpha} \psi| + |P_{\beta} \psi|`,
$`|-L / 2 + S + c |\sigma|^2| \le (\sqrt{2} / 2) |\eta| |\sigma| (|P_{\alpha} \psi| + |P_{\beta} \psi|)`.
-/
private theorem abs_neg_div_two_add_le_of_eq {L S c : ℝ} {η : ⋀[ℝ]^2 V}
    {σ ψ : positiveHalfSpinors o ρ}
    (h : L / 2 = S + c * ‖σ‖ ^ 2 + (⟪σ, cliffordRestriction o ρ η ψ⟫_ℂ).re / 2) :
    |-L / 2 + S + c * ‖σ‖ ^ 2| ≤
      √2 / 2 * ‖η‖ * ‖σ‖ * (‖cliffordProjection o ρ ω ψ‖ + ‖cliffordProjection o ρ (-ω) ψ‖) := by
  have hs := norm_add_le (cliffordProjection o ρ ω ψ) (cliffordProjection o ρ (-ω) ψ)
  rw [cliffordProjection_apply_add_cliffordProjection_neg_apply] at hs
  have hre := abs_re_inner_cliffordRestriction_apply_le o hQ hρ η ψ σ
  have hmono : √2 * ‖η‖ * ‖ψ‖ * ‖σ‖ ≤
      √2 * ‖η‖ * ‖σ‖ * (‖cliffordProjection o ρ ω ψ‖ + ‖cliffordProjection o ρ (-ω) ψ‖) := by
    rw [mul_right_comm (√2 * ‖η‖)]
    gcongr
  have hL : -L / 2 + S + c * ‖σ‖ ^ 2 = -((⟪σ, cliffordRestriction o ρ η ψ⟫_ℂ).re / 2) := by
    rw [neg_div, h]
    ring
  rw [hL, abs_neg, abs_div, abs_two]
  linarith

include hQ hρ h₂ hω hω₂ in
/-- *Taubes's projected inequality for the canonical component.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq`, the
components $`\varphi = P_{\alpha} \chi` and $`\beta = P_{\beta} \chi` satisfy, at {lean}`x`, in any
orthonormal basis,

$`|-\Delta |\varphi|^2 / 2 + \sum_k |\nabla_{e_k} \varphi|^2 + (r / 4) (|\varphi|^2 + |\beta|^2 - 1) |\varphi|^2| \le (\sqrt{2} / 2) |\eta| |\varphi| (|\varphi| + |\beta|)`.

The constant $`\sqrt{2} |\eta| / 2` does not depend on {lean}`r`. -/
theorem abs_neg_laplacian_norm_sq_div_two_add_le_canonical
    (hχ : ContDiffAt ℝ 2 χ x) (hb : DifferentiableAt ℝ b x)
    (hD : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0) {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • ω - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    |-Δ (fun y ↦ ‖cliffordProjection o ρ ω (χ y)‖ ^ 2) x / 2 +
        ∑ k, ‖covariantDeriv b (fun y ↦ cliffordProjection o ρ ω (χ y)) x (e k)‖ ^ 2 +
        r / 4 * (‖cliffordProjection o ρ ω (χ x)‖ ^ 2 +
          ‖cliffordProjection o ρ (-ω) (χ x)‖ ^ 2 - 1) * ‖cliffordProjection o ρ ω (χ x)‖ ^ 2| ≤
      √2 / 2 * ‖η‖ * ‖cliffordProjection o ρ ω (χ x)‖ *
        (‖cliffordProjection o ρ ω (χ x)‖ + ‖cliffordProjection o ρ (-ω) (χ x)‖) := by
  rw [← norm_sq_eq_add_norm_sq_cliffordProjection o hQ hkl hω hω₂ hρ (χ x)]
  exact abs_neg_div_two_add_le_of_eq o hQ hρ
    (laplacian_norm_sq_cliffordProjection_eq_of_add_hodgeStar_eq o hQ hkl hρ h₂ hω hω₂ hχ hb hD hF
      e)

include hQ hρ h₂ hω hω₂ in
/-- *Taubes's projected inequality for the complementary component.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_covariantDeriv_cliffordProjection_eq_of_add_hodgeStar_eq`, the
components $`\varphi = P_{\alpha} \chi` and $`\beta = P_{\beta} \chi` satisfy, at {lean}`x`, in any
orthonormal basis,

$`|-\Delta |\beta|^2 / 2 + \sum_k |\nabla_{e_k} \beta|^2 + (r / 4) (|\varphi|^2 + |\beta|^2 + 1) |\beta|^2| \le (\sqrt{2} / 2) |\eta| |\beta| (|\varphi| + |\beta|)`.

The constant $`\sqrt{2} |\eta| / 2` does not depend on {lean}`r`. -/
theorem abs_neg_laplacian_norm_sq_div_two_add_le_complement
    (hχ : ContDiffAt ℝ 2 χ x) (hb : DifferentiableAt ℝ b x)
    (hD : flatDirac ρ b (fun y ↦ (χ y : W)) =ᶠ[𝓝 x] 0) {r : ℝ} {η : ⋀[ℝ]^2 V}
    (hF : (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      (r / 4) • ω - r • (quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 V) - η)
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    |-Δ (fun y ↦ ‖cliffordProjection o ρ (-ω) (χ y)‖ ^ 2) x / 2 +
        ∑ k, ‖covariantDeriv b (fun y ↦ cliffordProjection o ρ (-ω) (χ y)) x (e k)‖ ^ 2 +
        r / 4 * (‖cliffordProjection o ρ ω (χ x)‖ ^ 2 +
          ‖cliffordProjection o ρ (-ω) (χ x)‖ ^ 2 + 1) *
          ‖cliffordProjection o ρ (-ω) (χ x)‖ ^ 2| ≤
      √2 / 2 * ‖η‖ * ‖cliffordProjection o ρ (-ω) (χ x)‖ *
        (‖cliffordProjection o ρ ω (χ x)‖ + ‖cliffordProjection o ρ (-ω) (χ x)‖) := by
  rw [← norm_sq_eq_add_norm_sq_cliffordProjection o hQ hkl hω hω₂ hρ (χ x)]
  exact abs_neg_div_two_add_le_of_eq o hQ hρ
    (laplacian_norm_sq_cliffordProjection_neg_eq_of_add_hodgeStar_eq o hQ hkl hρ h₂ hω hω₂ hχ hb hD
      hF e)

end TauCeti.SeibergWitten
