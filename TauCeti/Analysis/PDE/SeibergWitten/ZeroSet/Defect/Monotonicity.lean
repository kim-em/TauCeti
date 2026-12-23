/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Energy
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Monotonicity
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Hermitian
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mass
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's monotonicity inequality from the projected curvature equation

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta` and real curvature
form $`F = i F_a`, and its defect energy on a set $`U` is
$`E_r(U) = (r / 4) \int_U |1 - |\alpha|^2 - |\beta|^2|`
({name}`TauCeti.SeibergWitten.defectMeasure`). Taubes's monotonicity formula says that the defect
energy $`E(\sigma) = E_r(B_{\sigma})` of the balls about any centre satisfies the differential
inequality

$`E(\sigma) \le (\sigma / 2) (1 + C_1 r^{-1/2}) E'(\sigma) + K \sigma^4`,

with constants independent of $`r`, of the solution and of the centre. In a flat chart, a Hermitian
four-space with Kähler form $`\omega`, this file derives it for every closed $`C^1` two-form $`F`
and continuous fields $`\alpha`, $`\beta` (with values in any normed groups) satisfying, on a ball
$`B_R`, only the following inputs of Taubes's argument:

* the $`\omega`-component of the curvature equation,
  $`\langle \omega, F \rangle / 2 = (r / 8) (1 - |\alpha|^2 + |\beta|^2)` up to an error at most
  $`P`, which is the forcing and background term;
* $`|\alpha|^2 + |\beta|^2 \le 1 + C / r` and $`r |\beta|^2 \le B`;
* the coarse anti-self-dual bound $`|F^-| \le (r / (4 \sqrt{2})) (1 + C_1 r^{-1/2}) w_+ + K_0`,
  where $`w_+ = \max(1 - |\alpha|^2, 0)`.

The conclusion holds at every radius $`\sigma \in (0, R)`, with
$`K = \max(C / 2 + 2 P, K_1) \cdot (|S| / 2 + |B_1|)` and
$`K_1 = (1 + C_1) B / 4 + B / 8 + P + K_0 / \sqrt{2}`, where $`B` is the bound on $`r |\beta|^2`
({forward}`TauCeti.SeibergWitten.toReal_defectMeasure_closedBall_le_mul_deriv_add`). Unlike
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.FlatChart")}`TauCeti.SeibergWitten.measure_closedBall_le_mul_deriv_add_of_add_hodgeStar_eq`,
which is derived from it, the statement involves no spinor module: the rest of the self-dual part of
the curvature equation is not used.

The proof feeds two pointwise comparisons into the monotonicity inequality for a density
({name}`TauCeti.SeibergWitten.measure_closedBall_le_mul_deriv_add`). With
$`d = (r / 4) |1 - |\alpha|^2 - |\beta|^2|` the defect density and
$`\varepsilon = C_1 r^{-1/2} \le C_1`, the projected curvature equation and the bound on $`|\chi|^2`
give $`\langle \omega, F \rangle \ge d - C / 2 - 2 P`
({name}`TauCeti.SeibergWitten.div_mul_abs_one_sub_sub_le_add_of_abs_sub_le`). The largest value of
the Hermitian part $`F(v, J v)` on unit vectors is
$`\langle \omega, F \rangle / 2 + |F^-| / \sqrt{2}`, which the anti-self-dual bound and
$`r |\beta|^2 \le B` bound by $`(1 + \varepsilon) d + K_1`
({name}`TauCeti.SeibergWitten.hermitianForm_apply_self_le_of_abs_inner_div_two_sub_le`).

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Propositions 3.1–3.2.
-/

public section

noncomputable section

open Metric MeasureTheory Module ContinuousAlternatingMap Set
open scoped RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = 4)]
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V} {o : Orientation ℝ V (Fin 4)}
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o)
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]

include h₀ h₂ hkl he in
/-- *Taubes's monotonicity inequality for the defect energy.* Let {lean}`F` be a closed $`C^1`
two-form field on the ball $`B_R = \operatorname{ball}(x_0, R)` of a Hermitian four-space, with
Kähler form $`\omega` and anti-self-dual part $`F^- = (F - \star F) / 2`, and let {lean}`α`,
{lean}`β` be continuous on $`B_R`. Suppose that on $`B_R`, for some $`r \ge 1`:

* $`|\langle \omega, F \rangle / 2 - (r / 8) (1 - |\alpha|^2 + |\beta|^2)| \le P`,
* $`|\alpha|^2 + |\beta|^2 \le 1 + C / r` and $`r |\beta|^2 \le B`,
* $`|F^-| \le (r / (4 \sqrt{2})) (1 + C_1 / \sqrt{r}) \max(1 - |\alpha|^2, 0) + K_0`,

with $`C, C_1 \ge 0`. Then the defect energy $`E(\rho) = E_r(B_{\rho})` satisfies, at every
$`\sigma \in (0, R)`,

$`E(\sigma) \le (\sigma / 2) (1 + C_1 / \sqrt{r}) E'(\sigma) + K \sigma^4`,

with $`K = \max (C / 2 + 2 P) ((1 + C_1) B / 4 + B / 8 + P + K_0 / \sqrt{2}) (|S| / 2 + |B_1|)`,
which does not depend on {lean}`r`, on the fields or on {lean}`x₀`. -/
theorem toReal_defectMeasure_closedBall_le_mul_deriv_add {F : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    {α : V → G} {β : V → H} {x₀ : V} {r R C B P C₁ K₀ σ : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hC₁ : 0 ≤ C₁) (hF : ∀ x ∈ ball x₀ R, ContDiffAt ℝ 1 F x)
    (hdF : ∀ x ∈ ball x₀ R, extDeriv F x = 0)
    (hα : ContinuousOn α (ball x₀ R)) (hβ : ContinuousOn β (ball x₀ R))
    (hcurv : ∀ x ∈ ball x₀ R, |⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 -
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2)| ≤ P)
    (hχ : ∀ x ∈ ball x₀ R, ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβB : ∀ x ∈ ball x₀ R, r * ‖β x‖ ^ 2 ≤ B)
    (hasd : ∀ x ∈ ball x₀ R, ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ ≤
      r / (4 * √2) * (1 + C₁ / √r) * max (1 - ‖α x‖ ^ 2) 0 + K₀)
    (hσ : σ ∈ Ioo 0 R) :
    (defectMeasure μ r α β (closedBall x₀ σ)).toReal ≤
      σ / 2 * (1 + C₁ / √r) *
          deriv (fun ρ ↦ (defectMeasure μ r α β (closedBall x₀ ρ)).toReal) σ +
        max (C / 2 + 2 * P) ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2) *
          (μ.toSphere.real univ / 2 + μ.real (ball (0 : V) 1)) * σ ^ 4 := by
  set K := max (C / 2 + 2 * P) ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2)
  have hr0 : 0 < r := by linarith
  -- The curvature equation and the bound on `|χ|²` bound `⟪ω, F⟫` below by the defect density.
  have hω (x : V) (hx : x ∈ ball x₀ R) :
      r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ≤ F x ![e 0, e 1] + F x ![e 2, e 3] + K := by
    rw [← AlmostComplexStructure.inner_kahlerForm_alternatingFormEquiv_symm h₀ h₂]
    linarith [div_mul_abs_one_sub_sub_le_add_of_abs_sub_le hr0 hC (sq_nonneg ‖β x‖) (hχ x hx)
      (hcurv x hx), le_max_left (C / 2 + 2 * P) ((1 + C₁) * B / 4 + B / 8 + P + K₀ / √2)]
  -- The largest Hermitian value `⟪ω, F⟫ / 2 + ‖F⁻‖ / √2` is bounded by the defect density.
  have hB (x : V) (hx : x ∈ ball x₀ R) (v : V) : F x ![v, J v] ≤
      ((1 + C₁ / √r) * (r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|) + K) * ‖v‖ ^ 2 := by
    have h := hermitianForm_apply_self_le_of_abs_inner_div_two_sub_le h₀ h₂ hkl he hr
      (sq_nonneg ‖β x‖) hC₁ (hcurv x hx) (hβB x hx) (hasd x hx) v
    rw [AlmostComplexStructure.hermitianForm_apply_self, inner_alternatingFormEquiv_symm_ιMulti]
      at h
    exact h.trans (mul_le_mul_of_nonneg_right (by gcongr; exact le_max_right _ _) (sq_nonneg _))
  have hd : ContinuousOn (fun x ↦ r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|) (ball x₀ R) :=
    continuousOn_const.mul ((continuousOn_const.sub (hα.norm.pow 2)).sub (hβ.norm.pow 2)).abs
  rw [defectMeasure_def]
  exact measure_closedBall_le_mul_deriv_add (μ := μ) h₀ h₂ hF hdF hd (fun x _ ↦ by positivity) hω
    (fun x hx ↦ hB x (sphere_subset_closedBall.trans (closedBall_subset_ball hσ.2) hx)) hσ

end TauCeti.SeibergWitten
