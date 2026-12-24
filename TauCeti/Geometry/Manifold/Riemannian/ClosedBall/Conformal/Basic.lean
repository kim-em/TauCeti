/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SquaredDistance
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Conformal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.OutwardUnitNormal
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Conformal.Weingarten
public import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.Weingarten
import scripts.DocRoles

set_option doc.verso true

/-!
# Conformal changes of the Euclidean metric on the closed unit ball

Let $`B` be the closed unit ball of a real inner product space $`E` of dimension $`n + 1`, with its
Euclidean metric $`g` ({name}`TauCeti.closedBallEuclideanMetric`), whose boundary sphere has
$`\mathrm{II} = h`. For an analytic function $`\Phi : E \to \mathbb{R}` positive on $`B`, the
conformal law of the second fundamental form
({name}`Bundle.ContMDiffRiemannianMetric.boundarySecondFundamentalForm_rescale`) for
$`\hat{g} = \Phi g` reads, at $`q \in \partial B`, where the inward unit normal is $`-q`,

    II^ĝ_q = √(Φ q) (1 + (2 Φ q)⁻¹ DΦ(q) q) h_q

({forward}`TauCeti.boundarySecondFundamentalForm_closedBall_rescale`). In particular, with
$`\hat{g} = e^{2\varphi} g`:

* $`\varphi = \log c` for a constant $`c > 0`, that is $`\hat{g} = c^2 g`:
  $`\mathrm{II}^{\hat{g}} = c h`, so for instance $`\hat{g} = 4 g` gives
  $`\mathrm{II}^{\hat{g}} = 2h`
  ({forward}`TauCeti.boundarySecondFundamentalForm_closedBall_rescale_const`);
* $`\hat{g} = e^{\alpha|x|^2} g` for $`\alpha : \mathbb{R}`:
  $`\mathrm{II}^{\hat{g}} = e^{\alpha/2} (1 + \alpha) h`
  ({forward}`TauCeti.boundarySecondFundamentalForm_closedBall_rescale_exp_mul_norm_sq`). For
  $`\alpha = -2`, that is $`\varphi = -|x|^2`, $`d\varphi(\nu_{\mathrm{in}}) = 2` on the sphere and
  $`\mathrm{II}^{\hat{g}} = e^{-1} (1 - 2) h = -e^{-1} h`
  ({forward}`TauCeti.boundarySecondFundamentalForm_closedBall_rescale_exp_neg_two_mul_norm_sq`). The
  wrong sign $`e^{\varphi} (\mathrm{II} + d\varphi(\nu_{\mathrm{in}}) h)` would give $`3 e^{-1} h`.
  For $`\alpha = -1` the sphere is totally geodesic, $`\mathrm{II}^{\hat{g}} = 0`
  ({forward}`TauCeti.boundarySecondFundamentalForm_closedBall_rescale_exp_neg_one_mul_norm_sq_eq_zero`);
* $`\hat{g} = e^{\alpha(|x|^2 - 1)^2} g` for $`\alpha : \mathbb{R}`, which for $`\alpha = 2` is
  $`\varphi = (|x|^2 - 1)^2`: $`\varphi = 0` and $`d\varphi = 0` on the sphere, so
  $`\mathrm{II}^{\hat{g}} = \mathrm{II} = h`
  ({forward}`TauCeti.boundarySecondFundamentalForm_closedBall_rescale_exp_mul_norm_sq_sub_one_sq`).

For $`n \ge 1` the mean curvature of the sphere, $`1` for $`g`, becomes
$`H^{\hat{g}}_q = \left(\sqrt{\Phi(q)}\right)^{-1} \left(1 + (2 \Phi(q))^{-1} D\Phi(q)(q)\right)`
({forward}`TauCeti.boundaryMeanCurvature_closedBall_rescale`), so
$`H^{\hat{g}} = e^{-\alpha/2} (1 + \alpha)` for $`\hat{g} = e^{\alpha|x|^2} g`
({forward}`TauCeti.boundaryMeanCurvature_closedBall_rescale_exp_mul_norm_sq`). For the closed unit
disc with $`\varphi = -|x|^2` this is $`H^{\hat{g}} = e (1 - 2) = -e`
({forward}`TauCeti.boundaryMeanCurvature_closedBall_rescale_exp_neg_two_mul_norm_sq`).
-/

public section

open Bundle Metric Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = n + 1)]

/-- A boundary point of the closed unit ball lies on the unit sphere. -/
private theorem norm_boundary_closedBall (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :
    ‖((q : closedBall (0 : E) 1) : E)‖ = 1 :=
  (isBoundaryPoint_closedBall_iff (n := n + 1)).mp q.property

/-- For a differentiable $`\Phi : E \to \mathbb{R}`, the derivative of {lean}`Φ` along the inward
unit normal $`-q` of the sphere at $`q \in \partial B` is $`-D\Phi(q)(q)`. -/
private theorem mvfderiv_comp_subtypeVal_inwardUnitNormal_closedBall {Φ : E → ℝ}
    (hΦ : Differentiable ℝ Φ) (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :
    mvfderiv (𝓡∂ (n + 1)) (Φ ∘ Subtype.val) (q : closedBall (0 : E) 1) (inwardUnitNormal q) =
      -fderiv ℝ Φ q q := by
  rw [mvfderiv_comp_apply_of_differentiableAt (hΦ _)
      ((contMDiff_subtypeVal_closedBall (k := 1)).mdifferentiableAt one_ne_zero),
    inwardUnitNormal_def, map_neg, mvfderiv_outwardUnitNormal_closedBall, map_neg]

/-- *The second fundamental form of the sphere under a conformal change of the Euclidean metric of
the ball.* For an analytic $`\Phi : E \to \mathbb{R}` positive on the ball and $`\hat{g} = \Phi g`,
at $`q \in \partial B`,
$`\mathrm{II}^{\hat{g}}_q(u, w) = \sqrt{\Phi(q)} \left(1 + (2 \Phi(q))^{-1} D\Phi(q)(q)\right) h_q(u, w)`,
where $`h_q(u, w) = \langle d\iota(u), d\iota(w) \rangle` is the induced metric of $`g`. -/
theorem boundarySecondFundamentalForm_closedBall_rescale {Φ : E → ℝ} (hΦ : ContDiff ℝ ω Φ)
    (hΦ_pos : ∀ x ∈ closedBall (0 : E) 1, 0 < Φ x)
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale (Φ ∘ Subtype.val)
          (hΦ.contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun x ↦ hΦ_pos x x.property).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundarySecondFundamentalForm q u w) =
    √(Φ q) * (1 + (2 * Φ q)⁻¹ * fderiv ℝ Φ q q) * boundaryInducedForm q u w := by
  set x : closedBall (0 : E) 1 := (q : closedBall (0 : E) 1)
  set ι := (Subtype.val : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) → closedBall (0 : E) 1)
  have hd := mvfderiv_comp_subtypeVal_inwardUnitNormal_closedBall (hΦ.differentiable (by simp)) q
  refine (Bundle.ContMDiffRiemannianMetric.boundarySecondFundamentalForm_rescale
    closedBallEuclideanMetric _ _ le_top q u w).trans ?_
  -- The `letI` around the unscaled metric is definitionally the instance of the closed ball,
  -- `closedBallEuclideanMetric.inner` is definitionally its inner product and
  -- `(Φ ∘ Subtype.val) x` is `Φ x`; `rw` cannot see through the `letI`-bound instances, so the
  -- right side of the conformal law is restated in terms of the global instances.
  change √(Φ x) * (boundarySecondFundamentalForm q u w -
    (2 * Φ x)⁻¹ * mvfderiv (𝓡∂ (n + 1)) (Φ ∘ Subtype.val) x (inwardUnitNormal q) *
      ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1)) ι q u,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1)) ι q w⟫) = _
  rw [boundarySecondFundamentalForm_closedBall, hd, boundaryInducedForm_apply]
  ring

/-- *Constant rescaling.* For a constant $`c > 0` and $`\hat{g} = c^2 g = e^{2 \log c} g` on the
closed unit ball, $`\mathrm{II}^{\hat{g}} = c h`; for instance $`\hat{g} = 4 g` gives
$`\mathrm{II}^{\hat{g}} = 2 h`. -/
theorem boundarySecondFundamentalForm_closedBall_rescale_const {c : ℝ} (hc : 0 < c)
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale (fun _ ↦ c ^ 2) contMDiff_const
          fun _ ↦ pow_pos hc 2).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundarySecondFundamentalForm q u w) =
    c * boundaryInducedForm q u w := by
  refine (Bundle.ContMDiffRiemannianMetric.boundarySecondFundamentalForm_rescale_const
    closedBallEuclideanMetric le_top hc q u w).trans ?_
  -- The `letI` around the unscaled metric is definitionally the instance of the closed ball;
  -- restate the goal with the global instance so that `rw` can reach it.
  change c * boundarySecondFundamentalForm q u w = _
  rw [boundarySecondFundamentalForm_closedBall, boundaryInducedForm_apply]

/-- On the unit sphere, $`x \mapsto e^{\alpha|x|^2}` has derivative $`2 \alpha e^{\alpha}` in the
radial direction. -/
private theorem fderiv_exp_mul_norm_sq_apply_self (α : ℝ) {x : E} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : E ↦ Real.exp (α * ‖y‖ ^ 2)) x x = 2 * α * Real.exp α := by
  rw [(by simpa using hasFDerivAt_exp_neg_mul_norm_sub_sq (-α) (0 : E) x :
    HasFDerivAt _ ((2 * α * Real.exp (α * ‖x‖ ^ 2)) • innerSL ℝ x) x).fderiv]
  simp [hx]

/-- *The conformal factor $`e^{\alpha|x|^2}`.* For $`\alpha : \mathbb{R}` and
$`\hat{g} = e^{\alpha|x|^2} g` on the closed unit ball,
$`\mathrm{II}^{\hat{g}} = e^{\alpha/2} (1 + \alpha) h`. -/
theorem boundarySecondFundamentalForm_closedBall_rescale_exp_mul_norm_sq (α : ℝ)
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (α * ‖y‖ ^ 2)) ∘ Subtype.val)
          ((contDiff_exp_mul_norm_sq α).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundarySecondFundamentalForm q u w) =
    Real.exp (α / 2) * (1 + α) * boundaryInducedForm q u w := by
  have hq := norm_boundary_closedBall q
  refine (boundarySecondFundamentalForm_closedBall_rescale
    (contDiff_exp_mul_norm_sq α) (fun _ _ ↦ Real.exp_pos _) q u w).trans ?_
  rw [fderiv_exp_mul_norm_sq_apply_self α hq, hq, one_pow, mul_one, ← Real.exp_half]
  field_simp

/-- *The conformal factor $`e^{-2|x|^2}`.* For $`\hat{g} = e^{-2|x|^2} g` on the closed unit ball,
$`d\varphi(\nu_{\mathrm{in}}) = 2` on the sphere and
$`\mathrm{II}^{\hat{g}} = e^{-1} (1 - 2) h = -e^{-1} h`; this is the case $`\alpha = -2` of
{name}`boundarySecondFundamentalForm_closedBall_rescale_exp_mul_norm_sq`. -/
theorem boundarySecondFundamentalForm_closedBall_rescale_exp_neg_two_mul_norm_sq
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (-2 * ‖y‖ ^ 2)) ∘ Subtype.val)
          ((contDiff_exp_mul_norm_sq (-2)).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundarySecondFundamentalForm q u w) =
    -Real.exp (-1) * boundaryInducedForm q u w := by
  refine (boundarySecondFundamentalForm_closedBall_rescale_exp_mul_norm_sq (-2) q u w).trans ?_
  norm_num

/-- *The conformal factor $`e^{-|x|^2}`.* For $`\hat{g} = e^{-|x|^2} g` on the closed unit ball,
$`\mathrm{II}^{\hat{g}} = e^{-1/2} (1 - 1) h = 0`: the unit sphere is totally geodesic. This is the
case $`\alpha = -1` of {name}`boundarySecondFundamentalForm_closedBall_rescale_exp_mul_norm_sq`. -/
theorem boundarySecondFundamentalForm_closedBall_rescale_exp_neg_one_mul_norm_sq_eq_zero
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (-1 * ‖y‖ ^ 2)) ∘ Subtype.val)
          ((contDiff_exp_mul_norm_sq (-1)).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundarySecondFundamentalForm q u w) = 0 := by
  refine (boundarySecondFundamentalForm_closedBall_rescale_exp_mul_norm_sq (-1) q u w).trans ?_
  norm_num

/-- On the unit sphere, $`x \mapsto e^{\alpha(|x|^2 - 1)^2}` has derivative $`0` in the radial
direction. -/
private theorem fderiv_exp_mul_norm_sq_sub_one_sq_apply_self (α : ℝ) {x : E} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : E ↦ Real.exp (α * (‖y‖ ^ 2 - 1) ^ 2)) x x = 0 := by
  rw [(hasFDerivAt_exp_mul_norm_sq_sub_sq α 1 x).fderiv]
  simp [hx]

/-- *The conformal factor $`e^{\alpha(|x|^2 - 1)^2}`.* For $`\alpha : \mathbb{R}` and
$`\hat{g} = e^{\alpha(|x|^2 - 1)^2} g` on the closed unit ball, $`\varphi` and $`d\varphi` vanish on
the sphere, so $`\mathrm{II}^{\hat{g}} = \mathrm{II} = h`. The case $`\alpha = 2` is
$`\hat{g} = e^{2\varphi} g` with $`\varphi = (|x|^2 - 1)^2`. -/
theorem boundarySecondFundamentalForm_closedBall_rescale_exp_mul_norm_sq_sub_one_sq (α : ℝ)
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (α * (‖y‖ ^ 2 - 1) ^ 2)) ∘ Subtype.val)
          ((contDiff_exp_mul_norm_sq_sub_sq α 1).contMDiff.comp
            contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundarySecondFundamentalForm q u w) =
    boundaryInducedForm q u w := by
  have hq := norm_boundary_closedBall q
  refine (boundarySecondFundamentalForm_closedBall_rescale
    (contDiff_exp_mul_norm_sq_sub_sq α 1) (fun _ _ ↦ Real.exp_pos _) q u w).trans ?_
  simp [fderiv_exp_mul_norm_sq_sub_one_sq_apply_self α hq, hq]

/-- *The mean curvature of the sphere under a conformal change of the Euclidean metric of the ball.*
For $`n \ge 1`, an analytic $`\Phi : E \to \mathbb{R}` positive on the ball and $`\hat{g} = \Phi g`,
at $`q \in \partial B`,
$`H^{\hat{g}}_q = \left(\sqrt{\Phi(q)}\right)^{-1} \left(1 + (2 \Phi(q))^{-1} D\Phi(q)(q)\right)`.
-/
theorem boundaryMeanCurvature_closedBall_rescale [NeZero n] {Φ : E → ℝ} (hΦ : ContDiff ℝ ω Φ)
    (hΦ_pos : ∀ x ∈ closedBall (0 : E) 1, 0 < Φ x)
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale (Φ ∘ Subtype.val)
          (hΦ.contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun x ↦ hΦ_pos x x.property).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundaryMeanCurvature q) =
    (√(Φ q))⁻¹ * (1 + (2 * Φ q)⁻¹ * fderiv ℝ Φ q q) := by
  set x : closedBall (0 : E) 1 := (q : closedBall (0 : E) 1)
  have hd := mvfderiv_comp_subtypeVal_inwardUnitNormal_closedBall (hΦ.differentiable (by simp)) q
  refine (Bundle.ContMDiffRiemannianMetric.boundaryMeanCurvature_rescale
    closedBallEuclideanMetric _ _ le_top (NeZero.ne n) q).trans ?_
  -- As in `boundarySecondFundamentalForm_closedBall_rescale`, the `letI` around the unscaled
  -- metric is definitionally the instance of the closed ball; restate the right side with the
  -- global instances so that `rw` can reach it.
  change (√(Φ x))⁻¹ * (boundaryMeanCurvature q -
    (2 * Φ x)⁻¹ * mvfderiv (𝓡∂ (n + 1)) (Φ ∘ Subtype.val) x (inwardUnitNormal q)) = _
  rw [boundaryMeanCurvature_closedBall, hd]
  ring

/-- *Mean curvature for the conformal factor $`e^{\alpha|x|^2}`.* For $`n \ge 1`,
$`\alpha : \mathbb{R}` and $`\hat{g} = e^{\alpha|x|^2} g` on the closed unit ball,
$`H^{\hat{g}} = e^{-\alpha/2} (1 + \alpha)`. -/
theorem boundaryMeanCurvature_closedBall_rescale_exp_mul_norm_sq [NeZero n] (α : ℝ)
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (α * ‖y‖ ^ 2)) ∘ Subtype.val)
          ((contDiff_exp_mul_norm_sq α).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundaryMeanCurvature q) =
    Real.exp (-(α / 2)) * (1 + α) := by
  have hq := norm_boundary_closedBall q
  refine (boundaryMeanCurvature_closedBall_rescale
    (contDiff_exp_mul_norm_sq α) (fun _ _ ↦ Real.exp_pos _) q).trans ?_
  rw [fderiv_exp_mul_norm_sq_apply_self α hq, hq, one_pow, mul_one, ← Real.exp_half,
    Real.exp_neg]
  field_simp

/-- *The mean curvature of the conformal disc.* For $`n \ge 1` and $`\hat{g} = e^{-2|x|^2} g` on the
closed unit ball, that is $`\varphi = -|x|^2`, $`H^{\hat{g}} = e (1 - 2) = -e`; in particular this
holds for the closed unit disc ($`n = 1`). -/
theorem boundaryMeanCurvature_closedBall_rescale_exp_neg_two_mul_norm_sq [NeZero n]
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (-2 * ‖y‖ ^ 2)) ∘ Subtype.val)
          ((contDiff_exp_mul_norm_sq (-2)).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundaryMeanCurvature q) =
    -Real.exp 1 := by
  refine (boundaryMeanCurvature_closedBall_rescale_exp_mul_norm_sq (-2) q).trans ?_
  norm_num

end TauCeti
