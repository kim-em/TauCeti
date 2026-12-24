/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Conformal.Weingarten
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal curvatures of the boundary under a conformal change

Let $`M` be a manifold with boundary modelled on the half-space $`\mathcal{R}\partial (n + 1)`, $`g`
a $`C^1` Riemannian metric on $`M` and $`\hat{g} = f g` its rescaling by a positive $`C^1` function
$`f`. At a boundary point $`q`, write $`c = (2 f(q))^{-1} \, df_q(\nu_{\mathrm{in}})`, with
$`\nu_{\mathrm{in}}` the inward unit normal of $`g`. The Weingarten map changes by
$`S^{\hat{g}}_q = (\sqrt{f(q)})^{-1} (S_q - c)`
({name}`Bundle.ContMDiffRiemannianMetric.boundaryWeingarten_rescale`). Since
$`x \mapsto (\sqrt{f q})^{-1} (x - c)` is increasing, the principal curvatures of {forward_lean}`ĝ`,
listed in decreasing order, are $`\kappa^{\hat{g}}_i = (\sqrt{f(q)})^{-1} (\kappa_i - c)` for the
principal curvatures $`\kappa_1 \ge \cdots \ge \kappa_n` of $`g`, with the same index
({forward}`Bundle.ContMDiffRiemannianMetric.boundaryPrincipalCurvatures_rescale`). For
$`f = e^{2\varphi}` this is
$`\kappa^{\hat{g}} = e^{-\varphi} (\kappa - d\varphi(\nu_{\mathrm{in}}))`.

The comparison rests on a characterisation of the principal curvatures that does not mention the
metric: they are the unique decreasing family $`\mu` for which some basis $`(b_i)` of
$`T_q\partial M` satisfies $`S_q b_i = \mu_i b_i`
({name}`TauCeti.boundaryPrincipalCurvatures_eq_of_eigenbasis`). The principal basis of $`g` is such
a basis for $`S^{\hat{g}}_q`, although it is not orthonormal for {forward_lean}`ĝ` unless
$`f(q) = 1`.

## Main statements

* {forward}`Bundle.ContMDiffRiemannianMetric.boundaryPrincipalCurvatures_rescale`:
  $`\kappa^{\hat{g}}_i = (\sqrt{f(q)})^{-1} (\kappa_i - (2 f(q))^{-1} \, df_q(\nu_{\mathrm{in}}))`.
* {forward}`Bundle.ContMDiffRiemannianMetric.boundaryPrincipalCurvatures_rescale_const`: for a
  constant $`c > 0`, the principal curvatures of $`c^2 g` are $`\kappa_i / c`.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018),
  Chapters 7 and 8.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

/-! ### The conformal law -/

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {k : ℕ∞ω} [IsManifold (𝓡∂ (n + 1)) 2 M]
  (g : ContMDiffRiemannianMetric (𝓡∂ (n + 1)) k (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x))
  {f : M → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k f) (hf_pos : ∀ x, 0 < f x)

/-- *The principal curvatures of the boundary under a rescaling.* For $`\hat{g} = f g` with
{lean}`f` positive and $`C^1` and a $`C^1` metric {lean}`g`, at $`q \in \partial M`, the principal
curvatures of {forward_lean}`ĝ`, in decreasing order, are
$`\kappa^{\hat{g}}_i = (\sqrt{f(q)})^{-1} (\kappa_i - (2 f(q))^{-1} \, df_q(\nu_{\mathrm{in}}))`,
where $`\kappa_1 \ge \cdots \ge \kappa_n` are those of {lean}`g` and $`\nu_{\mathrm{in}}` is the
inward unit normal of {lean}`g`. For $`f = e^{2\varphi}` this is
$`\kappa^{\hat{g}}_i = e^{-\varphi(q)} (\kappa_i - d\varphi_q(\nu_{\mathrm{in}}))`. -/
theorem boundaryPrincipalCurvatures_rescale (hk : 1 ≤ k) (q : (𝓡∂ (n + 1)).boundary M)
    (i : Fin n) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk;
      boundaryPrincipalCurvatures q i) =
    (√(f q))⁻¹ * ((letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
          ⟨g.toRiemannianMetric⟩;
        letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
          (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk;
        boundaryPrincipalCurvatures q i) -
      (2 * f q)⁻¹ * mvfderiv (𝓡∂ (n + 1)) f q
          (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
            ⟨g.toRiemannianMetric⟩; inwardUnitNormal q)) := by
  set c := (2 * f q)⁻¹ * mvfderiv (𝓡∂ (n + 1)) f q
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨g.toRiemannianMetric⟩; inwardUnitNormal q)
  set κ := (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨g.toRiemannianMetric⟩;
    letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk;
    boundaryPrincipalCurvatures q)
  set b := (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨g.toRiemannianMetric⟩;
    letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk;
    boundaryPrincipalBasis q)
  have hκ : Antitone κ := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk
    exact boundaryPrincipalCurvatures_antitone q
  have hb (j : Fin n) :
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
          ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩;
        letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
          (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk;
        boundaryWeingarten q) (b j) = ((√(f q))⁻¹ * (κ j - c)) • b j := by
    have hbj : b j = (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨g.toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk;
      boundaryPrincipalDirection q j) := by
      simp only [b, coe_boundaryPrincipalBasis]
    rw [hbj]
    exact boundaryWeingarten_rescale_boundaryPrincipalDirection g hf hf_pos hk q j
  have hanti : Antitone fun j ↦ (√(f q))⁻¹ * (κ j - c) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hκ hij) c)
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk
  exact congrFun (boundaryPrincipalCurvatures_eq_of_eigenbasis q b hanti hb) i

/-- *Principal curvatures under a constant rescaling*: for a constant $`c > 0`, the principal
curvatures of $`c^2 g` are $`\kappa_i / c`. -/
theorem boundaryPrincipalCurvatures_rescale_const (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c)
    (q : (𝓡∂ (n + 1)).boundary M) (i : Fin n) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ pow_pos hc 2).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk;
      boundaryPrincipalCurvatures q i) =
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
          ⟨g.toRiemannianMetric⟩;
        letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
          (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hk;
        boundaryPrincipalCurvatures q i) / c := by
  rw [boundaryPrincipalCurvatures_rescale g _ _ hk q i]
  simp [mvfderiv_const, Real.sqrt_sq hc.le, div_eq_inv_mul]

end Bundle.ContMDiffRiemannianMetric
