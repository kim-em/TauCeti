/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.FormMetric.FiberMap
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# The Witten Laplacian away from the critical points

Let $`f` be a smooth function on an oriented Riemannian manifold $`M` and
$`\Delta_t = \Delta + t K_f + t^2 |df|^2` its Witten Laplacian ({name}`TauCeti.wittenLaplacian`,
{name}`TauCeti.wittenLaplacian_apply`). Where $`|df|^2` is bounded below by $`c`, the potential
$`t^2 |df|^2` dominates as $`t \to \infty`: for every compact set $`K` there is a constant
$`C \ge 0`, independent of $`t`, such that

$`(t^2 c - |t| C) \int_M |\alpha|^2 \operatorname{vol} \le \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol}`

for every smooth form $`\alpha` supported in $`K`, whenever $`c \le |\operatorname{grad} f|^2` on
$`K` ({forward}`TauCeti.exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`). Away
from the critical points of $`f` one can take $`c > 0`, and then the quadratic form of $`\Delta_t`
on forms supported in $`K` grows like $`t^2`. This is the estimate on the pieces of an IMS
localization
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Localization")}`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`)
supported away from the critical points, in Witten's proof of the Morse inequalities: the low-lying
eigenforms of $`\Delta_t` concentrate near the critical points as $`t \to \infty`.

The proof bounds the three terms of
$`\langle \Delta_t \alpha, \alpha \rangle = \langle \Delta\alpha, \alpha \rangle + t \langle K_f \alpha, \alpha \rangle + t^2 |df|^2 |\alpha|^2`
pointwise and integrates. The Hodge Laplacian contributes
$`\int_M \langle \Delta\alpha, \alpha \rangle \operatorname{vol} \ge 0`. The Hessian term $`K_f` is
linear over smooth functions, so its quadratic form is bounded on $`K`,
$`|\langle K_f(x) a, a \rangle| \le C |a|^2`
({name}`TauCeti.SmoothForm.exists_abs_alternatingFormInner_fiberMap_le`), which gives the term
$`-|t| C |\alpha|^2`. The potential contributes at least $`t^2 c |\alpha|^2` on $`K`, and $`\alpha`
vanishes off $`K`.

## Main results

* {forward}`TauCeti.exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`: the lower
  bound
  $`(t^2 c - |t| C) \int_M |\alpha|^2 \operatorname{vol} \le \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol}`
  for forms supported in a compact set on which $`|\operatorname{grad} f|^2 \ge c`.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692,
  Section 2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, _Schrödinger Operators_, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] {m k l : ℕ}

/-- The pointwise form of
{forward}`TauCeti.exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`: if
$`c \le |\operatorname{grad} f|^2` at {lean}`x` and the Hessian term satisfies
$`|\langle K_f(x) a, a \rangle| \le C |a|^2` at {lean}`x`, then
$`(t^2 c - |t| C) |\alpha|^2 + \langle \Delta\alpha, \alpha \rangle \le \langle \Delta_t \alpha, \alpha \rangle`
at {lean}`x`. -/
private theorem mul_add_le_alternatingFormInner_wittenLaplacian
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) {x : M} {c C : ℝ} (hc : c ≤ ‖Manifold.mgradient I f x‖ ^ 2)
    (hC : |alternatingFormInner (TangentSpace I x) k (SmoothForm.fiberMap x
      (wittenHessianTerm o f hkl) (wittenHessianTerm_funSMulₗ o f hkl) (α.val x)) (α.val x)| ≤
        C * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) :
    (t ^ 2 * c - |t| * C) * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) +
        alternatingFormInner (TangentSpace I x) k ((SmoothForm.hodgeLaplacian o hkl α).val x)
          (α.val x) ≤
      alternatingFormInner (TangentSpace I x) k ((wittenLaplacian o f t hkl α).val x)
        (α.val x) := by
  have hq := alternatingFormInner_self_nonneg (α.val x) (V := TangentSpace I x) (k := k)
  rw [wittenLaplacian_apply, SmoothForm.apply_eq_fiberMap (wittenHessianTerm_funSMulₗ o f hkl)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  -- The Hessian term contributes at least `-|t| C |α|²`.
  have h₁ : -(|t| * (C * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x))) ≤
      t * alternatingFormInner (TangentSpace I x) k
        (SmoothForm.fiberMap x (wittenHessianTerm o f hkl) (wittenHessianTerm_funSMulₗ o f hkl)
          (α.val x)) (α.val x) := by
    rw [neg_le]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hC (abs_nonneg t)
  -- The potential contributes at least `t² c |α|²`.
  have h₂ : t ^ 2 * c * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) ≤
      t ^ 2 * ‖Manifold.mgradient I f x‖ ^ 2 *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg t)) hq
  linarith

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The integrated form of {name}`mul_add_le_alternatingFormInner_wittenLaplacian`: for a compactly
supported smooth form {lean}`α`, the pointwise bound
$`a |\alpha|^2 + \langle \Delta\alpha, \alpha \rangle \le \langle \Delta_t \alpha, \alpha \rangle`
gives
$`a \int_M |\alpha|^2 \operatorname{vol} \le \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol}`,
since $`\int_M \langle \Delta\alpha, \alpha \rangle \operatorname{vol} \ge 0`. -/
private theorem mul_integralTopForm_le_of_forall [NeZero m] (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) {a : ℝ}
    (hpt : ∀ x, a * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) +
      alternatingFormInner (TangentSpace I x) k ((SmoothForm.hodgeLaplacian o hkl α).val x)
        (α.val x) ≤
      alternatingFormInner (TangentSpace I x) k ((wittenLaplacian o f t hkl α).val x) (α.val x)) :
    a * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  -- The top forms `⟨β, α⟩ vol` are integrable, being supported in that of `α`.
  have hint (β : SmoothForm I M ℝ k) : IntegrableTopForm fun x ↦
      alternatingFormInner (TangentSpace I x) k (β.val x) (α.val x) •
        riemannianVolumeForm o x := by
    simpa only [alternatingFormInner_comm (α.val _)] using
      SmoothForm.integrableTopForm_inner_smul_riemannianVolumeForm o hα β
  have hq := SmoothForm.integrableTopForm_mul_inner_smul_riemannianVolumeForm o hα α
    (h := fun _ ↦ a) continuous_const
  have hWD : IntegrableTopForm fun x ↦ (alternatingFormInner (TangentSpace I x) k
      ((wittenLaplacian o f t hkl α).val x) (α.val x) - alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.hodgeLaplacian o hkl α).val x) (α.val x)) • riemannianVolumeForm o x := by
    convert (hint (wittenLaplacian o f t hkl α)).add (hint (SmoothForm.hodgeLaplacian o hkl α)).neg
      using 1
    funext x
    exact (sub_smul _ _ (riemannianVolumeForm o x)).trans (sub_eq_add_neg _ _)
  -- Integrate `⟨Δ_t α, α⟩ - ⟨Δα, α⟩ - a |α|² ≥ 0`, and drop `∫ ⟨Δα, α⟩ vol ≥ 0`.
  have hR := integralTopForm_smul_riemannianVolumeForm_nonneg o (f := fun x ↦
    alternatingFormInner (TangentSpace I x) k ((wittenLaplacian o f t hkl α).val x) (α.val x) -
      alternatingFormInner (TangentSpace I x) k ((SmoothForm.hodgeLaplacian o hkl α).val x)
        (α.val x) -
      a * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) fun x ↦ by
    linarith [hpt x]
  rw [integralTopForm_sub_smul_riemannianVolumeForm o hWD hq,
    integralTopForm_sub_smul_riemannianVolumeForm o (hint _) (hint _)] at hR
  have h0 := integralTopForm_inner_wittenLaplacian_self_nonneg o f 0 hkl hα
  rw [wittenLaplacian_zero] at h0
  rw [← integralTopForm_mul_smul_riemannianVolumeForm]
  linarith

/-- *The Witten Laplacian away from the critical points*: on an oriented boundaryless Riemannian
manifold of positive dimension, let {lean}`K` be compact with $`c \le |\operatorname{grad} f|^2` on
{lean}`K`. There is $`C \ge 0` such that for every $`t` and every smooth form $`\alpha` supported in
{lean}`K`,

$`(t^2 c - |t| C) \int_M |\alpha|^2 \operatorname{vol} \le \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol}`.

For $`c > 0`, the quadratic form of $`\Delta_t` on forms supported in {lean}`K` is at least of order
$`t^2`. -/
theorem exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m)
    {K : Set M} (hK : IsCompact K) {c : ℝ}
    (hc : ∀ x ∈ K, c ≤ ‖Manifold.mgradient I f x‖ ^ 2) :
    ∃ C, 0 ≤ C ∧ ∀ (t : ℝ) (α : SmoothForm I M ℝ k),
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ K →
      (t ^ 2 * c - |t| * C) * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨C, hC, hK'⟩ := SmoothForm.exists_abs_alternatingFormInner_fiberMap_le
    (wittenHessianTerm_funSMulₗ o f hkl) hK
  refine ⟨C, hC, fun t α hsupp ↦ mul_integralTopForm_le_of_forall o f t hkl
    ((mem_compactlySupportedForms I).2 (hK.of_isClosed_subset (isClosed_tsupport _) hsupp))
    fun x ↦ ?_⟩
  -- On `K` this is the pointwise bound; off `K` both sides vanish.
  by_cases hx : x ∈ K
  · exact mul_add_le_alternatingFormInner_wittenLaplacian o f t hkl α (hc x hx)
      (hK' x hx (α.val x))
  · have h0 : α.val x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
    simp [h0]

end TauCeti
