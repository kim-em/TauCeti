/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# The IMS localization formula for the Witten Laplacian on manifolds

Witten's analytic proof of the Morse inequalities localizes the quadratic form of the Witten
Laplacian $`\Delta_t = d_t^* d_t + d_t d_t^*` ({name}`TauCeti.wittenLaplacian`) of a function $`f`
near the critical points of $`f` as $`t \to \infty`. The tool is the *IMS localization formula*
(after Ismagilov, Morgan and Sigal): for smooth functions $`J_a`, indexed by a finite type, with
$`\sum_a J_a^2 = 1`,

$`\sum_a J_a \Delta_t (J_a \alpha) = \Delta_t \alpha + \left(\sum_a |\operatorname{grad} J_a|^2\right) \alpha`

at every point ({forward}`TauCeti.sum_smul_wittenLaplacian_funSMulₗ_apply`). Integrated against a
compactly supported form $`\alpha`, it splits the quadratic form of $`\Delta_t` along the partition
of unity, at the cost of the potential $`\sum_a |\operatorname{grad} J_a|^2`, which does not depend
on $`t`:

$`\sum_a \int_M \langle \Delta_t (J_a \alpha), J_a \alpha \rangle \operatorname{vol} = \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol} + \int_M \left(\sum_a |\operatorname{grad} J_a|^2\right) |\alpha|^2 \operatorname{vol}`

({forward}`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`). When
$`\sum_a |\operatorname{grad} J_a|^2 \le C`, the quadratic form of $`\Delta_t` at $`\alpha` is
therefore at least the sum of those at the pieces $`J_a \alpha`, minus
$`C \int_M |\alpha|^2 \operatorname{vol}`
({forward}`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`). The pieces may then be
estimated separately: near a critical point by a harmonic-oscillator model, and away from the
critical points by the potential $`t^2 |df|^2`. This is the manifold form of the Euclidean formula
{name (scope := "TauCeti.Analysis.Calculus.WittenLaplacian.Localization")}`TauCeti.sum_smul_euclideanWittenLaplacian_smul_apply`.

The proof expands $`\Delta_t = \Delta + t K_f + t^2 |df|^2` ({name}`TauCeti.wittenLaplacian_apply`).
The Hessian term $`K_f` is linear over smooth functions ({name}`TauCeti.wittenHessianTerm_funSMulₗ`)
and $`t^2 |df|^2` is a multiplication operator, so they contribute
$`\sum_a J_a^2 (t K_f + t^2 |df|^2) \alpha = (t K_f + t^2 |df|^2) \alpha`. For the Hodge Laplacian
$`\Delta`, the principal symbol $`[[\Delta, g], g] = -2 |\operatorname{grad} g|^2`
({name}`TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ`) gives

$`g \Delta (g \alpha) = \frac{1}{2} \Delta (g^2 \alpha) + \frac{1}{2} g^2 \Delta\alpha + |\operatorname{grad} g|^2 \alpha`,

which sums over a partition by squares ({name}`TauCeti.SmoothForm.sum_funSMulₗ_funSMulₗ`) to
$`\Delta\alpha + \left(\sum_a |\operatorname{grad} J_a|^2\right) \alpha`.

## Main results

* {forward}`TauCeti.sum_smul_wittenLaplacian_funSMulₗ_apply`: the IMS formula for the Witten
  Laplacian, at every point.
* {forward}`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`: its integrated form for
  compactly supported forms.
* {forward}`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`: the resulting lower
  bound for the quadratic form of $`\Delta_t` when the potential
  $`\sum_a |\operatorname{grad} J_a|^2` is bounded.
* {forward}`TauCeti.sum_integralTopForm_inner_funSMulₗ`: a partition by squares splits the $`L^2`
  norm of a compactly supported form.
* {forward}`TauCeti.sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_funSMulₗ`:
  lower bounds for the quadratic form of $`\Delta_t` at the pieces $`J_a \alpha` of a compactly
  supported form give one at $`\alpha`, at the cost of the potential.
* {forward}`TauCeti.sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`: a lower bound
  for the quadratic form of $`\Delta_t` on forms supported in the support of each $`J_a` gives one
  on all compactly supported forms, at the cost of the potential.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692,
  Section 2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, _Schrödinger Operators_, Springer, 1987,
  Theorem 3.2 (the IMS localization formula) and Chapter 11 (Witten's proof of the Morse
  inequalities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {ι : Type*} [Fintype ι] {J : ι → C^∞⟮I, M; ℝ⟯}

/-- *The IMS localization formula for the Witten Laplacian*: for smooth functions $`J_a` on an
oriented Riemannian manifold, indexed by a finite type, with $`\sum_a J_a^2 = 1`, at every point,

$`\sum_a J_a \Delta_t (J_a \alpha) = \Delta_t \alpha + \left(\sum_a |\operatorname{grad} J_a|^2\right) \alpha`.

The potential $`\sum_a |\operatorname{grad} J_a|^2` does not depend on {lean}`t`. At $`t = 0` this
is the IMS formula for the Hodge Laplacian ({name}`TauCeti.wittenLaplacian_zero`). -/
theorem sum_smul_wittenLaplacian_funSMulₗ_apply (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) (x : M) :
    ∑ a, J a x • (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x =
      (wittenLaplacian o f t hkl α).val x +
        (∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) • α.val x := by
  -- By the principal symbol `[[Δ, Jₐ], Jₐ] = -2 |grad Jₐ|²` of the Hodge Laplacian,
  -- `Jₐ Δ (Jₐ α) = ½ Δ (Jₐ (Jₐ α)) + ½ Jₐ² Δα + |grad Jₐ|² α`.
  have hΔ (a : ι) :
      J a x • (SmoothForm.hodgeLaplacian o hkl (SmoothForm.funSMulₗ (J a) α)).val x =
        (1 / 2 : ℝ) • (SmoothForm.hodgeLaplacian o hkl
            (SmoothForm.funSMulₗ (J a) (SmoothForm.funSMulₗ (J a) α))).val x +
          (J a x ^ 2 / 2) • (SmoothForm.hodgeLaplacian o hkl α).val x +
          ‖Manifold.mgradient I (J a) x‖ ^ 2 • α.val x := by
    have h := congrFun (SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ o hkl (J a) (J a) α) x
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
      Submodule.coe_sub, Pi.sub_apply, SmoothForm.coe_funSMulₗ, real_inner_self_eq_norm_sq] at h
    linear_combination (norm := module) (-1 / 2 : ℝ) • h
  -- The Hessian term and `t² |df|²` commute with `Jₐ`.
  have hsum : ∑ a, J a x • (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x =
      ∑ a, ((1 / 2 : ℝ) • (SmoothForm.hodgeLaplacian o hkl
          (SmoothForm.funSMulₗ (J a) (SmoothForm.funSMulₗ (J a) α))).val x +
        (J a x ^ 2 / 2) • (SmoothForm.hodgeLaplacian o hkl α).val x +
        ‖Manifold.mgradient I (J a) x‖ ^ 2 • α.val x +
        J a x ^ 2 • (t • (wittenHessianTerm o f hkl α).val x +
          (t ^ 2 * ‖Manifold.mgradient I f x‖ ^ 2) • α.val x)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [wittenLaplacian_apply, wittenHessianTerm_funSMulₗ, SmoothForm.coe_funSMulₗ]
    linear_combination (norm := module) hΔ a
  -- Summing, `∑ₐ Jₐ (Jₐ α) = α` and `∑ₐ Jₐ² = 1`.
  have hΔsum : ∑ a, (SmoothForm.hodgeLaplacian o hkl
      (SmoothForm.funSMulₗ (J a) (SmoothForm.funSMulₗ (J a) α))).val x =
        (SmoothForm.hodgeLaplacian o hkl α).val x := by
    rw [← Finset.sum_apply, ← Submodule.coe_sum, ← map_sum, SmoothForm.sum_funSMulₗ_funSMulₗ hJ]
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.sum_div,
    hΔsum, hJ, wittenLaplacian_apply]
  module

/-- *The integrated IMS localization formula for the Witten Laplacian*: for smooth functions
$`J_a` on an oriented Riemannian manifold, indexed by a finite type, with $`\sum_a J_a^2 = 1`, and a
compactly supported smooth form {lean}`α`,

$`\sum_a \int_M \langle \Delta_t (J_a \alpha), J_a \alpha \rangle \operatorname{vol} = \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol} + \int_M \left(\sum_a |\operatorname{grad} J_a|^2\right) |\alpha|^2 \operatorname{vol}`.

So the quadratic form of $`\Delta_t` splits along the partition of unity, up to the potential
$`\sum_a |\operatorname{grad} J_a|^2`, which does not depend on {lean}`t`. -/
theorem sum_integralTopForm_inner_wittenLaplacian_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + l = m)
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∑ a, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x) := by
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  -- Since `α` is compactly supported, the top forms `⟨α, β⟩ vol` are integrable.
  have hint (β : SmoothForm I M ℝ k) :=
    SmoothForm.integrableTopForm_inner_smul_riemannianVolumeForm o hα β
  -- Move `Jₐ` across the pairing: `⟨Δ_t (Jₐ α), Jₐ α⟩ = ⟨α, Jₐ Δ_t (Jₐ α)⟩`.
  have hmove (a : ι) : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x)
        ((SmoothForm.funSMulₗ (J a)
          (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α))).val x) •
          riemannianVolumeForm o x) := by
    congr 1
    funext x
    simp only [SmoothForm.coe_funSMulₗ, map_smul, LinearMap.smul_apply,
      alternatingFormInner_comm (α.val x)]
  -- By the IMS formula, the moved forms sum to `⟨α, Δ_t α⟩ vol + (∑ₐ |grad Jₐ|²) |α|² vol`.
  have hsum : (∑ a, fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x)
        ((SmoothForm.funSMulₗ (J a)
          (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α))).val x) •
          riemannianVolumeForm o x) - (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) ((wittenLaplacian o f t hkl α).val x) • riemannianVolumeForm o x) =
      fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x := by
    funext x
    rw [Pi.sub_apply, Finset.sum_apply]
    simp only [SmoothForm.coe_funSMulₗ]
    rw [← Finset.sum_smul, ← map_sum, sum_smul_wittenLaplacian_funSMulₗ_apply o f t hJ hkl α x,
      map_add, map_smul, smul_eq_mul, add_smul, add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun a _ ↦ hmove a,
    ← integralTopForm_sum o _ _ fun a _ ↦ hint _, ← hsum,
    integralTopForm_sub_of_integrable o (IntegrableTopForm.sum b _ _ fun a _ ↦ hint _) (hint _),
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o
      (wittenLaplacian o f t hkl α).val]
  ring

/-- *The IMS localization inequality for the Witten Laplacian*: if the potential of a partition by
squares is bounded, $`\sum_a |\operatorname{grad} J_a|^2 \le C`, then on an oriented Riemannian
manifold of positive dimension, for every compactly supported smooth form {lean}`α`,

$`\sum_a \int_M \langle \Delta_t (J_a \alpha), J_a \alpha \rangle \operatorname{vol} \le \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol} + C \int_M |\alpha|^2 \operatorname{vol}`.

Lower bounds for the quadratic form of $`\Delta_t` on the localized pieces $`J_a \alpha` therefore
give a lower bound for that of {lean}`α`, at a cost {lean}`C` independent of {lean}`t`. -/
theorem sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) {C : ℝ} (hC : ∀ x, ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 ≤ C)
    (hkl : k + l = m) {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∑ a, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) +
      C * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) (α.val x) • riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hint {h : M → ℝ} (hh : Continuous h) :=
    SmoothForm.integrableTopForm_mul_inner_smul_riemannianVolumeForm o hα α hh
  have hpot : Continuous fun x ↦ ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 :=
    continuous_finsetSum _ fun a _ ↦
      Manifold.continuous_norm_sq_mgradient ((J a).contMDiff.of_le (by simp))
  rw [sum_integralTopForm_inner_wittenLaplacian_funSMulₗ o f t hJ hkl hα,
    ← integralTopForm_mul_smul_riemannianVolumeForm, add_le_add_iff_left, ← sub_nonneg,
    ← integralTopForm_sub_of_integrable o (hint continuous_const) (hint hpot)]
  -- The integrand is `(C - ∑ₐ |grad Jₐ|²) |α|² vol`, with a nonnegative coefficient.
  have hsub : (fun x ↦ (C * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
        riemannianVolumeForm o x) - (fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) • riemannianVolumeForm o x) =
      fun x ↦ ((C - ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x := by
    funext x
    rw [Pi.sub_apply, sub_mul]
    exact (sub_smul _ _ _).symm
  rw [hsub]
  exact integralTopForm_smul_riemannianVolumeForm_nonneg o fun x ↦
    mul_nonneg (sub_nonneg.2 (hC x)) (alternatingFormInner_self_nonneg _)

/-- *A partition by squares splits the $`L^2` norm of forms*: for smooth functions $`J_a` on an
oriented Riemannian manifold, indexed by a finite type, with $`\sum_a J_a^2 = 1`, and a compactly
supported smooth form {lean}`α`,

$`\sum_a \int_M |J_a \alpha|^2 \operatorname{vol} = \int_M |\alpha|^2 \operatorname{vol}`.

This is the companion of the IMS formula
({name}`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`) for the $`L^2` norm. -/
theorem sum_integralTopForm_inner_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1)
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∑ a, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.funSMulₗ (J a) α).val x) ((SmoothForm.funSMulₗ (J a) α).val x) •
          riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
        riemannianVolumeForm o x) := by
  -- The `a`-th term is the integral of `Jₐ² |α|² vol`.
  have hterm (a : ι) : (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((SmoothForm.funSMulₗ (J a) α).val x) ((SmoothForm.funSMulₗ (J a) α).val x) •
        riemannianVolumeForm o x) = fun x ↦ (J a x ^ 2 *
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
        riemannianVolumeForm o x := by
    funext x
    simp only [SmoothForm.coe_funSMulₗ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring_nf
  simp only [hterm]
  rw [← integralTopForm_sum o _ _ fun a _ ↦
    SmoothForm.integrableTopForm_mul_inner_smul_riemannianVolumeForm o hα α
      (h := fun x ↦ J a x ^ 2) ((J a).contMDiff.continuous.pow 2)]
  congr 1
  funext x
  simp only [Finset.sum_apply, ← Finset.sum_smul, ← Finset.sum_mul, hJ, one_mul]

/-- *Lower bounds for the pieces of a form give one for the form.* Let $`J_a` be smooth functions on
an oriented Riemannian manifold of positive dimension, indexed by a finite type, with
$`\sum_a J_a^2 = 1` and potential $`\sum_a |\operatorname{grad} J_a|^2 \le C`. If a compactly
supported smooth form {lean}`α` has pieces $`J_a \alpha` satisfying
$`e \int_M |J_a \alpha|^2 \operatorname{vol} \le \int_M \langle \Delta_t (J_a \alpha), J_a \alpha \rangle \operatorname{vol}`
for every $`a`, then

$`(e - C) \int_M |\alpha|^2 \operatorname{vol} \le \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol}`.
-/
theorem sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_funSMulₗ [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) {C : ℝ} (hC : ∀ x, ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 ≤ C)
    (hkl : k + l = m) {e : ℝ} {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k)
    (he : ∀ a, e * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((SmoothForm.funSMulₗ (J a) α).val x) ((SmoothForm.funSMulₗ (J a) α).val x) •
            riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
          ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x)) :
    (e - C) * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  -- The IMS localization inequality reassembles the pieces.
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ he a
  rw [← Finset.mul_sum, sum_integralTopForm_inner_funSMulₗ o hJ hα] at hsum
  have hIMS := sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le o f t hJ hC hkl hα
  linarith

/-- *Local lower bounds for the Witten Laplacian give a global one.* Let $`J_a` be smooth functions
on an oriented Riemannian manifold of positive dimension, indexed by a finite type, with
$`\sum_a J_a^2 = 1` and potential $`\sum_a |\operatorname{grad} J_a|^2 \le C`. If for each $`a`,
every compactly supported smooth form $`\beta` supported in the support of $`J_a` satisfies
$`e \int_M |\beta|^2 \operatorname{vol} \le \int_M \langle \Delta_t \beta, \beta \rangle \operatorname{vol}`,
then every compactly supported smooth form {lean}`α` satisfies

$`(e - C) \int_M |\alpha|^2 \operatorname{vol} \le \int_M \langle \Delta_t \alpha, \alpha \rangle \operatorname{vol}`.

The local bounds are applied to the pieces $`J_a \alpha`, and the IMS localization inequality
({name}`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`) reassembles them. -/
theorem sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) {C : ℝ} (hC : ∀ x, ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 ≤ C)
    (hkl : k + l = m) {e : ℝ}
    (he : ∀ a (β : SmoothForm I M ℝ k),
      IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val) →
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ _root_.tsupport (J a) →
      e * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x) •
          riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl β).val x) (β.val x) • riemannianVolumeForm o x))
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    (e - C) * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  -- Each piece `Jₐ α` is compactly supported in the support of `Jₐ`.
  exact sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_funSMulₗ o f t hJ hC
    hkl hα fun a ↦ he a (SmoothForm.funSMulₗ (J a) α)
      ((mem_compactlySupportedForms I).1 (SmoothForm.funSMulₗ_mem_compactlySupportedForms _ hα))
      (SmoothForm.tsupport_funSMulₗ_subset_left _ _)

end TauCeti
