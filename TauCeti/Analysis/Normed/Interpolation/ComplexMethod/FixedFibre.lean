/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex interpolation of Bochner spaces with a fixed fibre

Let $`X` be a complex Banach space, $`\mu` a σ-finite measure, $`1 \le p_0, p_1 \le \infty`,
$`0 < \theta < 1` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`. For the couple $`(X, X)`
({name}`TauCeti.CompatibleCouple.refl`) the Bochner couple $`(L^{p_0}(\mu; X), L^{p_1}(\mu; X))`
({name}`TauCeti.CompatibleCouple.bochnerCouple`) and the Lebesgue couple of $`X`-valued functions
({name}`TauCeti.CompatibleCouple.lebesgue`) are the same couple realized in two ambient spaces:
$`L^1 + L^{\infty}` of the Banach sum $`X + X`, and $`L^1 + L^{\infty}` of $`X`. Their complex
interpolation spaces are therefore isometric
({forward}`TauCeti.CompatibleCouple.reflBochnerLebesgueEquiv`). Composing with Calderón's
identification $`[L^{p_0}, L^{p_1}]_{\theta} = L^p`
({name}`TauCeti.CompatibleCouple.lebesgueComplexMethodEquiv`) and with $`[X, X]_{\theta} = X`
({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.reflEquiv`) gives the isometry

$`[L^{p_0}(\mu; X), L^{p_1}(\mu; X)]_{\theta} \simeq L^p(\mu; [X, X]_{\theta})` (a
$`\mathbb{C}`-linear isometric equivalence)

({forward}`TauCeti.CompatibleCouple.reflBochnerComplexMethodEquiv`). This is the interpolation
theorem $`[L^{p_0}(\mu; X_0), L^{p_1}(\mu; X_1)]_{\theta} = L^p(\mu; [X_0, X_1]_{\theta})` of Bergh
and Löfström (Theorem 5.1.2) in the case of a single fibre $`X_0 = X_1 = X`, for the Bochner couple
used for general fibre couples. Its inverse lies over the embedding of $`L^p(\mu; X + X)` into
$`L^1 + L^{\infty}`, and for $`p < \infty` it is the contractive inclusion
{name}`TauCeti.CompatibleCouple.lpToBochnerComplexMethod` available for every couple
({forward}`TauCeti.CompatibleCouple.reflBochnerComplexMethodEquiv_symm_apply`). In particular that
inclusion is an isometry onto the interpolation space when the fibre is fixed.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §5.1 (Theorems 5.1.1 and 5.1.2).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §2.2.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {α : Type*} {mα : MeasurableSpace α}
  {μ : Measure α} [SigmaFinite μ] {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}

/-! ### The Bochner couple of $`(X, X)` and the Lebesgue couple -/

section Couple

/-- On a σ-finite measure space the upper endpoint of the Bochner couple is all of $`L^{p_1}`. -/
private def upperEquiv : bochnerUpperEndpoint ℂ X p₁ μ ≃ₗᵢ[ℂ] Lp X p₁ μ :=
  LinearIsometryEquiv.ofTop _ _ bochnerUpperEndpoint_eq_top_of_sigmaFinite

@[simp]
private theorem upperEquiv_apply (f : bochnerUpperEndpoint ℂ X p₁ μ) :
    upperEquiv f = (f : Lp X p₁ μ) :=
  (rfl)

@[simp]
private theorem coe_upperEquiv_symm_apply (f : Lp X p₁ μ) :
    ((upperEquiv.symm f : bochnerUpperEndpoint ℂ X p₁ μ) : Lp X p₁ μ) = f :=
  (rfl)

/-- The identity maps of the endpoints agree on the intersection of the Bochner couple of $`(X, X)`
when read in the Lebesgue couple. -/
private theorem reflBochner_compat (x : ((refl ℂ X).bochnerCouple p₀ p₁ μ).inter) :
    (lebesgue ℂ X μ p₀ p₁).fstToSum
        (ContinuousLinearEquiv.refl ℂ (Lp X p₀ μ) (((refl ℂ X).bochnerCouple p₀ p₁ μ).interFst x)) =
      (lebesgue ℂ X μ p₀ p₁).sndToSum
        ((upperEquiv : bochnerUpperEndpoint ℂ X p₁ μ ≃ₗᵢ[ℂ] Lp X p₁ μ).toContinuousLinearEquiv
          (((refl ℂ X).bochnerCouple p₀ p₁ μ).interSnd x)) := by
  refine (lebesgue ℂ X μ p₀ p₁).sumSpace_ext ?_
  rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, lebesgue_embed₀, lebesgue_embed₁,
    L1AddLinfty.ofLp_eq_ofLp_iff]
  simpa [Filter.EventuallyEq] using (refl ℂ X).mem_bochnerCouple_inter_iff.1 x.property

/-- The identity maps of the endpoints agree on the intersection of the Lebesgue couple when read
in the Bochner couple of $`(X, X)`. -/
private theorem reflBochner_compat_symm (y : (lebesgue ℂ X μ p₀ p₁).inter) :
    ((refl ℂ X).bochnerCouple p₀ p₁ μ).fstToSum
        ((ContinuousLinearEquiv.refl ℂ (Lp X p₀ μ)).symm ((lebesgue ℂ X μ p₀ p₁).interFst y)) =
      ((refl ℂ X).bochnerCouple p₀ p₁ μ).sndToSum
        ((upperEquiv : bochnerUpperEndpoint ℂ X p₁ μ ≃ₗᵢ[ℂ] Lp X p₁ μ).toContinuousLinearEquiv.symm
          ((lebesgue ℂ X μ p₀ p₁).interSnd y)) := by
  refine ((refl ℂ X).bochnerCouple p₀ p₁ μ).sumSpace_ext ?_
  rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, bochnerCouple_embed₀_eq_embed₁_iff]
  simpa [Filter.EventuallyEq] using mem_lebesgue_inter_iff.1 y.property

variable (X μ p₀ p₁ θ) in
/-- The complex interpolation spaces of the Bochner couple $`(L^{p_0}(\mu; X), L^{p_1}(\mu; X))` of
the couple $`(X, X)` and of the Lebesgue couple of {lean}`X`-valued functions are isometric, on a
σ-finite measure space. Both couples consist of the same function spaces; the isometry is induced by
the identity maps of the endpoints, and it keeps the decompositions $`f_0 + f_1` of an element of
the sum space ({forward}`toSum_reflBochnerLebesgueEquiv`). -/
def reflBochnerLebesgueEquiv :
    ((refl ℂ X).bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ ≃ₗᵢ[ℂ]
      (lebesgue ℂ X μ p₀ p₁).ComplexMethodSpace θ where
  toLinearEquiv := (ComplexMethodSpace.mapEquiv θ (.refl ℂ (Lp X p₀ μ))
    (upperEquiv (X := X) (p₁ := p₁) (μ := μ)).toContinuousLinearEquiv reflBochner_compat
    reflBochner_compat_symm).toLinearEquiv
  norm_map' := ComplexMethodSpace.norm_mapEquiv _ _ _ _ (fun _ => rfl)
    (upperEquiv (X := X) (p₁ := p₁) (μ := μ)).norm_map

/-- {name}`reflBochnerLebesgueEquiv` is the map of complex interpolation spaces induced by the
endpoint isomorphisms; this unfolds its definition. -/
private theorem reflBochnerLebesgueEquiv_apply
    (v : ((refl ℂ X).bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    reflBochnerLebesgueEquiv X μ p₀ p₁ θ v = ComplexMethodSpace.mapEquiv θ (.refl ℂ (Lp X p₀ μ))
      (upperEquiv (X := X) (p₁ := p₁) (μ := μ)).toContinuousLinearEquiv reflBochner_compat
      reflBochner_compat_symm v :=
  (rfl)

/-- The inverse of {name}`reflBochnerLebesgueEquiv` is the inverse of the map induced by the
endpoint isomorphisms; this unfolds its definition. -/
private theorem reflBochnerLebesgueEquiv_symm_apply
    (w : (lebesgue ℂ X μ p₀ p₁).ComplexMethodSpace θ) :
    (reflBochnerLebesgueEquiv X μ p₀ p₁ θ).symm w = (ComplexMethodSpace.mapEquiv θ
      (.refl ℂ (Lp X p₀ μ)) (upperEquiv (X := X) (p₁ := p₁) (μ := μ)).toContinuousLinearEquiv
      reflBochner_compat reflBochner_compat_symm).symm w :=
  (rfl)

/-- {name}`reflBochnerLebesgueEquiv` keeps decompositions: an element of the interpolation space of
the Bochner couple represented by $`f_0 + f_1` is sent to the element of
$`[L^{p_0}, L^{p_1}]_{\theta}` represented by the same pair of functions. -/
theorem toSum_reflBochnerLebesgueEquiv
    (v : ((refl ℂ X).bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) (f₀ : Lp X p₀ μ)
    (f₁ : bochnerUpperEndpoint ℂ X p₁ μ)
    (hv : ComplexMethodSpace.toSum v = ((refl ℂ X).bochnerCouple p₀ p₁ μ).fstToSum f₀ +
      ((refl ℂ X).bochnerCouple p₀ p₁ μ).sndToSum f₁) :
    ComplexMethodSpace.toSum (reflBochnerLebesgueEquiv X μ p₀ p₁ θ v) =
      (lebesgue ℂ X μ p₀ p₁).fstToSum f₀ + (lebesgue ℂ X μ p₀ p₁).sndToSum (f₁ : Lp X p₁ μ) := by
  rw [reflBochnerLebesgueEquiv_apply, ComplexMethodSpace.toSum_mapEquiv, hv, map_add]
  simp

/-- The inverse of {name}`reflBochnerLebesgueEquiv` keeps decompositions: an element of
$`[L^{p_0}, L^{p_1}]_{\theta}` represented by $`g_0 + g_1` is sent to the element of the
interpolation space of the Bochner couple represented by the same pair of functions. -/
theorem toSum_reflBochnerLebesgueEquiv_symm
    (w : (lebesgue ℂ X μ p₀ p₁).ComplexMethodSpace θ) (g₀ : Lp X p₀ μ)
    (g₁ : bochnerUpperEndpoint ℂ X p₁ μ)
    (hw : ComplexMethodSpace.toSum w =
      (lebesgue ℂ X μ p₀ p₁).fstToSum g₀ + (lebesgue ℂ X μ p₀ p₁).sndToSum (g₁ : Lp X p₁ μ)) :
    ComplexMethodSpace.toSum ((reflBochnerLebesgueEquiv X μ p₀ p₁ θ).symm w) =
      ((refl ℂ X).bochnerCouple p₀ p₁ μ).fstToSum g₀ +
        ((refl ℂ X).bochnerCouple p₀ p₁ μ).sndToSum g₁ := by
  have h₁ : upperEquiv.symm (g₁ : Lp X p₁ μ) = g₁ := upperEquiv.symm_apply_apply g₁
  rw [reflBochnerLebesgueEquiv_symm_apply, ComplexMethodSpace.toSum_mapEquiv_symm, hw, map_add]
  simp [h₁]

end Couple

/-! ### The isometry $`[L^{p_0}(X), L^{p_1}(X)]_{\theta} \simeq L^p([X, X]_{\theta})` -/

section Equiv

variable [CompleteSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)

variable (X μ) in
/-- *Complex interpolation of Bochner spaces with a fixed fibre* (Bergh–Löfström, Theorem 5.1.2 for
$`X_0 = X_1`). On a σ-finite measure space, for a complex Banach space {lean}`X`,
$`1 \le p_0, p_1 \le \infty`, $`0 < \theta < 1` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`,
the complex interpolation space of the Bochner couple $`(L^{p_0}(\mu; X), L^{p_1}(\mu; X))` of the
couple $`(X, X)` is $`L^p(\mu; [X, X]_{\theta})`, with equal norms. It is Calderón's identification
{name}`lebesgueComplexMethodEquiv` of $`[L^{p_0}, L^{p_1}]_{\theta}` with $`L^p(\mu; X)`, read
through {name}`reflBochnerLebesgueEquiv` and $`[X, X]_{\theta} = X`. Its inverse lies over the
embedding of $`L^p(\mu; X + X)` into $`L^1 + L^{\infty}`
({forward}`sumSpaceEmbed_toSum_reflBochnerComplexMethodEquiv_symm_apply`), and for $`p < \infty` it
is the inclusion {name}`lpToBochnerComplexMethod`
({forward}`reflBochnerComplexMethodEquiv_symm_apply`). -/
def reflBochnerComplexMethodEquiv :
    ((refl ℂ X).bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ ≃ₗᵢ[ℂ]
      Lp ((refl ℂ X).ComplexMethodSpace θ) p μ :=
  (reflBochnerLebesgueEquiv X μ p₀ p₁ θ).trans ((lebesgueComplexMethodEquiv hθ hp).trans
    ((ComplexMethodSpace.reflEquiv (Ioo_subset_Icc_self hθ)).symm.compLpₗᵢ p μ))

/-- {name}`reflBochnerComplexMethodEquiv` is Calderón's identification
{name}`lebesgueComplexMethodEquiv`: composed with $`[X, X]_{\theta} = X` on the values, it is
{name}`lebesgueComplexMethodEquiv` applied after {name}`reflBochnerLebesgueEquiv`. -/
theorem reflEquiv_compLpₗᵢ_reflBochnerComplexMethodEquiv
    (v : ((refl ℂ X).bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    (ComplexMethodSpace.reflEquiv (Ioo_subset_Icc_self hθ)).compLpₗᵢ p μ
        (reflBochnerComplexMethodEquiv X μ hθ hp v) =
      lebesgueComplexMethodEquiv hθ hp (reflBochnerLebesgueEquiv X μ p₀ p₁ θ v) := by
  rw [reflBochnerComplexMethodEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.compLpₗᵢ_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- The inverse of {name}`reflBochnerComplexMethodEquiv` lies over the embedding of
$`L^p(\mu; X + X)` into $`L^1 + L^{\infty}`: the element of the interpolation space it produces from
{lean}`f` is the function {lean}`f`, with values taken in the sum space $`X + X`. -/
@[simp]
theorem sumSpaceEmbed_toSum_reflBochnerComplexMethodEquiv_symm_apply
    (f : Lp ((refl ℂ X).ComplexMethodSpace θ) p μ) :
    ((refl ℂ X).bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        (ComplexMethodSpace.toSum ((reflBochnerComplexMethodEquiv X μ hθ hp).symm f)) =
      L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp f) := by
  set J := ComplexMethodSpace.reflEquiv (X := X) (Ioo_subset_Icc_self hθ)
  set w := (lebesgueComplexMethodEquiv hθ hp).symm (J.compLpₗᵢ p μ f)
  have hsymm : (reflBochnerComplexMethodEquiv X μ hθ hp).symm f =
      (reflBochnerLebesgueEquiv X μ p₀ p₁ θ).symm w := by
    simp only [reflBochnerComplexMethodEquiv, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.compLpₗᵢ_symm,
      LinearIsometryEquiv.symm_symm, w, J]
  -- Split the function `w` of `[L^{p₀}, L^{p₁}]_θ` as `g₀ + g₁`.
  obtain ⟨g₀, g₁, hg⟩ := (lebesgue ℂ X μ p₀ p₁).exists_fstToSum_add_sndToSum_eq
    (ComplexMethodSpace.toSum w)
  have hw := sumSpaceEmbed_toSum_lebesgueComplexMethodEquiv_symm_apply hθ hp (J.compLpₗᵢ p μ f)
  rw [← hg, lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff] at hw
  rw [hsymm, toSum_reflBochnerLebesgueEquiv_symm w g₀ (upperEquiv.symm g₁) hg.symm, map_add,
    sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, bochnerCouple_embed₀_apply,
    bochnerCouple_embed₁_apply, coe_upperEquiv_symm_apply]
  -- Compare the two sides almost everywhere, through `X + X = X`.
  have key := (lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff (𝕜 := ℂ)
    (f₀ := (refl ℂ X).fstToSum.compLp g₀) (f₁ := (refl ℂ X).sndToSum.compLp g₁)
    (g := ComplexMethodSpace.toSum.compLp f)).2 (by
      filter_upwards [(refl ℂ X).fstToSum.coeFn_compLp g₀, (refl ℂ X).sndToSum.coeFn_compLp g₁,
        ComplexMethodSpace.toSum.coeFn_compLp f, hw, J.coeFn_compLpₗᵢ f]
        with a h₀ h₁ h₂ h₃ h₄
      refine (refl ℂ X).sumSpaceEmbed_injective ?_
      simpa [h₀, h₁, h₂, h₄, J] using h₃)
  simpa only [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, lebesgue_embed₀,
    lebesgue_embed₁] using key

/-- {name}`reflBochnerComplexMethodEquiv` sends an element of the interpolation space of the Bochner
couple to the function it represents: as a function with values in the sum space $`X + X`, the image
of {lean}`v` is the element of $`L^1 + L^{\infty}` that {lean}`v` represents. -/
@[simp]
theorem ofLp_toSum_compLp_reflBochnerComplexMethodEquiv
    (v : ((refl ℂ X).bochnerCouple p₀ p₁ μ).ComplexMethodSpace θ) :
    L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp (reflBochnerComplexMethodEquiv X μ hθ hp v)) =
      ((refl ℂ X).bochnerCouple p₀ p₁ μ).sumSpaceEmbed (ComplexMethodSpace.toSum v) := by
  rw [← sumSpaceEmbed_toSum_reflBochnerComplexMethodEquiv_symm_apply hθ hp,
    LinearIsometryEquiv.symm_apply_apply]

/-- For $`p < \infty`, the inverse of {name}`reflBochnerComplexMethodEquiv` is the inclusion
{name}`lpToBochnerComplexMethod` of $`L^p(\mu; [X, X]_{\theta})` into the interpolation space of the
Bochner couple. -/
theorem reflBochnerComplexMethodEquiv_symm_apply (hp_top : p ≠ ∞)
    (f : Lp ((refl ℂ X).ComplexMethodSpace θ) p μ) :
    (reflBochnerComplexMethodEquiv X μ hθ hp).symm f =
      (refl ℂ X).lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top f :=
  ComplexMethodSpace.toSum_injective <| ((refl ℂ X).bochnerCouple p₀ p₁ μ).sumSpaceEmbed_injective
    (by rw [sumSpaceEmbed_toSum_reflBochnerComplexMethodEquiv_symm_apply,
      sumSpaceEmbed_toSum_lpToBochnerComplexMethod])

/-- For a fixed fibre on a σ-finite measure space, $`0 < \theta < 1` and $`p < \infty`, the
contractive inclusion {name}`lpToBochnerComplexMethod` of $`L^p(\mu; [X, X]_{\theta})` into
$`[L^{p_0}(\mu; X), L^{p_1}(\mu; X)]_{\theta}` preserves norms. -/
@[simp]
theorem norm_lpToBochnerComplexMethod_refl (hp_top : p ≠ ∞)
    (f : Lp ((refl ℂ X).ComplexMethodSpace θ) p μ) :
    ‖(refl ℂ X).lpToBochnerComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top f‖ = ‖f‖ := by
  rw [← reflBochnerComplexMethodEquiv_symm_apply hθ hp hp_top, LinearIsometryEquiv.norm_map]

end Equiv

end TauCeti.CompatibleCouple
