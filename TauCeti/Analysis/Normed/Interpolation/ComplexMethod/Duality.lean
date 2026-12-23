/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.InterValued
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Upper.Basic
public import TauCeti.Analysis.Normed.Interpolation.Regular
import Mathlib.Analysis.Normed.Operator.Extend
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper space of the dual couple embeds in the dual of the complex method

Let $`(X_0, X_1)` be a regular couple of complex Banach spaces and $`0 < \theta < 1`. The dual
couple $`(X_0^*, X_1^*)` ({name (full := TauCeti.CompatibleCouple.dual)}`CompatibleCouple.dual`)
lives in $`(X_0 \cap X_1)^*`, so every element $`u` of its sum space pairs with every
$`x \in X_0 \cap X_1`. Calderón's duality theorem identifies the dual of the complex interpolation
space $`[X_0, X_1]_{\theta}` isometrically with the upper complex interpolation space
$`[X_0^*, X_1^*]^{\theta}` of the dual couple. This file proves one of its two inequalities: the
pairing satisfies

$`|\langle u, x\rangle| \le \|u\|^{[\theta]} \|x\|_{\theta}` for $`u \in [X_0^*, X_1^*]^{\theta}`
and $`x \in X_0 \cap X_1`,

so, $`X_0 \cap X_1` being dense in $`[X_0, X_1]_{\theta}`, each $`u` extends to a continuous
functional on $`[X_0, X_1]_{\theta}` of norm at most $`\|u\|^{[\theta]}`. The resulting map
{forward (full := TauCeti.CompatibleCouple.UpperComplexMethodSpace.toStrongDual)}`UpperComplexMethodSpace.toStrongDual`
$`: [X_0^*, X_1^*]^{\theta} \to_{L[\mathbb{C}]} ([X_0, X_1]_{\theta})^*` is injective and does not
increase norms. Its surjectivity and the reverse inequality
$`\|u\|^{[\theta]} \le \|\langle u, \cdot\rangle\|`, which make it an isometric isomorphism, are not
proved here.

## The argument

Let $`G` be an upper strip function of the dual couple with $`\operatorname{deriv}(G, \theta) = u`
and boundary difference quotients $`q`. For a function $`\Phi` with values in $`X_0 \cap X_1`,
holomorphic on the open strip and continuous and bounded on the closed strip, and real $`h \ne 0`,
the scalar function $`z \mapsto \langle (h i)^{-1} (G(z + h i) - G(z)), \Phi(z)\rangle` is
holomorphic and bounded on the strip, and on the line $`\operatorname{re} z = j` it pairs a
difference quotient of $`G` in $`X_j^*` with $`\Phi z \in X_j`. The maximum principle bounds its
value at $`\theta` by $`\|q\|` times the boundary norms of $`\Phi`, and letting $`h \to 0` gives
$`|\langle u, \Phi \theta\rangle| \le \|q\| \sup_j \sup_t \|\Phi (j + i t)\|_j`
({forward (full := TauCeti.CompatibleCouple.IsUpperStripFunction.norm_sumSpaceEmbed_deriv_apply_le)}`IsUpperStripFunction.norm_sumSpaceEmbed_deriv_apply_le`).

These intersection-valued functions are enough to approach $`\|x\|_{\theta}`
({name (full := TauCeti.CompatibleCouple.ComplexMethodSpace.exists_inter_of_norm_ofInter_lt)}`ComplexMethodSpace.exists_inter_of_norm_ofInter_lt`,
in {module}`TauCeti.Analysis.Normed.Interpolation.ComplexMethod.InterValued`), which gives the
duality estimate.

## Main declarations

* {forward (full := TauCeti.CompatibleCouple.IsUpperStripFunction.norm_sumSpaceEmbed_deriv_apply_le)}`IsUpperStripFunction.norm_sumSpaceEmbed_deriv_apply_le`:
  the pairing estimate for an upper strip function of the dual couple and an intersection-valued
  function, holomorphic on the open strip and continuous and bounded on the closed strip.
* {forward (full := TauCeti.CompatibleCouple.UpperComplexMethodSpace.norm_sumSpaceEmbed_toSum_apply_le)}`UpperComplexMethodSpace.norm_sumSpaceEmbed_toSum_apply_le`:
  $`|\langle u, x\rangle| \le \|u\|^{[\theta]} \|x\|_{\theta}`.
* {forward (full := TauCeti.CompatibleCouple.UpperComplexMethodSpace.toStrongDual)}`UpperComplexMethodSpace.toStrongDual`:
  the injective contraction from $`[X_0^*, X_1^*]^{\theta}` to $`([X_0, X_1]_{\theta})^*`, a
  continuous $`\mathbb{C}`-linear map, characterized by
  {forward (full := TauCeti.CompatibleCouple.UpperComplexMethodSpace.toStrongDual_apply_ofInter)}`toStrongDual_apply_ofInter`.

## References

* A.-P. Calderón, _Intermediate spaces and interpolation, the complex method_, Studia Math. 24
  (1964), 113–190.
* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Springer, 1976, §4.5
  (Theorem 4.5.1).
* M. Cwikel, _Lecture notes on duality and interpolation spaces_, arXiv:0803.3558 (2008), §2
  (Theorem 2.2).
-/

public noncomputable section

open Bornology Complex Complex.HadamardThreeLines Filter Metric Set Topology
open TauCeti.Complex.HadamardThreeLines
open scoped BoundedContinuousFunction ZeroAtInfty

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V)

/-! ### The pairing estimate -/

section Pairing

omit [ContinuousAdd V] [T1Space V]

variable {C} {hC : C.IsRegular}

namespace IsUpperStripFunction

variable {G : ℂ → (C.dual hC).SumSpace}
  {q : (offDiag (univ : Set ℝ) →ᵇ StrongDual ℂ X₀) × (offDiag (univ : Set ℝ) →ᵇ StrongDual ℂ X₁)}

-- The instance arguments are given explicitly: `IsUpperStripFunction` sees the sum space of the
-- dual couple through its quotient instances, the calculus lemmas through its normed ones.
/-- Paired with a fixed $`y \in X_0 \cap X_1`, an upper strip function of the dual couple has
derivative $`\langle\operatorname{deriv}(G, z), y\rangle` at every point {lean}`z` of the open
strip. -/
private theorem hasDerivAt_sumSpaceEmbed_apply (hG : (C.dual hC).IsUpperStripFunction G q)
    (y : C.inter) {z : ℂ} (hz : z ∈ verticalStrip 0 1) :
    HasDerivAt (fun w => (C.dual hC).sumSpaceEmbed (G w) y)
      ((C.dual hC).sumSpaceEmbed (deriv G z) y) z :=
  HasFDerivAt.comp_hasDerivAt (𝕜 := ℂ) (F := (C.dual hC).SumSpace) (E := ℂ) z
    (ContinuousLinearMap.hasFDerivAt (𝕜 := ℂ) (E := (C.dual hC).SumSpace) (F := ℂ)
      ((ContinuousLinearMap.apply ℂ ℂ y).comp (C.dual hC).sumSpaceEmbed))
    (DifferentiableAt.hasDerivAt (𝕜 := ℂ) (F := (C.dual hC).SumSpace) (hG.differentiableAt hz))

/-- On the closed strip, the vertical difference quotients of {lean}`G` pair with {lean}`y` to at
most $`\|q\| \|y\|`. -/
private theorem norm_inv_mul_sumSpaceEmbed_sub_apply_le
    (hG : (C.dual hC).IsUpperStripFunction G q) {h : ℝ} (hh : h ≠ 0) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) (y : C.inter) :
    ‖((h : ℂ) * I)⁻¹ * (C.dual hC).sumSpaceEmbed (G (z + h * I) - G z) y‖ ≤ ‖q‖ * ‖y‖ := by
  have hsub := hG.norm_sub_le (z := z + h * I) (by simpa using hz) hz
  rw [add_sub_cancel_left] at hsub
  calc _ ≤ ‖((h : ℂ) * I)⁻¹‖ * (‖G (z + h * I) - G z‖ * ‖y‖) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (C.norm_dual_sumSpaceEmbed_apply_le hC _ _)
          (norm_nonneg _)
    _ ≤ ‖((h : ℂ) * I)⁻¹‖ * ((‖q‖ * ‖(h : ℂ) * I‖) * ‖y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖q‖ * ‖y‖ := by
        simp
        field_simp

/-- On the line {forward_lean}`re z = 0` the difference quotients of {lean}`G` lie in $`X_0^*`, so
their pairing with {lean}`y` is at most $`\|q\| \|y\|_{X_0}`. -/
private theorem norm_inv_mul_sumSpaceEmbed_sub_apply_mul_I_le
    (hG : (C.dual hC).IsUpperStripFunction G q) {h : ℝ} (hh : h ≠ 0) (t : ℝ) (y : C.inter) :
    ‖((h : ℂ) * I)⁻¹ * (C.dual hC).sumSpaceEmbed (G (t * I + h * I) - G (t * I)) y‖ ≤
      ‖q‖ * ‖C.interFst y‖ := by
  have hzt : (t * I + h * I : ℂ) = ((t + h : ℝ) : ℂ) * I := by push_cast; ring
  have hne : t + h ≠ t := by simpa using hh
  calc _ = ‖q.1 ⟨(t + h, t), trivial, trivial, hne⟩ (C.interFst y)‖ := by
        rw [hzt, hG.sub_mul_I hne]
        simp [hh]
    _ ≤ ‖q‖ * ‖C.interFst y‖ := ((q.1 _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_fst_le q)) (norm_nonneg _))

/-- On the line {forward_lean}`re z = 1` the difference quotients of {lean}`G` lie in $`X_1^*`, so
their pairing with {lean}`y` is at most $`\|q\| \|y\|_{X_1}`. -/
private theorem norm_inv_mul_sumSpaceEmbed_sub_apply_one_add_mul_I_le
    (hG : (C.dual hC).IsUpperStripFunction G q) {h : ℝ} (hh : h ≠ 0) (t : ℝ) (y : C.inter) :
    ‖((h : ℂ) * I)⁻¹ * (C.dual hC).sumSpaceEmbed (G (1 + t * I + h * I) - G (1 + t * I)) y‖ ≤
      ‖q‖ * ‖C.interSnd y‖ := by
  have hzt : (1 + t * I + h * I : ℂ) = 1 + ((t + h : ℝ) : ℂ) * I := by push_cast; ring
  have hne : t + h ≠ t := by simpa using hh
  calc _ = ‖q.2 ⟨(t + h, t), trivial, trivial, hne⟩ (C.interSnd y)‖ := by
        rw [hzt, hG.sub_one_add_mul_I hne]
        simp [hh]
    _ ≤ ‖q‖ * ‖C.interSnd y‖ := ((q.2 _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_snd_le q)) (norm_nonneg _))

/-- For $`h \ne 0`, the vertical difference quotient
$`z \mapsto (h i)^{-1} \langle G(z + h i) - G(z), \Phi(z)\rangle` of {lean}`G` paired with {lean}`Φ`
is holomorphic on the open strip and continuous on its closure. -/
private theorem diffContOnCl_inv_mul_sumSpaceEmbed_sub_apply
    (hG : (C.dual hC).IsUpperStripFunction G q) {Φ : ℂ → C.inter}
    (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1)) (h : ℝ) :
    DiffContOnCl ℂ
      (fun z => ((h : ℂ) * I)⁻¹ * (C.dual hC).sumSpaceEmbed (G (z + h * I) - G z) (Φ z))
      (verticalStrip 0 1) := by
  have hmaps : MapsTo (fun z : ℂ => z + h * I) (verticalStrip 0 1) (verticalStrip 0 1) :=
    fun z hz => by simpa using hz
  have hshift : DiffContOnCl ℂ (fun z => G (z + h * I)) (verticalStrip 0 1) :=
    hG.diffContOnCl.comp (differentiable_id.add_const _).diffContOnCl hmaps
  have hP : DiffContOnCl ℂ (fun z => (C.dual hC).sumSpaceEmbed (G (z + h * I) - G z))
      (verticalStrip 0 1) :=
    (C.dual hC).sumSpaceEmbed.differentiable.comp_diffContOnCl (hshift.sub hG.diffContOnCl)
  exact ⟨(hP.differentiableOn.clm_apply hΦ.differentiableOn).const_mul _,
    (hP.continuousOn.clm_apply hΦ.continuousOn).const_mul _⟩

/-- *The three-lines step.* For fixed $`h \ne 0`, the vertical difference quotient
$`(h i)^{-1} \langle G (\theta + h i) - G \theta, \Phi \theta\rangle` is at most $`\|q\| M` when the
boundary values of {lean}`Φ` are bounded by {lean}`M`. -/
private theorem norm_inv_mul_sumSpaceEmbed_sub_apply_le_of_boundary
    (hG : (C.dual hC).IsUpperStripFunction G q) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {Φ : ℂ → C.inter}
    (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1)) (hΦb : IsBounded (Φ '' verticalClosedStrip 0 1))
    {M : ℝ} (h₀ : ∀ t : ℝ, ‖C.interFst (Φ (t * I))‖ ≤ M)
    (h₁ : ∀ t : ℝ, ‖C.interSnd (Φ (1 + t * I))‖ ≤ M) {h : ℝ} (hh : h ≠ 0) :
    ‖((h : ℂ) * I)⁻¹ * (C.dual hC).sumSpaceEmbed (G (θ + h * I) - G θ) (Φ θ)‖ ≤ ‖q‖ * M := by
  set φ := fun z => ((h : ℂ) * I)⁻¹ * (C.dual hC).sumSpaceEmbed (G (z + h * I) - G z) (Φ z)
  have hqM : 0 ≤ ‖q‖ * M := mul_nonneg (norm_nonneg q) ((norm_nonneg _).trans (h₀ 0))
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1 hΦb
  have hB : BddAbove ((norm ∘ φ) '' verticalClosedStrip 0 1) := ⟨‖q‖ * K, by
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_inv_mul_sumSpaceEmbed_sub_apply_le hG hh hz (Φ z)).trans
      (mul_le_mul_of_nonneg_left (hK _ (mem_image_of_mem _ hz)) (norm_nonneg q))⟩
  have ha : ∀ z ∈ re ⁻¹' {0}, ‖φ z‖ ≤ ‖q‖ * M := fun z hz => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t * I := ⟨z.im, Complex.ext (by simpa using hz) (by simp)⟩
    exact (norm_inv_mul_sumSpaceEmbed_sub_apply_mul_I_le hG hh t _).trans
      (mul_le_mul_of_nonneg_left (h₀ t) (norm_nonneg q))
  have hb : ∀ z ∈ re ⁻¹' {1}, ‖φ z‖ ≤ ‖q‖ * M := fun z hz => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = 1 + t * I := ⟨z.im, Complex.ext (by simpa using hz) (by simp)⟩
    exact (norm_inv_mul_sumSpaceEmbed_sub_apply_one_add_mul_I_le hG hh t _).trans
      (mul_le_mul_of_nonneg_left (h₁ t) (norm_nonneg q))
  simpa [φ, ← Real.rpow_add' hqM] using norm_le_interp_of_mem_verticalClosedStrip₀₁' φ
    (z := (θ : ℂ)) (by simpa using Ioo_subset_Icc_self hθ)
    (diffContOnCl_inv_mul_sumSpaceEmbed_sub_apply hG hΦ h) hB ha hb

/-- *The pairing estimate.* Let $`(X_0, X_1)` be a regular couple and $`0 < \theta < 1`. Let
{lean}`G` be an upper strip function of the dual couple $`(X_0^*, X_1^*)` with boundary difference
quotients {lean}`q`, and let {lean}`Φ` be a function with values in $`X_0 \cap X_1`, holomorphic on
the open strip and continuous and bounded on the closed strip, whose boundary values are bounded by
{lean}`M` in {lean}`X₀` on {forward_lean}`re z = 0` and in {lean}`X₁` on {forward_lean}`re z = 1`.
Then $`|\langle \operatorname{deriv}(G, \theta), \Phi(\theta)\rangle| \le \|q\| M`. -/
theorem norm_sumSpaceEmbed_deriv_apply_le (hG : (C.dual hC).IsUpperStripFunction G q) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) {Φ : ℂ → C.inter} (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1))
    (hΦb : IsBounded (Φ '' verticalClosedStrip 0 1)) {M : ℝ}
    (h₀ : ∀ t : ℝ, ‖C.interFst (Φ (t * I))‖ ≤ M)
    (h₁ : ∀ t : ℝ, ‖C.interSnd (Φ (1 + t * I))‖ ≤ M) :
    ‖(C.dual hC).sumSpaceEmbed (deriv G θ) (Φ θ)‖ ≤ ‖q‖ * M := by
  set P := (C.dual hC).sumSpaceEmbed
  -- Letting `h → 0`, the difference quotients at `θ` tend to the derivative.
  have hmap : Tendsto (fun h : ℝ => (h : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((by fun_prop : Continuous fun h : ℝ => (h : ℂ) * I).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun h hh => mul_ne_zero (ofReal_ne_zero.2 hh) I_ne_zero)
  have hderiv : HasDerivAt (fun w => P (G w) (Φ θ)) (P (deriv G θ) (Φ θ)) θ :=
    hasDerivAt_sumSpaceEmbed_apply hG (Φ θ) (by simpa using hθ)
  have hlim : Tendsto (fun h : ℝ => ((h : ℂ) * I)⁻¹ * P (G (θ + h * I) - G θ) (Φ θ)) (𝓝[≠] 0)
      (𝓝 (P (deriv G θ) (Φ θ))) := by
    simpa only [map_sub, sub_apply, smul_eq_mul, Function.comp_def] using
      hderiv.tendsto_slope_zero.comp hmap
  exact le_of_tendsto hlim.norm (eventually_nhdsWithin_of_forall fun h hh =>
    norm_inv_mul_sumSpaceEmbed_sub_apply_le_of_boundary hG hθ hΦ hΦb h₀ h₁ hh)

end IsUpperStripFunction

end Pairing

/-! ### The upper space of the dual couple in the dual of the complex method -/

namespace UpperComplexMethodSpace

variable {C} [CompleteSpace X₀] [CompleteSpace X₁] {hC : C.IsRegular} {θ : ℝ}

/-- *Calderón's duality estimate.* For a regular Banach couple $`(X_0, X_1)`, the pairing of
$`u \in [X_0^*, X_1^*]^{\theta}` with $`x \in X_0 \cap X_1` satisfies
$`|\langle u, x\rangle| \le \|u\|^{[\theta]} \|x\|_{\theta}`. -/
theorem norm_sumSpaceEmbed_toSum_apply_le (u : (C.dual hC).UpperComplexMethodSpace θ)
    (x : C.inter) :
    ‖(C.dual hC).sumSpaceEmbed (toSum u) x‖ ≤ ‖u‖ * ‖ComplexMethodSpace.ofInter θ x‖ := by
  by_cases hθ : θ ∈ Ioo 0 1
  swap
  · simp [eq_zero_of_notMem hθ u]
  have key : ∀ ε > 0, ‖(C.dual hC).sumSpaceEmbed (toSum u) x‖ ≤
      (‖u‖ + ε) * (‖ComplexMethodSpace.ofInter θ x‖ + ε) := fun ε hε => by
    obtain ⟨q, rfl, hq⟩ := norm_lt_iff.1 (lt_add_of_pos_right ‖u‖ hε)
    obtain ⟨Φ, hΦ, hΦb, hΦθ, h₀, h₁⟩ := ComplexMethodSpace.exists_inter_of_norm_ofInter_lt hθ
      (lt_add_of_pos_right ‖ComplexMethodSpace.ofInter θ x‖ hε)
    have hG := (C.dual hC).isUpperStripFunction_upperStripFunction q
    have hA := hG.norm_sumSpaceEmbed_deriv_apply_le hθ hΦ hΦb (fun t => (h₀ t).le)
      (fun t => (h₁ t).le)
    rw [hΦθ] at hA
    rw [toSum_mk, (C.dual hC).upperStripDerivEval_apply (z := θ) (by simpa using hθ) q]
    exact hA.trans (mul_le_mul_of_nonneg_right ((Submodule.norm_coe q).trans_lt hq).le
      (by positivity))
  have hlim : Tendsto (fun ε : ℝ => (‖u‖ + ε) * (‖ComplexMethodSpace.ofInter θ x‖ + ε))
      (𝓝[>] 0) (𝓝 (‖u‖ * ‖ComplexMethodSpace.ofInter θ x‖)) :=
    ((by fun_prop : Continuous fun ε : ℝ =>
      (‖u‖ + ε) * (‖ComplexMethodSpace.ofInter θ x‖ + ε)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

variable (hC θ) in
/-- The extension of $`x \mapsto \langle u, x\rangle` from $`X_0 \cap X_1` to
$`[X_0, X_1]_{\theta}`. -/
private def pairingExtension (u : (C.dual hC).UpperComplexMethodSpace θ) :
    StrongDual ℂ (C.ComplexMethodSpace θ) :=
  LinearMap.extendOfNorm ((C.dual hC).sumSpaceEmbed (toSum u)).toLinearMap
    (ComplexMethodSpace.ofInter θ).toLinearMap

private theorem pairingExtension_apply_ofInter (u : (C.dual hC).UpperComplexMethodSpace θ)
    (x : C.inter) :
    pairingExtension hC θ u (ComplexMethodSpace.ofInter θ x) =
      (C.dual hC).sumSpaceEmbed (toSum u) x :=
  LinearMap.extendOfNorm_eq (ComplexMethodSpace.denseRange_ofInter θ)
    ⟨_, norm_sumSpaceEmbed_toSum_apply_le u⟩ x

variable (hC θ) in
/-- *The upper space of the dual couple in the dual of the complex method (Calderón).* For a regular
Banach couple $`(X_0, X_1)`, each $`u \in [X_0^*, X_1^*]^{\theta}` defines the continuous functional
on $`[X_0, X_1]_{\theta}` extending $`x \mapsto \langle u, x\rangle` from the dense subspace
$`X_0 \cap X_1` ({forward}`toStrongDual_apply_ofInter`). The map
$`u \mapsto \langle u, \cdot\rangle` is injective ({forward}`toStrongDual_injective`) and does not
increase norms ({forward}`norm_toStrongDual_le`). -/
def toStrongDual :
    (C.dual hC).UpperComplexMethodSpace θ →L[ℂ] StrongDual ℂ (C.ComplexMethodSpace θ) :=
  LinearMap.mkContinuous
    { toFun := pairingExtension hC θ
      map_add' u v := ComplexMethodSpace.ext_ofInter fun x => by
        simp only [add_apply, pairingExtension_apply_ofInter, map_add]
      map_smul' c u := ComplexMethodSpace.ext_ofInter fun x => by
        simp only [smul_apply, pairingExtension_apply_ofInter, map_smul, RingHom.id_apply] }
    1 fun u => by
      rw [one_mul]
      exact LinearMap.opNorm_extendOfNorm_le (ComplexMethodSpace.denseRange_ofInter θ)
        (norm_nonneg u) (norm_sumSpaceEmbed_toSum_apply_le u)

/-- On $`X_0 \cap X_1`, the functional {lean}`toStrongDual hC θ u` is the pairing with {lean}`u`. -/
@[simp] theorem toStrongDual_apply_ofInter (u : (C.dual hC).UpperComplexMethodSpace θ)
    (x : C.inter) :
    toStrongDual hC θ u (ComplexMethodSpace.ofInter θ x) =
      (C.dual hC).sumSpaceEmbed (toSum u) x :=
  pairingExtension_apply_ofInter u x

/-- {lean}`toStrongDual hC θ u` is the only continuous functional on $`[X_0, X_1]_{\theta}` that
pairs with $`X_0 \cap X_1` as {lean}`u` does. -/
theorem eq_toStrongDual_iff {u : (C.dual hC).UpperComplexMethodSpace θ}
    {f : StrongDual ℂ (C.ComplexMethodSpace θ)} :
    f = toStrongDual hC θ u ↔
      ∀ x : C.inter, f (ComplexMethodSpace.ofInter θ x) = (C.dual hC).sumSpaceEmbed (toSum u) x :=
  ⟨fun h x => h ▸ toStrongDual_apply_ofInter u x, fun h =>
    ComplexMethodSpace.ext_ofInter fun x => by rw [h, toStrongDual_apply_ofInter]⟩

/-- {name}`toStrongDual` does not increase norms. -/
theorem norm_toStrongDual_le (u : (C.dual hC).UpperComplexMethodSpace θ) :
    ‖toStrongDual hC θ u‖ ≤ ‖u‖ :=
  LinearMap.opNorm_extendOfNorm_le (ComplexMethodSpace.denseRange_ofInter θ) (norm_nonneg u)
    (norm_sumSpaceEmbed_toSum_apply_le u)

theorem opNorm_toStrongDual_le : ‖toStrongDual (C := C) hC θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa using norm_toStrongDual_le u

/-- {name}`toStrongDual` is injective: an element of $`[X_0^*, X_1^*]^{\theta}` is determined by its
pairing with $`X_0 \cap X_1`. -/
theorem toStrongDual_injective : Function.Injective (toStrongDual (C := C) hC θ) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => toSum_injective ?_
  refine (C.dual hC).sumSpaceEmbed_injective ?_
  ext x
  simpa using congrArg (fun f => f (ComplexMethodSpace.ofInter θ x)) hu

end UpperComplexMethodSpace

end TauCeti.CompatibleCouple
