/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Gray
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Gray's isotopy at points where the first-order contact data do not move

Let $`\alpha_t = \iota_t^* \alpha` be a smooth family of contact forms on a finite-dimensional
boundaryless Hausdorff manifold $`M`, represented by a one-form $`\alpha` on $`\mathbb{R} \times M`,
with Gray vector field $`Y_t` ({name}`TauCeti.SmoothForm.grayVectorField`). Its time-dependent flow
$`\varphi_{s,t}` ({name}`TauCeti.timeDependentFlowOf`) gives Gray's partial isotopy
({name}`TauCeti.SmoothForm.grayPartialDiffeomorph`). This file studies a point $`x` at which the
first-order contact data of the family do not move: the value $`(\alpha_t)_x` does not depend on
$`t`, and neither does the restriction of $`(d\alpha_t)_x` to the hyperplane
$`\xi_x = \ker (\alpha_t)_x`.

At such a point the contact hyperplane does not move
({forward}`TauCeti.SmoothForm.kerDistribution_eq_of_forall_apply_eq`), so the Gray vector field
vanishes at all times ({forward}`TauCeti.SmoothForm.grayVectorField_eq_zero_of_forall_apply_eq`) and
$`\varphi_{s,t}` fixes $`x`. Moreover the Gray rate $`\mu_t = (\partial_t \alpha_t)(R_{\alpha_t})`
vanishes at $`x` ({forward}`TauCeti.SmoothForm.grayRate_eq_zero_of_forall_apply_eq`), so the
rescaling factor $`\exp\left(\int_s^t \mu_u \circ \varphi_{s,u} \, du\right)` of Gray's stability
theorem is $`1` at $`x`, and $`\varphi_{s,t}` pulls $`\alpha_t` back to $`\alpha_s` exactly at $`x`
({forward}`TauCeti.SmoothForm.mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq`).
Hence the differential $`A = d\varphi_{s,t}(x)`, an operator on the single tangent space $`T_x M`,
preserves $`\alpha_x`
({forward}`TauCeti.SmoothForm.apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq`):
it preserves the contact hyperplane $`\xi_x` and induces the identity on the contact line
$`T_x M / \xi_x`. If $`(d\alpha_t)_x` does not move on $`\xi_x` either, $`A` also preserves
$`d\alpha_x` on $`\xi_x`, so it restricts to a linear symplectomorphism of $`(\xi_x, d\alpha_x)`.

More generally, if the slices at $`x` only stay proportional,
$`(\alpha_u)_x = f u \cdot (\alpha_0)_x`, then $`f` is differentiable and positive, the hyperplane
still does not move ({forward}`TauCeti.SmoothForm.kerDistribution_eq_of_forall_apply_eq_smul`) and
$`\varphi_{s,t}` still fixes $`x`. The Gray rate at $`x` is then the logarithmic derivative
$`f' / f` ({forward}`TauCeti.SmoothForm.grayRate_eq_deriv_div_of_forall_apply_eq_smul`), so
$`\varphi_{s,t}` pulls $`\alpha_t` back to $`(f t / f s) \cdot \alpha_s` at $`x`
({forward}`TauCeti.SmoothForm.mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq_smul`).
This computes the factor by which Gray's isotopy of an interpolation
$`\alpha_0 + c(t) (\alpha_1 - \alpha_0)` acts on the contact line at a point where $`\alpha_1` is a
positive multiple of $`\alpha_0`. Since the factors cancel, the differential $`A` still preserves
$`(\alpha_0)_x`
({forward}`TauCeti.SmoothForm.apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul`),
and if $`(d\alpha_u)_x` is $`f(u) \cdot (d\alpha_0)_x` on $`\xi_x`, it preserves $`(d\alpha_0)_x` on
$`\xi_x`
({forward (full := TauCeti.SmoothForm.mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul)}`mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul`,
in the namespace {name}`TauCeti.SmoothForm`). The case of constant slices is $`f = 1`.

The same holds infinitesimally. The differentials $`d\varphi_{s,t}(x)` solve the variational
equation $`A'(t) = L_t A(t)`
({name}`TauCeti.hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero`), where $`L_t` is the
linearization of $`Y_t` at its zero $`x`, read in the preferred chart at $`x`. Differentiating the
two preserved identities at $`t = s`, where $`A(s) = 1`, shows that $`L_t` takes values in $`\xi_x`
({forward}`TauCeti.SmoothForm.apply_fderiv_mpullbackWithin_grayVectorField_of_forall_apply_eq_smul`)
and is infinitesimally symplectic on $`(\xi_x, d\alpha_x)`:
$`d\alpha_x(L_t v, w) + d\alpha_x(v, L_t w) = 0` for $`v, w \in \xi_x`
({forward}`TauCeti.SmoothForm.mextDeriv_fderiv_mpullbackWithin_grayVectorField_add_eq_zero`).

These are the normal maps of the isotropic neighbourhood theorem of contact geometry. There two
contact forms $`\alpha_0` and $`\alpha_1` which agree along an isotropic submanifold $`N`, in value
and in their exterior derivatives on the contact hyperplanes, are joined by the interpolation
$`\alpha_0 + c(t) (\alpha_1 - \alpha_0)` ({name}`TauCeti.SmoothForm.lineMapFamily`). Along $`N` its
slices take the value of $`\alpha_0`, and their exterior derivatives agree with $`d\alpha_0` on the
contact hyperplanes, so its first-order contact data do not move there. Gray's isotopy of the
interpolation fixes $`N` pointwise, so its differentials along $`N` fix the tangent spaces of $`N`;
by the results here they preserve $`\alpha_0` and the Levi form $`d\alpha_0` on the contact
hyperplanes. So they induce symplectic maps of the conformal symplectic normal spaces of $`N`, for
the fixed identification of the contact lines, starting at the identity, and the linearizations
$`L_t` which generate them are infinitesimally symplectic.

## Main results

* {forward}`TauCeti.SmoothForm.grayRate_eq_zero_of_forall_apply_eq`: the Gray rate vanishes where
  the value of the family does not move.
* {forward}`TauCeti.SmoothForm.mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq`:
  there the flow of the Gray vector field pulls $`\alpha_t` back to $`\alpha_s` exactly.
* {forward}`TauCeti.SmoothForm.kerDistribution_eq_of_forall_apply_eq_smul`: the contact hyperplane
  does not move where the slices stay nonzero multiples of each other.
* {forward}`TauCeti.SmoothForm.ne_zero_and_kerDistribution_eq_of_forall_apply_eq_smul`,
  {forward}`TauCeti.SmoothForm.grayVectorField_eq_zero_of_forall_apply_eq_smul`: where the slices of
  a family of contact forms are proportional, the factors do not vanish, the contact hyperplane does
  not move, and the Gray vector field vanishes.
* {forward}`TauCeti.SmoothForm.grayRate_eq_deriv_div_of_forall_apply_eq_smul`,
  {forward}`TauCeti.SmoothForm.mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq_smul`:
  where the slices are proportional, $`(\alpha_u)_x = f u \cdot (\alpha_0)_x`, the Gray rate is
  $`f' / f` and the flow pulls $`\alpha_t` back to $`(f t / f s) \cdot \alpha_s`.
* {forward}`TauCeti.SmoothForm.apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul`,
  {forward (full := TauCeti.SmoothForm.mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul)}`mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul`
  (in the namespace {name}`TauCeti.SmoothForm`): where the slices are proportional to first order,
  its differential preserves $`(\alpha_0)_x`, and $`(d\alpha_0)_x` on $`\xi_x`.
* {forward}`TauCeti.SmoothForm.apply_fderiv_mpullbackWithin_grayVectorField_of_forall_apply_eq_smul`,
  {forward}`TauCeti.SmoothForm.mextDeriv_fderiv_mpullbackWithin_grayVectorField_add_eq_zero`: the
  linearization of the Gray vector field takes values in $`\xi_x` and is infinitesimally symplectic
  on it.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (the isotropic neighbourhood theorem).
* A. Weinstein, _Neighborhood classification of isotropic embeddings_, J. Differential Geom. 16
  (1981), 125–128.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1} {x : M}

/-! ### The Gray rate -/

omit [FiniteDimensional ℝ E] in
/-- *The Gray rate vanishes where the family does not move.* If the value $`(\alpha_u)_x` of the
slices of a smooth family of one-forms at {lean}`x` does not depend on $`u`, then its velocity
$`(\partial_t \alpha_t)_x` vanishes, and so does the Gray rate
$`\mu_t(x) = (\partial_t \alpha_t)_x(R_{\alpha_t})`. -/
theorem grayRate_eq_zero_of_forall_apply_eq
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) (t : ℝ) :
    α.grayRate (t, x) = 0 := by
  -- The slices at `x` form a constant curve, so their velocity vanishes.
  have hconst : HasDerivAt (F := E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun u ↦ (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x) 0 t :=
    (hasDerivAt_const t _).congr_of_eventuallyEq (Eventually.of_forall hx)
  have h := (α.hasDerivAt_mpullback_prodMk_timeDeriv t x).unique hconst
  rw [grayRate_def, h]
  -- The zero form on the model space `E`, which is the tangent space `T_x M`, vanishes.
  exact IsZeroApply.zero_apply (F := E [⋀^Fin 1]→L[ℝ] ℝ) _

/-! ### Gray's isotopy at a point where the slices are proportional -/

omit [FiniteDimensional ℝ E] in
/-- If the values $`(\alpha_t)_x` of the slices of a smooth family of one-forms at {lean}`x` are the
multiples $`f t \cdot (\alpha_0)_x` of a nonzero covector, then {lean}`f` is differentiable: it is
the quotient of two evaluations of the slices on a fixed vector. -/
private theorem differentiable_of_forall_apply_eq_smul {f : ℝ → ℝ}
    (h₀ : (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x ≠ 0)
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
      f u • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) :
    Differentiable ℝ f := by
  obtain ⟨m, hm⟩ : ∃ m : Fin 1 → TangentSpace I x,
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x m ≠ 0 := by
    by_contra! h
    exact h₀ (ContinuousAlternatingMap.ext h)
  have hf : f = fun u ↦ (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x m /
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x m := funext fun u ↦ by
    rw [hx u, _root_.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hm]
  rw [hf]
  -- Evaluation on `m` is a continuous linear map, and the slices at `x` are differentiable.
  exact fun u ↦ (((ContinuousAlternatingMap.apply ℝ (TangentSpace I x) ℝ m).hasFDerivAt
    |>.comp_hasDerivAt u (α.hasDerivAt_mpullback_prodMk_timeDeriv u x)).div_const
      _).differentiableAt

/-- *The Gray rate where the slices are proportional.* If the value $`(\alpha_t)_x` of the slices of
a smooth family of one-forms at {lean}`x` is $`f t \cdot (\alpha_0)_x` for every $`t`, and the slice
$`\alpha_u` is contact at {lean}`x`, then the Gray rate
$`\mu_u(x) = (\partial_t \alpha_t)_x(R_{\alpha_u})` is the logarithmic derivative $`f'(u) / f(u)`.
-/
theorem grayRate_eq_deriv_div_of_forall_apply_eq_smul {u : ℝ}
    (hc : IsContactFormAt (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x)
    {f : ℝ → ℝ}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
      f u • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) :
    α.grayRate (u, x) = deriv f u / f u := by
  -- As `α_u` does not vanish at `x`, neither `f u` nor `(α_0)ₓ` vanishes.
  have hne := hc.ne_zero
  rw [hx u, smul_ne_zero_iff] at hne
  -- The slices at `x` form the curve `u ↦ f u • (α_0)ₓ`, with velocity `f' u • (α_0)ₓ`.
  have hd : HasDerivAt (F := E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun u ↦ (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x)
      (deriv f u • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) u := by
    refine ((differentiable_of_forall_apply_eq_smul hne.2 hx u).hasDerivAt.smul_const
      (F := E [⋀^Fin 1]→L[ℝ] ℝ)
      ((mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x)).congr_of_eventuallyEq
      ?_
    exact Eventually.of_forall hx
  -- The Reeb vector `R` of `α_u` at `x` has `f u • (α_0)ₓ(R) = 1`.
  have hR := apply_reebVectorField_of_isContactFormAt hc
  rw [hx u, _root_.smul_apply, smul_eq_mul] at hR
  rw [grayRate_def, (α.hasDerivAt_mpullback_prodMk_timeDeriv u x).unique hd, _root_.smul_apply,
    smul_eq_mul]
  field_simp [hne.1]
  linear_combination deriv f u * hR

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- If the values $`(\alpha_u)_x` of the slices of a family of one-forms at {lean}`x` are the
nonzero multiples $`f u \cdot (\alpha_0)_x`, the contact hyperplane does not move at {lean}`x`. This
is the hypothesis of {name}`TauCeti.SmoothForm.mem_grayPartialDiffeomorph_source` and
{name}`TauCeti.SmoothForm.grayPartialDiffeomorph_apply_eq_self`, so Gray's isotopy is defined at
{lean}`x` and fixes it. -/
theorem kerDistribution_eq_of_forall_apply_eq_smul {f : ℝ → ℝ} (hf : ∀ u, f u ≠ 0)
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
      f u • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) (u : ℝ) :
    (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x := by
  ext v
  rw [mem_kerDistribution, mem_kerDistribution, hx u, _root_.smul_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right (hf u)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Where the values $`(\alpha_u)_x` of the slices of a smooth family of contact forms are the
multiples $`f u \cdot (\alpha_0)_x`, no $`f(u)` vanishes and the contact hyperplane does not move at
{lean}`x`. -/
theorem ne_zero_and_kerDistribution_eq_of_forall_apply_eq_smul
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    {f : ℝ → ℝ}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
      f u • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) :
    (∀ u, f u ≠ 0) ∧ ∀ u,
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
        (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x := by
  have hne (u : ℝ) : f u ≠ 0 := (smul_ne_zero_iff.1
    ((hx u).symm ▸ (isContactForm_iff_forall_isContactFormAt.1 (hc u) x).ne_zero)).1
  exact ⟨hne, kerDistribution_eq_of_forall_apply_eq_smul hne hx⟩

/-- *The Gray vector field vanishes where the slices are proportional.* If the values
$`(\alpha_u)_x` of the slices of a smooth family of contact forms at {lean}`x` are the multiples
$`f u \cdot (\alpha_0)_x`, the Gray vector field vanishes at {lean}`x` at all times. -/
theorem grayVectorField_eq_zero_of_forall_apply_eq_smul
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    {f : ℝ → ℝ}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
      f u • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) (u : ℝ) :
    α.grayVectorField u x = 0 :=
  grayVectorField_eq_zero_of_kerDistribution_eq hc
    (ne_zero_and_kerDistribution_eq_of_forall_apply_eq_smul hc hx).2 u

variable [T2Space M] in
/-- *Gray's isotopy rescales by the ratio of the factors where the slices are proportional.* Let the
value $`(\alpha_t)_x` of a smooth family of contact forms at {lean}`x` be $`f t \cdot (\alpha_0)_x`
for every {lean}`t`. Then the flow $`\varphi_{s,t}` of the Gray vector field pulls $`\alpha_t` back
to $`(f t / f s) \cdot \alpha_s` at {lean}`x`. -/
theorem mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq_smul
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    {f : ℝ → ℝ}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
      f u • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) (s t : ℝ) :
    TauCeti.mpullback I I (timeDependentFlowOf α.grayVectorField s t)
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
      (f t / f s) • (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x := by
  have hc' (u : ℝ) := isContactForm_iff_forall_isContactFormAt.1 (hc u) x
  -- `f` never vanishes, and `f 0 = 1` since `(α_0)ₓ` does not vanish. The contact hyperplane at
  -- `x` does not move, so the flow `φ_{s,t}` fixes `x`.
  obtain ⟨hne, hK⟩ := ne_zero_and_kerDistribution_eq_of_forall_apply_eq_smul hc hx
  have hf := differentiable_of_forall_apply_eq_smul (hc' 0).ne_zero hx
  have hf0 : f 0 = 1 :=
    smul_left_injective ℝ (hc' 0).ne_zero ((hx 0).symm.trans (one_smul ℝ _).symm)
  -- So `f` is positive, by the intermediate value theorem; it is also differentiable.
  have hf₀ (u : ℝ) : 0 < f u := by
    by_contra! hle
    obtain ⟨v, -, hv⟩ := intermediate_value_uIcc hf.continuous.continuousOn
      (Set.mem_uIcc.2 (Or.inl ⟨hle, hf0 ▸ zero_le_one⟩) : (0 : ℝ) ∈ uIcc (f u) (f 0))
    exact hne v hv
  rw [← coe_grayPartialDiffeomorph hc,
    mpullback_grayPartialDiffeomorph_apply hc (mem_grayPartialDiffeomorph_source hc hK s t)]
  simp only [grayPartialDiffeomorph_apply_eq_self hc hK]
  -- The Gray rate at `x` is the derivative `f' / f` of `log ∘ f`, so the rescaling factor
  -- `exp (∫ₛᵗ μ_u ∘ φ_{s,u} du)` of Gray's stability theorem is `f t / f s`.
  have hcont : Continuous fun u ↦ α.grayRate (u, x) :=
    (contMDiff_grayRate hc).continuous.comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ Real.log (f u))
      (fun u _ ↦ by
        rw [grayRate_eq_deriv_div_of_forall_apply_eq_smul (hc' u) hx]
        exact (hf u).hasDerivAt.log (hf₀ u).ne')
      (hcont.intervalIntegrable s t),
    Real.exp_sub, Real.exp_log (hf₀ t), Real.exp_log (hf₀ s)]

/-! ### The differential of Gray's isotopy where the slices are proportional -/

section Proportional

variable [T2Space M]
  (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
  {f : ℝ → ℝ}
  (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
    f u • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x)
include hc hx

/-- *The differential of Gray's isotopy preserves the contact form where the slices are
proportional.* If the values of the slices of a smooth family of contact forms at {lean}`x` are the
multiples $`(\alpha_u)_x = f u \cdot (\alpha_0)_x`, then the differential $`A` at {lean}`x` of the
flow of the Gray vector field from {lean}`s` to {lean}`t`, which fixes {lean}`x`, satisfies
$`(\alpha_0)_x(A v) = (\alpha_0)_x(v)`. In particular it preserves the contact hyperplane $`\xi_x`
and induces the identity on the contact line $`T_x M / \xi_x`. -/
theorem apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul (s t : ℝ)
    (v : TangentSpace I x) :
    (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
        ![mfderiv I I (timeDependentFlowOf α.grayVectorField s t) x v] =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x ![v] := by
  obtain ⟨hne, hK⟩ := ne_zero_and_kerDistribution_eq_of_forall_apply_eq_smul hc hx
  have h := congrArg (· ![v])
    (mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq_smul hc hx s t)
  rw [TauCeti.mpullback_apply_one, ← grayPartialDiffeomorph_apply hc,
    grayPartialDiffeomorph_apply_eq_self hc hK, hx t, hx s] at h
  simp only [_root_.smul_apply, smul_eq_mul] at h
  -- `h` reads `f t * (α_0)ₓ(A v) = f t / f s * (f s * (α_0)ₓ(v))`.
  refine mul_left_cancel₀ (hne t) (h.trans ?_)
  field_simp [hne s]

/-- *The differential of Gray's isotopy is symplectic on the contact hyperplane where the slices are
proportional.* Let the values of the slices of a smooth family of contact forms at {lean}`x` be the
multiples $`(\alpha_u)_x = f u \cdot (\alpha_0)_x`, and let $`(d\alpha_u)_x` be
$`f(u) \cdot (d\alpha_0)_x` on the contact hyperplane $`\xi_x = \ker (\alpha_0)_x` for every $`u`.
Then the differential $`A` at {lean}`x` of the flow of the Gray vector field from {lean}`s` to
{lean}`t` preserves $`(d\alpha_0)_x` on $`\xi_x`: $`d\alpha_x(A v, A w) = d\alpha_x(v, w)` for
$`v, w \in \xi_x`. -/
theorem mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul
    (hd : ∀ u, ∀ v ∈ RoughForm.ker
        (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
      ∀ w ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
        mextDeriv (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x ![v, w] =
          f u * mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
            ![v, w])
    (s t : ℝ) {v w : TangentSpace I x}
    (hv : v ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x)
    (hw : w ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) :
    mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
        ![mfderiv I I (timeDependentFlowOf α.grayVectorField s t) x v,
          mfderiv I I (timeDependentFlowOf α.grayVectorField s t) x w] =
      mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x ![v, w] := by
  obtain ⟨hne, hK⟩ := ne_zero_and_kerDistribution_eq_of_forall_apply_eq_smul hc hx
  -- The kernels of `(α_u)ₓ` and `(α_0)ₓ` agree, and `A` preserves them.
  have hker (u : ℝ) {z : TangentSpace I x} :
      z ∈ RoughForm.ker (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x ↔
        z ∈ RoughForm.ker
          (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x := by
    rw [← kerDistribution_eq_ker, ← kerDistribution_eq_ker, hK u]
  have hA {z : TangentSpace I x}
      (hz : z ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val
        x) :
      mfderiv I I (timeDependentFlowOf α.grayVectorField s t) x z ∈
        RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x := by
    refine RoughForm.mem_ker.2 ?_
    rw [apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul hc hx]
    exact RoughForm.mem_ker.1 hz
  -- Gray's isotopy pulls `α_t` back to a multiple of `α_s` near `x`, with factor `f t / f s` at
  -- `x`.
  have h := (grayPartialDiffeomorph hc s t).mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul
    (fun _ hy ↦ ⟨_, mpullback_grayPartialDiffeomorph_apply hc hy⟩)
    (mem_grayPartialDiffeomorph_source hc hK s t)
    (isContactForm_iff_forall_isContactFormAt.1 (hc s) x) (h := f t / f s)
    (by rw [coe_grayPartialDiffeomorph hc,
      mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq_smul hc hx])
    ((hker s).2 hv) ((hker s).2 hw)
  rw [grayPartialDiffeomorph_apply_eq_self hc hK, coe_grayPartialDiffeomorph hc,
    hd s _ hv _ hw] at h
  -- `h` gives `f t * dαₓ(A v, A w) = f t / f s * (f s * dαₓ(v, w))`.
  refine mul_left_cancel₀ (hne t) (((hd t _ (hA hv) _ (hA hw)).symm.trans h).trans ?_)
  field_simp [hne s]

/-- If the slices at {lean}`x` are proportional, the differentials at {lean}`x` of the flow of the
Gray vector field from time {lean}`t` solve the variational equation at {lean}`t`, with generator
the linearization of $`Y_t` in the preferred chart at {lean}`x`. -/
private theorem hasDerivAt_mfderiv_timeDependentFlowOf_grayVectorField_self (t : ℝ) :
    HasDerivAt (fun u ↦ (mfderiv I I (timeDependentFlowOf α.grayVectorField t u) x : E →L[ℝ] E))
      (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (α.grayVectorField t) (range I)) (extChartAt I x x)) t :=
  hasDerivAt_mfderiv_timeDependentFlowOf_self_of_forall_eq_zero
    ((contMDiff_grayVectorField hc).of_le (by simp))
    (grayVectorField_eq_zero_of_forall_apply_eq_smul hc hx) t

/-- *The linearization of the Gray vector field takes values in the contact hyperplane where the
slices are proportional.* If the values of the slices of a smooth family of contact forms at
{lean}`x` are the multiples $`(\alpha_u)_x = f u \cdot (\alpha_0)_x`, then the Gray vector fields
vanish at {lean}`x`, and the linearization $`L_t` of $`Y_t` at {lean}`x`, the derivative of its
coordinate expression in the preferred chart at {lean}`x`, takes values in the contact hyperplane
$`\xi_x`: $`(\alpha_0)_x(L_t v) = 0`. -/
theorem apply_fderiv_mpullbackWithin_grayVectorField_of_forall_apply_eq_smul (t : ℝ) (v : E) :
    (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
        ![fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (α.grayVectorField t) (range I)) (extChartAt I x x) v] = 0 := by
  -- The one-form `(α_0)ₓ` as a continuous linear functional.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, ∀ z : E,
      ℓ z = (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x ![z] :=
    ⟨LinearMap.toContinuousLinearMap (RoughForm.eval
        (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x : E →ₗ[ℝ] ℝ),
      fun z ↦ RoughForm.eval_apply _ x z⟩
  -- The curve `u ↦ (α_0)ₓ(dφ_{t,u}(x) v)` is constant, with velocity `(α_0)ₓ(L_t v)` at `u = t`.
  have hd := (ℓ.hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_mfderiv_timeDependentFlowOf_grayVectorField_self hc hx t))).unique
    ((hasDerivAt_const t (ℓ v)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp only [Function.comp_apply, hℓ]
      exact apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul hc hx t u v))
  rwa [ContinuousLinearMap.apply_apply, hℓ] at hd

/-- *The linearization of the Gray vector field is infinitesimally symplectic on the contact
hyperplane where the slices are proportional.* Let the values of the slices of a smooth family of
contact forms at {lean}`x` be the multiples $`(\alpha_u)_x = f u \cdot (\alpha_0)_x`, and let
$`(d\alpha_u)_x` be $`f(u) \cdot (d\alpha_0)_x` on the contact hyperplane
$`\xi_x = \ker (\alpha_0)_x` for every $`u`. Then the linearization $`L_t` of the Gray vector field
$`Y_t` at its zero {lean}`x`, read in the preferred chart at {lean}`x`, satisfies
$`d\alpha_x(L_t v, w) + d\alpha_x(v, L_t w) = 0` for $`v, w \in \xi_x`. Together with
{name}`TauCeti.SmoothForm.apply_fderiv_mpullbackWithin_grayVectorField_of_forall_apply_eq_smul`,
$`L_t` restricts to an infinitesimally symplectic endomorphism of $`(\xi_x, d\alpha_x)`. -/
theorem mextDeriv_fderiv_mpullbackWithin_grayVectorField_add_eq_zero
    (hd : ∀ u, ∀ v ∈ RoughForm.ker
        (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
      ∀ w ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
        mextDeriv (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x ![v, w] =
          f u * mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
            ![v, w])
    (t : ℝ) {v w : E}
    (hv : v ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x)
    (hw : w ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) :
    mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
        ![fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (α.grayVectorField t) (range I)) (extChartAt I x x) v, w] +
      mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
        ![v, fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (α.grayVectorField t) (range I)) (extChartAt I x x) w] = 0 := by
  -- The two-form `dαₓ` as a continuous bilinear map.
  obtain ⟨Bc, hB⟩ : ∃ Bc : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b : E, Bc a b =
      mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x ![a, b] :=
    ⟨LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      ((mextDerivₗ I 1 (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α)).bilinFormAt
        x : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)), fun a b ↦ by
      simp only [LinearMap.coe_toContinuousLinearMap']
      exact (mextDeriv_eq_bilinFormAt _ x a b).symm⟩
  -- The differentials of the flow from time `t`, as a curve of operators on the model space.
  obtain ⟨F, hF⟩ : ∃ F : ℝ → E →L[ℝ] E,
      F = fun u ↦ mfderiv I I (timeDependentFlowOf α.grayVectorField t u) x := ⟨_, rfl⟩
  have hA : HasDerivAt F (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
      (α.grayVectorField t) (range I)) (extChartAt I x x)) t := by
    subst hF
    exact hasDerivAt_mfderiv_timeDependentFlowOf_grayVectorField_self hc hx t
  have hFt : F t = ContinuousLinearMap.id ℝ E := by
    rw [hF]
    exact mfderiv_timeDependentFlowOf_self _ t x
  have hAv := hA.clm_apply (hasDerivAt_const t v)
  have hAw := hA.clm_apply (hasDerivAt_const t w)
  rw [map_zero, add_zero] at hAv hAw
  -- The curve `u ↦ dαₓ(F u v, F u w)` is constant; differentiate it at `u = t`.
  have h := ((Bc.hasFDerivAt.comp_hasDerivAt t hAv).clm_apply hAw).unique
    ((hasDerivAt_const t (Bc v w)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [hB, hB, hF]
      exact mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul hc hx hd
        t u hv hw))
  rwa [Function.comp_apply, hFt, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hB,
    hB] at h

end Proportional

/-! ### Gray's isotopy at a point with stationary contact data -/

variable [T2Space M]
  (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
  (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
    (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x)
include hc hx

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] hc in
/-- If the value of the slices at {lean}`x` does not move, neither does the contact hyperplane. This
is the hypothesis of {name}`TauCeti.SmoothForm.mem_grayPartialDiffeomorph_source` and
{name}`TauCeti.SmoothForm.grayPartialDiffeomorph_apply_eq_self`, so Gray's isotopy is defined at
{lean}`x` and fixes it. -/
theorem kerDistribution_eq_of_forall_apply_eq (u : ℝ) :
    (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution x :=
  kerDistribution_eq_of_forall_apply_eq_smul (f := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun u ↦ (hx u).trans (one_smul ℝ _).symm) u

omit [T2Space M] in
/-- If the value of the slices at {lean}`x` does not move, the Gray vector field vanishes at
{lean}`x` at all times. -/
theorem grayVectorField_eq_zero_of_forall_apply_eq (u : ℝ) : α.grayVectorField u x = 0 :=
  grayVectorField_eq_zero_of_forall_apply_eq_smul hc (f := fun _ ↦ 1)
    (fun u ↦ (hx u).trans (one_smul ℝ _).symm) u

/-- *Gray's isotopy pulls the forms back exactly where the family does not move.* If the value
$`(\alpha_u)_x` of a smooth family of contact forms at {lean}`x` does not depend on $`u`, then the
flow $`\varphi_{s,t}` of the Gray vector field from {lean}`s` to {lean}`t`, the map of Gray's
partial isotopy {name}`TauCeti.SmoothForm.grayPartialDiffeomorph`, pulls $`\alpha_t` back to
$`\alpha_s` at {lean}`x`: the rescaling factor
$`\exp\left(\int_s^t \mu_u \circ \varphi_{s,u} \, du\right)` is $`1` there. That the isotopy is
defined at {lean}`x` and fixes it is {name}`TauCeti.SmoothForm.mem_grayPartialDiffeomorph_source`
and {name}`TauCeti.SmoothForm.grayPartialDiffeomorph_apply_eq_self`, applied to
{name}`TauCeti.SmoothForm.kerDistribution_eq_of_forall_apply_eq`. -/
theorem mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq (s t : ℝ) :
    TauCeti.mpullback I I (timeDependentFlowOf α.grayVectorField s t)
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
      (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x := by
  -- This is the case of the constant factor `1`.
  simpa using mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq_smul hc
    (f := fun _ ↦ 1) (fun u ↦ (hx u).trans (one_smul ℝ _).symm) s t

/-- *The differential of Gray's isotopy preserves the contact form where the family does not move.*
If the value $`(\alpha_u)_x` of a smooth family of contact forms at {lean}`x` does not depend on
$`u`, then the differential $`A` at {lean}`x` of the flow of the Gray vector field from {lean}`s` to
{lean}`t`, which fixes {lean}`x`, satisfies $`\alpha_x(A v) = \alpha_x(v)`. In particular it
preserves the contact hyperplane $`\xi_x` and induces the identity on the contact line
$`T_x M / \xi_x`. -/
theorem apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq (s t : ℝ)
    (v : TangentSpace I x) :
    (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
        ![mfderiv I I (timeDependentFlowOf α.grayVectorField s t) x v] =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x ![v] :=
  apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul hc (f := fun _ ↦ 1)
    (fun u ↦ (hx u).trans (one_smul ℝ _).symm) s t v

end TauCeti.SmoothForm
