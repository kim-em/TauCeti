/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Contact.Gray.Relative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Contact.Interpolation
import TauCeti.Geometry.Contact.Levi
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Distribution.Annihilator
import TauCeti.Geometry.Manifold.Distribution.Complement
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Projection.Interpolation
import scripts.DocRoles

set_option doc.verso true

/-!
# Contact structures which agree to first order along a set

Let $`\xi_0` and $`\xi_1` be smooth hyperplane fields on a manifold $`M`, given by their hyperplanes
alone, and let $`\xi_0` be a contact structure along a set $`K`: its Levi form is nondegenerate at
every point of $`K`, as for a contact structure ({name}`TauCeti.IsContactDistribution`). Suppose
that $`\xi_0` and $`\xi_1` agree to first order along $`K`: at every $`x \in K` the hyperplanes
agree, $`\xi_1 x = \xi_0 x`, and so do their Levi forms, with values in the common contact line
$`T_x M / \xi_0 x`. This file proves that $`\xi_0` and $`\xi_1` are then related near $`K` by a
contactomorphism fixing $`K`
({forward (full := TauCeti.IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq)}`IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq`,
in the namespace TauCeti): a smooth partial diffeomorphism $`\varphi` of $`M`, whose source and
target are open neighbourhoods of $`K`, which fixes every point of $`K` and whose differential
carries $`\xi_0` onto $`\xi_1` on its source. At every point $`x` of $`K` its differential induces
the identity on the contact line $`T_x M / \xi_0 x`. Neither hyperplane field needs to be the kernel
of a global one-form or to be coorientable, and neither $`K` nor $`M` needs to be compact.

This is the version for contact structures of the comparison of contact forms which agree to first
order along a set
({name}`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_of_apply_eq`), the step of
the Legendrian and isotropic neighbourhood theorems which compares two contact structures once their
first-order data along the submanifold have been identified. Without global defining forms the
linear interpolation of forms is replaced by an interpolation of hyperplanes.

* *The interpolation.* Choose a smooth line field $`\mathcal{l}` complementary to $`\xi_0`
  ({name}`TauCeti.IsContMDiffDistribution.exists_isCompl`, which uses a Riemannian metric; this is
  why $`M` is assumed Hausdorff and σ-compact). At each point $`x`, the linear map which fixes
  $`\xi_0 x` and multiplies $`\mathcal{l} x` by $`s` ({name}`Submodule.interpolationMap`) carries
  $`\xi_1 x` to a subspace $`\xi_s x`. Then $`\xi_1 = \xi_1`, $`\xi_0 = \xi_0` wherever
  $`\mathcal{l}` is transverse to $`\xi_1`, and $`\xi_s x = \xi_0 x` for every $`s` at the points
  $`x` of $`K`.
* *Local defining forms.* If $`\alpha_0` and $`\alpha_1` define $`\xi_0` and $`\xi_1` near $`x`, and
  $`R` spans $`\mathcal{l}` near $`x` with $`\alpha_1(R) \ne 0`, then $`\xi_s` is the kernel of
  $`(1 - s) \alpha_1(R) \alpha_0 + s \alpha_0(R) \alpha_1` near $`x`. At a point of $`K` the forms
  $`\alpha_1(R) \alpha_0` and $`\alpha_0(R) \alpha_1` have the same value and, since the Levi form
  of a distribution computes the exterior derivative of its defining forms on it
  ({name}`TauCeti.RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm`), the same exterior
  derivative on the contact hyperplane. So all of their interpolations with $`s \in [0, 1]` are
  contact near $`x` ({name}`TauCeti.SmoothForm.exists_isOpen_forall_isContactFormAt_add_smul_sub`).
* *Gray stability.* On the open set $`W` covered by these neighbourhoods, $`s \mapsto \xi_s`,
  reparametrized by a smooth step function, is a smooth family of contact structures
  ({name}`TauCeti.IsContactDistributionFamily`) which does not move along $`K`. Relative Gray
  stability ({name}`TauCeti.IsContactDistributionFamily.exists_partialDiffeomorph_map_mfderiv_eq`)
  on $`W` gives the partial diffeomorphism, which is then read in $`M`.
* *The contact line.* At a point of $`K` the two rescaled forms $`\alpha_1(R) \alpha_0` and
  $`\alpha_0(R) \alpha_1` have the same value, so the value of their interpolation does not depend
  on the time there. Gray's isotopy then pulls it back exactly at that point, and so induces the
  identity on the contact line
  ({name}`TauCeti.IsContactDistributionFamily.mkQ_mfderiv_grayPartialDiffeomorph`).

## Main results

* {forward (full := TauCeti.IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq)}`IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq`,
  in the namespace TauCeti: two hyperplane fields which agree to first order along a set, along
  which they are contact, are related near it by a partial diffeomorphism fixing it and inducing the
  identity on the contact lines along it.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (the Legendrian and isotropic
  neighbourhood theorems, whose proofs compare two contact structures agreeing to first order
  along the submanifold).
-/

public section

noncomputable section

open Set Filter TopologicalSpace Module
open scoped Manifold Topology ContDiff

namespace TauCeti

/-! ### The interpolated hyperplane field -/

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ξ₀ ξ₁ ℓ : Π x : M, Submodule ℝ (TangentSpace I x)}

variable (ξ₁) in
/-- The hyperplanes interpolating between {lean}`ξ₀` and {lean}`ξ₁` along a line field {lean}`ℓ`
complementary to {lean}`ξ₀`: at {lean}`x`, the image of {lean}`ξ₁ x` under the map which fixes
{lean}`ξ₀ x` and multiplies {lean}`ℓ x` by {lean}`s`. -/
private def interpolation (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) (s : ℝ) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  (ξ₁ x).map ((ξ₀ x).interpolationMap (ℓ x) (hc x) s)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At $`s = 1` the interpolation is {lean}`ξ₁`. -/
private theorem interpolation_one (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) (x : M) :
    interpolation ξ₁ hc 1 x = ξ₁ x := by
  rw [interpolation, Submodule.interpolationMap_one, Submodule.map_id]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Where {lean}`ξ₁` and {lean}`ξ₀` agree, every interpolation agrees with them. -/
private theorem interpolation_of_eq (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) {x : M}
    (hx : ξ₁ x = ξ₀ x) (s : ℝ) : interpolation ξ₁ hc s x = ξ₀ x := by
  rw [interpolation, hx, Submodule.map_interpolationMap_left]

/-- *Defining forms of hyperplane fields with the same first-order data at a point.* Let {lean}`α₀`
and {lean}`α₁` be local defining forms of smooth hyperplane fields {lean}`ξ₀` and {lean}`ξ₁` near
{lean}`x`, where the hyperplanes and the Levi forms of {lean}`ξ₀` and {lean}`ξ₁` agree. For every
vector {lean}`r` at {lean}`x`, the forms $`\alpha_1(r) \alpha_0` and $`\alpha_0(r) \alpha_1` have
the same value at {lean}`x` and the same exterior derivative on the hyperplane. -/
private theorem apply_eq_and_mextDeriv_eq
    (hξ₀ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁) {x : M} (hx : ξ₁ x = ξ₀ x)
    (hL : ∀ u v : ξ₀ x, distributionLeviForm ξ₁ x (Submodule.inclusion hx.ge u)
      (Submodule.inclusion hx.ge v) = Submodule.factor hx.ge (distributionLeviForm ξ₀ x u v))
    {α₀ α₁ : SmoothForm I M ℝ 1} (hα₀ : ∀ᶠ y in 𝓝 x, RoughForm.ker α₀.val y = ξ₀ y)
    (hα₁ : ∀ᶠ y in 𝓝 x, RoughForm.ker α₁.val y = ξ₁ y) (r : TangentSpace I x) :
    α₀.val x ![r] • α₁.val x = α₁.val x ![r] • α₀.val x ∧
      ∀ v ∈ ξ₀ x, ∀ w ∈ ξ₀ x, α₀.val x ![r] * mextDeriv α₁.val x ![v, w] =
        α₁.val x ![r] * mextDeriv α₀.val x ![v, w] := by
  have hker : LinearMap.ker (RoughForm.eval α₀.val x) ≤ LinearMap.ker (RoughForm.eval α₁.val x) :=
    by rw [← RoughForm.ker_eq_ker_eval, ← RoughForm.ker_eq_ker_eval, hα₀.self_of_nhds,
      hα₁.self_of_nhds, hx]
  have hmul (w : TangentSpace I x) : α₀.val x ![r] * α₁.val x ![w] =
      α₁.val x ![r] * α₀.val x ![w] := by
    simpa only [RoughForm.eval_apply] using
      Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker hker r w
  refine ⟨ContinuousAlternatingMap.ext fun w ↦ ?_, fun v hv w hw ↦ ?_⟩
  · have hw : ![w 0] = w := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    simpa only [smul_apply, smul_eq_mul, hw] using hmul (w 0)
  -- A representative `w'` of the common Levi bracket of `v` and `w`.
  obtain ⟨w', hw'⟩ := Submodule.mkQ_surjective (ξ₀ x) (distributionLeviForm ξ₀ x ⟨v, hv⟩ ⟨w, hw⟩)
  have hw'₁ : (ξ₁ x).mkQ w' = distributionLeviForm ξ₁ x (Submodule.inclusion hx.ge ⟨v, hv⟩)
      (Submodule.inclusion hx.ge ⟨w, hw⟩) := by
    rw [hL, ← hw', Submodule.factor_mk]
  obtain ⟨U₀, hU₀, hxU₀, X₀, hX₀⟩ := isContMDiffDistribution_iff.1 hξ₀ x
  obtain ⟨U₁, hU₁, hxU₁, X₁, hX₁⟩ := isContMDiffDistribution_iff.1 hξ₁ x
  have e₀ := RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm (hX₀.of_le (by simp))
    (hU₀.mem_nhds hxU₀) (α₀.mdifferentiableAt x) (hα₀.mono fun _ h ↦ h.ge) hw'
  have e₁ : α₁.val x ![w'] = mextDeriv α₁.val x ![v, w] :=
    RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm (hX₁.of_le (by simp))
      (hU₁.mem_nhds hxU₁) (α₁.mdifferentiableAt x) (hα₁.mono fun _ h ↦ h.ge) hw'₁
  rw [← e₀, ← e₁]
  exact hmul w'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- *Membership in the interpolation, read in local defining forms.* Let {lean}`α₀` and {lean}`α₁`
be one-forms whose kernels at {lean}`y` are {lean}`ξ₀ y` and {lean}`ξ₁ y`, and let {lean}`ℓ y` be
spanned by a vector {lean}`r` with $`\alpha_1(r) \ne 0`. Then a vector {lean}`v` lies in the
interpolation at {lean}`s` exactly when
$`(1 - s) \alpha_1(r) \alpha_0(v) + s \alpha_0(r) \alpha_1(v) = 0`. -/
private theorem mem_interpolation_iff (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) {y : M}
    {α₀ α₁ : RoughForm I M ℝ 1} (h₀ : α₀.ker y = ξ₀ y) (h₁ : α₁.ker y = ξ₁ y)
    {r : TangentSpace I y} (hr : ℓ y = ℝ ∙ r) (hr₁ : α₁ y ![r] ≠ 0) (s : ℝ)
    (v : TangentSpace I y) :
    v ∈ interpolation ξ₁ hc s y ↔
      (1 - s) * (α₁ y ![r] * α₀ y ![v]) + s * (α₀ y ![r] * α₁ y ![v]) = 0 := by
  rw [interpolation, ← h₁, RoughForm.ker_eq_ker_eval,
    Submodule.map_ker_interpolationMap (hc y) ((RoughForm.ker_eq_ker_eval _ _).symm.trans h₀) hr
      (by rwa [RoughForm.eval_apply])]
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    RoughForm.eval_apply, mul_assoc]

/-- *The interpolation between rescaled local defining forms is contact near {lean}`x`.* Let the
hyperplanes and the Levi forms of the smooth hyperplane fields {lean}`ξ₀` and {lean}`ξ₁` agree at
{lean}`x`, where the Levi form of {lean}`ξ₀` is nondegenerate, let {lean}`α₀` be a local defining
form of {lean}`ξ₀` which does not vanish at {lean}`x`, {lean}`α₁` a local defining form of
{lean}`ξ₁`, and {lean}`r` a vector at {lean}`x`. If the smooth functions {lean}`a` and {lean}`b`
take the values $`\alpha_0(r)` and $`\alpha_1(r) \ne 0` at {lean}`x`, then the forms
$`b \alpha_0 + s (a \alpha_1 - b \alpha_0)`, $`s \in [0, 1]`, are contact on a neighbourhood of
{lean}`x`: the forms $`b \alpha_0` and $`a \alpha_1` agree to first order at {lean}`x`, in
particular they have the same value there. -/
private theorem exists_isOpen_forall_isContactFormAt_interpolation
    (hξ₀ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁) {x : M}
    (hx₀ : Function.Bijective (distributionLeviForm ξ₀ x)) (hx : ξ₁ x = ξ₀ x)
    (hL : ∀ u v : ξ₀ x, distributionLeviForm ξ₁ x (Submodule.inclusion hx.ge u)
      (Submodule.inclusion hx.ge v) = Submodule.factor hx.ge (distributionLeviForm ξ₀ x u v))
    {α₀ α₁ : SmoothForm I M ℝ 1} (hα₀ : ∀ᶠ y in 𝓝 x, RoughForm.ker α₀.val y = ξ₀ y)
    (hα₀x : α₀.val x ≠ 0) (hα₁ : ∀ᶠ y in 𝓝 x, RoughForm.ker α₁.val y = ξ₁ y)
    {r : TangentSpace I x} {a b : C^∞⟮I, M; ℝ⟯}
    (ha : a x = α₀.val x ![r]) (hb : b x = α₁.val x ![r]) (hb₀ : b x ≠ 0) :
    (SmoothForm.funSMulₗ a α₁).val x = (SmoothForm.funSMulₗ b α₀).val x ∧
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ s ∈ Icc (0 : ℝ) 1, IsContactFormAt
      (SmoothForm.funSMulₗ b α₀ + s • (SmoothForm.funSMulₗ a α₁ - SmoothForm.funSMulₗ b α₀)).val
        y := by
  -- Since the Levi form of `ξ₀` is nondegenerate at `x`, its defining form `α₀` is contact there.
  have hc₀ : IsContactFormAt α₀.val x := by
    obtain ⟨V, hV, hxV, X, hX⟩ := isContMDiffDistribution_iff.1 hξ₀ x
    exact (RoughForm.isContactFormAt_iff_bijective_distributionLeviForm (hX.of_le (by simp))
      (hV.mem_nhds hxV) (α₀.mdifferentiableAt x) hα₀).2 ⟨hα₀x, hx₀⟩
  obtain ⟨hval, hd⟩ := apply_eq_and_mextDeriv_eq hξ₀ hξ₁ hx hL hα₀ hα₁ r
  have hab : (SmoothForm.funSMulₗ a α₁).val x = (SmoothForm.funSMulₗ b α₀).val x := by
    simp only [SmoothForm.coe_funSMulₗ, ha, hb]
    exact hval
  have hmd {h : C^∞⟮I, M; ℝ⟯} : MDifferentiableAt I 𝓘(ℝ) h x :=
    h.contMDiff.mdifferentiableAt (by simp)
  have hker {v : TangentSpace I x} (hv : v ∈ RoughForm.ker (SmoothForm.funSMulₗ b α₀).val x) :
      α₀.val x ![v] = 0 ∧ α₁.val x ![v] = 0 := by
    rw [SmoothForm.coe_funSMulₗ, RoughForm.ker_fun_smul hb₀, hα₀.self_of_nhds] at hv
    exact ⟨RoughForm.mem_ker.1 (hα₀.self_of_nhds ▸ hv),
      RoughForm.mem_ker.1 (hα₁.self_of_nhds ▸ hx ▸ hv)⟩
  obtain ⟨N, hN, hxN, hcN⟩ := SmoothForm.exists_isOpen_forall_isContactFormAt_add_smul_sub
    (α₀ := SmoothForm.funSMulₗ b α₀) (α₁ := SmoothForm.funSMulₗ a α₁) (K := {x})
    (by
      simp only [Set.mem_singleton_iff, forall_eq, SmoothForm.coe_funSMulₗ]
      exact (isContactFormAt_fun_smul_iff hmd (α₀.mdifferentiableAt _) hb₀).2 hc₀)
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hab)
    (by
      simp only [Set.mem_singleton_iff, forall_eq]
      intro v hv w hw
      rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ,
        mextDeriv_fun_smul_apply hmd (α₁.mdifferentiableAt x),
        mextDeriv_fun_smul_apply hmd (α₀.mdifferentiableAt x), (hker hv).1, (hker hv).2,
        (hker hw).1, (hker hw).2, ha, hb]
      simp only [mul_zero, sub_zero, zero_add]
      refine hd v ?_ w ?_ <;> rw [← hα₀.self_of_nhds] <;> exact RoughForm.mem_ker.2 (hker ‹_›).1)
  exact ⟨hab, N, hN, hxN rfl, hcN⟩

variable [T2Space M]

/-- *Local defining families of the interpolation.* Let the hyperplanes and the Levi forms of the
smooth hyperplane fields {lean}`ξ₀` and {lean}`ξ₁` agree at {lean}`x`, where the Levi form of
{lean}`ξ₀` is nondegenerate. Then on an open neighbourhood of {lean}`x` the interpolation at $`0` is
{lean}`ξ₀`, and the interpolations reparametrized by the smooth step function are the kernels of the
slices of a smooth family of one-forms on {lean}`M`, which are contact there. The family
interpolates linearly between local defining forms $`\alpha_0` of {lean}`ξ₀` and $`\alpha_1` of
{lean}`ξ₁`, rescaled to agree on a local generator $`R` of {lean}`ℓ`: between
$`\alpha_1(R) \alpha_0` and $`\alpha_0(R) \alpha_1`. These two forms have the same value at
{lean}`x`, so the value of the family at {lean}`x` does not depend on the time. -/
private theorem exists_isOpen_isContactFormAt_kerDistribution_eq
    (hE : finrank ℝ E - 1 + 1 = finrank ℝ E)
    (hξ₀ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁)
    (hℓ : IsContMDiffDistribution I ∞ 1 ℓ) (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) {x : M}
    (hx₀ : Function.Bijective (distributionLeviForm ξ₀ x)) (hx : ξ₁ x = ξ₀ x)
    (hL : ∀ u v : ξ₀ x, distributionLeviForm ξ₁ x (Submodule.inclusion hx.ge u)
      (Submodule.inclusion hx.ge v) = Submodule.factor hx.ge (distributionLeviForm ξ₀ x u v)) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, interpolation ξ₁ hc 0 y = ξ₀ y) ∧
      ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1, (∀ t, ∀ y ∈ U,
        IsContactFormAt
            (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val y ∧
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
            α).kerDistribution y = interpolation ξ₁ hc (Real.smoothTransition t) y) ∧
        ∀ t, (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
          (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x := by
  -- Local defining forms `α₀` of `ξ₀` and `α₁` of `ξ₁`, and a local generator `R` of `ℓ`.
  obtain ⟨A, hA, hxA, β₀, hβ₀, hα₀⟩ := hξ₀.exists_isSmoothForm_ker_eq hE x
  set α₀ : SmoothForm I M ℝ 1 := ⟨β₀, hβ₀.mem_smoothBundleForms⟩
  obtain ⟨B, hB, hxB, β, hβ, hβB⟩ := hξ₁.exists_isSmoothForm_ker_eq hE x
  set α₁ : SmoothForm I M ℝ 1 := ⟨β, hβ.mem_smoothBundleForms⟩
  obtain ⟨C, hC, hxC, R, hR, hRℓ⟩ := hℓ.exists_span_singleton_eq x
  -- `R x` is a nonzero vector of `ℓ x`, so it lies outside `ξ₀ x = ξ₁ x`.
  have hRx {S : Submodule ℝ (TangentSpace I x)} (hS : S = ξ₀ x) : R x ∉ S := hS ▸ fun h ↦
    (hRℓ x hxC).2 <| Submodule.disjoint_def.1 (hc x).disjoint _ h
      ((hRℓ x hxC).1 ▸ Submodule.mem_span_singleton_self _)
  -- The functions `α₀(R)` and `α₁(R)` are smooth on `C`, and agree near `x` with smooth functions
  -- `a` and `b` on `M`.
  have hf (γ : SmoothForm I M ℝ 1) : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ γ.val y ![R y]) C :=
    fun y hy ↦ (γ.contMDiffAt_apply_vectorField (hR.contMDiffAt (hC.mem_nhds hy))).contMDiffWithinAt
  obtain ⟨a, ha⟩ := (hf α₀).exists_contMDiffMap_eventuallyEq (n := ⊤) (hC.mem_nhds hxC)
  obtain ⟨b, hb⟩ := (hf α₁).exists_contMDiffMap_eventuallyEq (n := ⊤) (hC.mem_nhds hxC)
  have hgx : α₁.val x ![R x] ≠ 0 := fun h ↦ hRx ((hβB x hxB).2.trans hx) (RoughForm.mem_ker.2 h)
  obtain ⟨hab, N, hN, hxN, hcN⟩ := exists_isOpen_forall_isContactFormAt_interpolation hξ₀ hξ₁
    hx₀ hx hL (eventually_of_mem (hA.mem_nhds hxA) fun y hy ↦ (hα₀ y hy).2) (hα₀ x hxA).1
    (eventually_of_mem (hB.mem_nhds hxB) fun y hy ↦ (hβB y hy).2)
    ha.self_of_nhds hb.self_of_nhds (hb.self_of_nhds ▸ hgx)
  -- An open neighbourhood `U` of `x` on which all these descriptions hold and `α₁(R) ≠ 0`.
  have hO : IsOpen (A ∩ B ∩ N ∩ (C ∩ (fun y ↦ α₁.val y ![R y]) ⁻¹' {0}ᶜ)) :=
    ((hA.inter hB).inter hN).inter ((hf α₁).continuousOn.isOpen_inter_preimage hC
      isOpen_compl_singleton)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp ((ha.and hb).and
    (hO.mem_nhds ⟨⟨⟨hxA, hxB⟩, hxN⟩, hxC, hgx⟩))
  refine ⟨U, hU, hxU, fun y hy ↦ ?_, SmoothForm.lineMapFamily (SmoothForm.funSMulₗ b α₀)
    (SmoothForm.funSMulₗ a α₁) (Real.smoothTransition.contDiff (n := ⊤)), fun t y hy ↦ ?_,
    -- At `x` the forms `α₁(R) α₀` and `α₀(R) α₁` agree, so the family does not move there.
    fun t ↦ by simp only [SmoothForm.mpullback_prodMk_lineMapFamily, Submodule.coe_add,
      SetLike.val_smul, AddSubgroupClass.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hab,
      sub_self, smul_zero]⟩
  all_goals
    obtain ⟨⟨hay, hby⟩, ⟨⟨hyA, hyB⟩, hyN⟩, hyC, hgy⟩ := hUsub hy
    have hmem := mem_interpolation_iff hc (α₀ := α₀.val) (α₁ := α₁.val) (hα₀ y hyA).2
      (hβB y hyB).2 (hRℓ y hyC).1 hgy
  · -- At `s = 0` the interpolation is `ξ₀`, since `α₁(R) ≠ 0` at `y`.
    ext v
    rw [hmem, ← (hα₀ y hyA).2, RoughForm.mem_ker]
    simp only [sub_zero, one_mul, zero_mul, add_zero, mul_eq_zero]
    exact or_iff_right hgy
  rw [SmoothForm.mpullback_prodMk_lineMapFamily]
  refine ⟨hcN y hyN _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, ?_⟩
  ext v
  rw [SmoothForm.mem_kerDistribution, hmem]
  simp only [Submodule.coe_add, SetLike.val_smul, AddSubgroupClass.coe_sub,
    SmoothForm.coe_funSMulₗ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_apply, smul_apply,
    sub_apply, smul_eq_mul, hay, hby]
  constructor <;> intro h <;> linear_combination h

/-! ### Relative Gray stability for contact structures agreeing to first order -/

variable [SigmaCompactSpace M] [I.Boundaryless]

omit [SigmaCompactSpace M] in
/-- *Gray's isotopy of the interpolation induces the identity on the contact line where the two
hyperplane fields agree.* Let the reparametrized interpolations form a smooth family of contact
structures on an open set {lean}`W`, and let $`x \in W` be a point where {lean}`ξ₁ x = ξ₀ x`.
Suppose that near {lean}`x` they are, at all times, the kernels of the slices of a smooth family of
one-forms {lean}`α` on {lean}`M` which are contact there, whose value at {lean}`x` does not depend
on the time. Then the differential at {lean}`x` of Gray's isotopy from time $`0` to time $`1`
induces the identity on $`T_x M / \xi_0 x`. -/
private theorem mkQ_mfderiv_grayPartialDiffeomorph_interpolation
    (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) {W : Opens M}
    (hfam : IsContactDistributionFamily (I := I)
      (fun t (y : W) ↦ interpolation ξ₁ hc (Real.smoothTransition t) y))
    {x : M} (hxW : x ∈ W) (hx : ξ₁ x = ξ₀ x) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1}
    (hα : ∀ t, ∀ y ∈ U,
      IsContactFormAt (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val
          y ∧
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          α).kerDistribution y = interpolation ξ₁ hc (Real.smoothTransition t) y)
    (hαx : ∀ t, (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x)
    (v : TangentSpace I x) :
    (ξ₀ x).mkQ (mfderiv I I (hfam.grayPartialDiffeomorph 0 1) ⟨x, hxW⟩ v) = (ξ₀ x).mkQ v := by
  -- Restricted to `U ∩ W`, `α` is a local defining family at all times, with constant value at `x`.
  let U' : Opens W := ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtypeVal⟩
  have h := hfam.mkQ_mfderiv_grayPartialDiffeomorph (U := U') (x := ⟨x, hxW⟩) hxU
    (fun t ↦ isLocalContactFormFamily_restrict
      (ξ := fun t y ↦ interpolation ξ₁ hc (Real.smoothTransition t) y)
      (fun t y ↦ hα t _ y.property) t)
    (fun u ↦ by
      simp only [SmoothForm.mpullback_prodMk_mpullback_prodMap _ contMDiff_subtypeVal,
        SmoothForm.coe_mpullback_subtype_val_apply]
      exact hαx u) 0 1 v
  -- At time `0` the interpolation at `x` is `ξ₀ x`.
  rwa [Real.smoothTransition.zero, interpolation_of_eq hc hx] at h

/-- The nondegenerate case of
{forward}`IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq`:
{lean}`K` contains a point {lean}`x₀` and {lean}`M` has positive dimension. -/
private theorem exists_partialDiffeomorph_of_mem_of_finrank_pos
    (hξ₀ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁) {K : Set M}
    (hK₀ : ∀ x ∈ K, Function.Bijective (distributionLeviForm ξ₀ x)) (hK : ∀ x ∈ K, ξ₁ x = ξ₀ x)
    (hL : ∀ x (hx : x ∈ K) (u v : ξ₀ x),
      distributionLeviForm ξ₁ x (Submodule.inclusion (hK x hx).ge u)
          (Submodule.inclusion (hK x hx).ge v) =
        Submodule.factor (hK x hx).ge (distributionLeviForm ξ₀ x u v)) {x₀ : M} (hx₀ : x₀ ∈ K)
    (hE : 0 < finrank ℝ E) :
    ∃ φ : PartialDiffeomorph I I M M ∞, K ⊆ φ.source ∧ K ⊆ φ.target ∧ (∀ x ∈ K, φ x = x) ∧
      (∀ x ∈ φ.source, (ξ₀ x).map (mfderiv I I φ x).toLinearMap = ξ₁ (φ x)) ∧
      ∀ x ∈ K, ∀ v, (ξ₀ x).mkQ (mfderiv I I φ x v) = (ξ₀ x).mkQ v := by
  have : Nonempty M := ⟨x₀⟩
  -- A line field `ℓ` complementary to `ξ₀`, along which the hyperplanes are interpolated.
  obtain ⟨ℓ, hℓ, hc⟩ := hξ₀.exists_isCompl
  rw [show finrank ℝ E - (finrank ℝ E - 1) = 1 by omega] at hℓ
  -- Near each point of `K` the interpolations are kernels of contact forms; let `W` be the union
  -- of these neighbourhoods.
  choose U hU hxU h0 α hα using fun x (hx : x ∈ K) ↦
    exists_isOpen_isContactFormAt_kerDistribution_eq (by omega) hξ₀ hξ₁ hℓ hc (hK₀ x hx)
      (hK x hx) (hL x hx)
  let W : Opens M := ⟨⋃ x, ⋃ hx : x ∈ K, U x hx, isOpen_iUnion fun x ↦ isOpen_iUnion (hU x)⟩
  have hKW : K ⊆ W := fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, hxU x hx⟩
  have hW : Nonempty W := ⟨⟨x₀, hKW hx₀⟩⟩
  -- On `W` the reparametrized interpolations form a smooth family of contact structures, which
  -- does not move along `K`.
  have hfam : IsContactDistributionFamily (I := I)
      (fun t (y : W) ↦ interpolation ξ₁ hc (Real.smoothTransition t) y) :=
    isContactDistributionFamily_restrict fun y hy ↦ by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      exact ⟨U x hx, hU x hx, hyx, α x hx, (hα x hx).1⟩
  have hK' (y : W) (hy : y ∈ Subtype.val ⁻¹' K) (u : ℝ) :
      interpolation ξ₁ hc (Real.smoothTransition u) y =
        interpolation ξ₁ hc (Real.smoothTransition 0) y :=
    (interpolation_of_eq hc (hK y hy) _).trans (interpolation_of_eq hc (hK y hy) _).symm
  -- Gray's partial isotopy `Ψ` of this family from time `0` to time `1`.
  set Ψ := hfam.grayPartialDiffeomorph 0 1
  -- Read `Ψ` in `M`: on `W` its lift has the values and the differentials of `Ψ`.
  refine ⟨Ψ.liftOpens hW, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx v ↦ ?_⟩
  · rw [PartialDiffeomorph.liftOpens_source]
    exact ⟨⟨x, hKW hx⟩, hfam.mem_grayPartialDiffeomorph_source (hK' _ hx) 0 1, rfl⟩
  · rw [PartialDiffeomorph.liftOpens_target]
    exact ⟨⟨x, hKW hx⟩, hfam.mem_grayPartialDiffeomorph_target (hK' _ hx) 0 1, rfl⟩
  · exact (Ψ.liftOpens_apply_coe ⟨x, hKW hx⟩).trans
      (congrArg Subtype.val (hfam.grayPartialDiffeomorph_apply_eq_self (hK' _ hx) 0 1))
  · rw [PartialDiffeomorph.liftOpens_source] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    -- At time `0` the interpolation is `ξ₀` on `W`, and at time `1` it is `ξ₁`.
    obtain ⟨x, hxK, hyx⟩ := mem_iUnion₂.1 y.property
    have h := hfam.map_mfderiv_grayPartialDiffeomorph hy
    rw [Real.smoothTransition.zero, Real.smoothTransition.one, h0 x hxK y hyx,
      interpolation_one] at h
    rw [Ψ.liftOpens_apply_coe y, ← h]
    congr 1
    exact LinearMap.ext (Ψ.mfderiv_liftOpens_apply_coe y)
  -- Along `K`, `Ψ` induces the identity on the contact line.
  rw [Ψ.mfderiv_liftOpens_apply_coe ⟨x, hKW hx⟩ v]
  exact mkQ_mfderiv_grayPartialDiffeomorph_interpolation hc hfam (hKW hx) (hK x hx) (hU x hx)
    (hxU x hx) (hα x hx).1 (hα x hx).2 v

/-- *Contact structures agreeing to first order along a set are related by a contactomorphism fixing
it.* Let {lean}`ξ₀` and {lean}`ξ₁` be smooth hyperplane fields on a Hausdorff σ-compact boundaryless
manifold, and let {lean}`K` be a set at each point $`x` of which {lean}`ξ₀` is a contact structure,
that is, its Levi form is nondegenerate, the hyperplanes agree, $`\xi_1 x = \xi_0 x`, and so do the
Levi forms, read in the common contact line $`T_x M / \xi_0 x`. Then there is a smooth partial
diffeomorphism $`\varphi` of {lean}`M`, whose source and target are open neighbourhoods of
{lean}`K`, which fixes every point of {lean}`K` and whose differential carries {lean}`ξ₀` onto
{lean}`ξ₁` at every point of its source. No contact form, coorientation or compactness is assumed,
and {lean}`ξ₀` need only be contact along {lean}`K`. At every point $`x` of {lean}`K` the
differential of $`\varphi` induces the identity on the contact line $`T_x M / \xi_0 x`. -/
theorem IsContMDiffDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq
    (hξ₀ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁) {K : Set M}
    (hK₀ : ∀ x ∈ K, Function.Bijective (distributionLeviForm ξ₀ x)) (hK : ∀ x ∈ K, ξ₁ x = ξ₀ x)
    (hL : ∀ x (hx : x ∈ K) (u v : ξ₀ x),
      distributionLeviForm ξ₁ x (Submodule.inclusion (hK x hx).ge u)
          (Submodule.inclusion (hK x hx).ge v) =
        Submodule.factor (hK x hx).ge (distributionLeviForm ξ₀ x u v)) :
    ∃ φ : PartialDiffeomorph I I M M ∞, K ⊆ φ.source ∧ K ⊆ φ.target ∧ (∀ x ∈ K, φ x = x) ∧
      (∀ x ∈ φ.source, (ξ₀ x).map (mfderiv I I φ x).toLinearMap = ξ₁ (φ x)) ∧
      ∀ x ∈ K, ∀ v, (ξ₀ x).mkQ (mfderiv I I φ x v) = (ξ₀ x).mkQ v := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨(Diffeomorph.refl I M ∞).toPartialDiffeomorph.restrOpen ∅ isOpen_empty, by simp,
      by simp, by simp, fun x hx ↦ by simp at hx, fun x hx ↦ by simp at hx⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hE | hE
  · -- In dimension zero every tangent space is `0`, so the identity works.
    have : Subsingleton E := Module.finrank_zero_iff.1 hE
    have (y : M) : Subsingleton (Submodule ℝ (TangentSpace I y)) :=
      (Submodule.subsingleton_iff ℝ).2 ‹Subsingleton E›
    exact ⟨(Diffeomorph.refl I M ∞).toPartialDiffeomorph, by simp, by simp, by simp,
      fun x _ ↦ Subsingleton.elim _ _,
      fun x _ v ↦ congrArg (ξ₀ x).mkQ (Subsingleton.elim (α := E) _ _)⟩
  exact exists_partialDiffeomorph_of_mem_of_finrank_pos hξ₀ hξ₁ hK₀ hK hL hx₀ hE

end Manifold

end TauCeti
