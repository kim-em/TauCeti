/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.VectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Contact vector fields are the fields whose local flows preserve the contact structure

A vector field $`X` preserves a hyperplane field $`\xi` in the sense of
{name}`TauCeti.PreservesDistribution`, an infinitesimal condition on Lie brackets. This file
compares it with invariance of $`\xi = \ker \alpha` under the maximal local flow $`\varphi` of $`X`
({name}`TauCeti.flowOf`, defined on the open domain {name}`TauCeti.flowDomain`): the differential of
every local time-$`t` map sends the hyperplane at $`x` into the hyperplane at $`\varphi_t x`,

$`d\varphi_t(\ker \alpha_x) \subseteq \ker \alpha_{\varphi_t x}` whenever $`\varphi_t x` is defined.

No completeness of $`X` is assumed: only the local flow on its maximal domain enters.

* For any one-form $`\alpha` vanishing nowhere and any $`C^1` vector field $`X`, flow invariance
  implies that $`X` preserves $`\ker \alpha`
  ({forward}`TauCeti.SmoothForm.preservesDistribution_kerDistribution_of_mfderiv_flowOf_mem`): the
  pullbacks $`(\varphi_t^* \alpha)_x` vanish on $`\ker \alpha_x` for small $`t`, and their velocity
  at $`t = 0` is $`L_X \alpha`.
* Conversely, if $`L_X \alpha = g \alpha` for a continuous function $`g`, then the local flow
  rescales $`\alpha` pointwise and therefore preserves $`\ker \alpha`
  ({forward}`TauCeti.SmoothForm.mfderiv_flowOf_mem_kerDistribution_of_mlieDerivForm_eq_smul`).
* For a contact form $`\alpha`, every $`C^1` contact vector field is the contact Hamiltonian vector
  field of $`\alpha(X)`, for which $`L_X \alpha = (R_{\alpha} \alpha(X)) \alpha` with a continuous
  coefficient. Hence a $`C^1` vector field preserves the contact structure $`\ker \alpha` exactly
  when its local flow does
  ({forward}`TauCeti.SmoothForm.IsContactForm.preservesDistribution_kerDistribution_iff_mfderiv_flowOf`),
  and a $`C^1` vector field whose local flow preserves $`\ker \alpha` is the contact Hamiltonian
  vector field $`X_{\alpha(X)}` of its Hamiltonian
  ({forward}`TauCeti.SmoothForm.IsContactForm.eq_contactHamiltonianVectorField_iff_mfderiv_flowOf`).

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.3 (contact vector fields and their flows).
-/

public section

open Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1} {X : (x : M) → TangentSpace I x}

/-- *A vector field whose local flow preserves $`\ker \alpha` preserves $`\ker \alpha`.* Let
{lean}`α` be a one-form vanishing nowhere and {lean}`X` a $`C^1` vector field whose maximal flow
$`\varphi` satisfies $`d\varphi_t(\ker \alpha_x) \subseteq \ker \alpha_{\varphi_t x}` wherever
$`\varphi_t x` is defined. Then {lean}`X` preserves the hyperplane field $`\ker \alpha`. The form
{lean}`α` need not be a contact form, and {lean}`X` need not be complete. -/
theorem preservesDistribution_kerDistribution_of_mfderiv_flowOf_mem (hα : ∀ x, α.val x ≠ 0)
    (hX : ContMDiff I I.tangent 1 (T% X))
    (h : ∀ t x, (t, x) ∈ flowDomain X → ∀ v ∈ α.kerDistribution x,
      mfderiv I I (flowOf X t) x v ∈ α.kerDistribution (flowOf X t x)) :
    PreservesDistribution I α.kerDistribution X := by
  refine (preservesDistribution_kerDistribution_iff_mlieDerivForm hα).2 fun x v hv ↦ ?_
  -- The pullbacks `(φₛ^* α)ₓ`, evaluated on `v`, have velocity `(L_X α)ₓ v` at `s = 0`.
  have hd : HasDerivAt (fun s ↦ TauCeti.mpullback I I (flowOf X s) α.val x ![v])
      (mlieDerivForm X α.val x ![v]) 0 :=
    (ContinuousAlternatingMap.apply ℝ E ℝ ![v]).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_mpullback_flowOf_zero hX x (α.mdifferentiable x))
  -- They vanish for small `s`, since `φₛ` is then defined at `x` and maps `v` into `ker α`.
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 0]
      fun s ↦ TauCeti.mpullback I I (flowOf X s) α.val x ![v] := by
    filter_upwards [(isOpen_setOf_mem_flowDomain hX continuous_id continuous_const).mem_nhds
      (mem_flowDomain_zero (hX x))] with s hs
    have hs' := mem_kerDistribution.1 (h s x hs v hv)
    rw [TauCeti.mpullback_apply_one]
    exact hs'.symm
  exact (hd.congr_of_eventuallyEq hev).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- *A local flow rescaling {lean}`α` preserves $`\ker \alpha`.* If the Lie derivative of {lean}`α`
along a $`C^1` vector field {lean}`X` is $`g \alpha` for a continuous function {lean}`g`, then the
maximal flow $`\varphi` of {lean}`X` satisfies
$`d\varphi_t(\ker \alpha_x) \subseteq \ker \alpha_{\varphi_t x}` wherever $`\varphi_t x` is defined.
-/
theorem mfderiv_flowOf_mem_kerDistribution_of_mlieDerivForm_eq_smul
    (hX : ContMDiff I I.tangent 1 (T% X)) {g : M → ℝ} (hg : Continuous g)
    (hL : mlieDerivForm X α.val = fun y ↦ g y • α.val y) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain X) {v : TangentSpace I x} (hv : v ∈ α.kerDistribution x) :
    mfderiv I I (flowOf X t) x v ∈ α.kerDistribution (flowOf X t x) := by
  have h := congrArg (fun β ↦ β ![v])
    (mpullback_flowOf_apply_eq_exp_integral_smul hX hg α.mdifferentiable hL hx)
  rw [mem_kerDistribution] at hv ⊢
  simpa only [TauCeti.mpullback_apply_one, _root_.smul_apply, hv,
    smul_zero] using h

namespace IsContactForm

variable (hα : α.IsContactForm)
include hα

/-- *Contact vector fields are the fields whose local flows preserve the contact structure.* For a
contact form {lean}`α`, a $`C^1` vector field {lean}`X` preserves $`\xi = \ker \alpha` exactly when
its maximal flow $`\varphi` satisfies $`d\varphi_t(\xi_x) \subseteq \xi_{\varphi_t x}` wherever
$`\varphi_t x` is defined. Completeness of {lean}`X` is not needed. -/
theorem preservesDistribution_kerDistribution_iff_mfderiv_flowOf
    (hX : ContMDiff I I.tangent 1 (T% X)) :
    PreservesDistribution I α.kerDistribution X ↔
      ∀ t x, (t, x) ∈ flowDomain X → ∀ v ∈ α.kerDistribution x,
        mfderiv I I (flowOf X t) x v ∈ α.kerDistribution (flowOf X t x) := by
  refine ⟨fun hpres t x hx v hv ↦ ?_, preservesDistribution_kerDistribution_of_mfderiv_flowOf_mem
    (fun x ↦ (isContactForm_iff_forall_isContactFormAt.1 hα x).ne_zero) hX⟩
  have hXd : MDiff (T% X) := hX.mdifferentiable one_ne_zero
  -- A contact vector field is the contact Hamiltonian vector field of its Hamiltonian `α(X)`, so
  -- `L_X α = (R_α α(X)) α`, with a continuous coefficient since `α(X)` is `C¹`.
  have hH := (hα.preservesDistribution_kerDistribution_iff hXd).1 hpres
  have hg : Continuous fun y ↦ mvfderiv I (fun z ↦ α.val z ![X z]) y (α.reebVectorField y) :=
    (hα.contMDiff_mvfderiv_reebVectorField (n := 0) (by simp)
      (α.contMDiff_apply_vectorField (n := 1) hX)).continuous
  exact mfderiv_flowOf_mem_kerDistribution_of_mlieDerivForm_eq_smul hX hg
    (hH.mlieDerivForm_eq hXd) hx hv

/-- *A vector field whose local flow preserves the contact structure is a contact Hamiltonian vector
field.* For a contact form {lean}`α`, a $`C^1` vector field {lean}`X` is the contact Hamiltonian
vector field $`X_{\alpha(X)}` of its Hamiltonian exactly when its maximal flow $`\varphi` satisfies
$`d\varphi_t(\xi_x) \subseteq \xi_{\varphi_t x}` for $`\xi = \ker \alpha`, wherever $`\varphi_t x`
is defined. -/
theorem eq_contactHamiltonianVectorField_iff_mfderiv_flowOf
    (hX : ContMDiff I I.tangent 1 (T% X)) :
    X = α.contactHamiltonianVectorField (fun y ↦ α.val y ![X y]) ↔
      ∀ t x, (t, x) ∈ flowDomain X → ∀ v ∈ α.kerDistribution x,
        mfderiv I I (flowOf X t) x v ∈ α.kerDistribution (flowOf X t x) :=
  (hα.preservesDistribution_kerDistribution_iff_eq (hX.mdifferentiable one_ne_zero)).symm.trans
    (hα.preservesDistribution_kerDistribution_iff_mfderiv_flowOf hX)

end IsContactForm

end TauCeti.SmoothForm
