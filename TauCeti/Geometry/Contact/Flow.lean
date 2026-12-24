/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.StableHamiltonian.Flow
public import TauCeti.Geometry.Contact.Hamiltonian
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Manifold.Flow.Monodromy
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Flows of contact Hamiltonian and Reeb vector fields

Let $`\alpha` be a contact form on a finite-dimensional boundaryless manifold $`M` and let $`X` be
the contact Hamiltonian vector field of a function $`f`, so that
$`L_X \alpha = (R_{\alpha} f) \alpha`, where $`R_{\alpha}` is the Reeb vector field. Wherever the
maximal flow $`\varphi` of $`X` ({name}`TauCeti.flowOf`) through $`x` is defined at time $`t`, it
rescales $`\alpha` by a positive factor:

$`(\varphi_t^* \alpha)_x = \exp\left(\int_0^t (R_{\alpha} f)(\varphi_s(x))\, ds\right) \alpha_x`

({forward (full := TauCeti.SmoothForm.IsContactHamiltonianVectorField.mpullback_flowOf_apply)}`IsContactHamiltonianVectorField.mpullback_flowOf_apply`).
So each local time-$`t` map pulls $`\alpha` back at $`x` to a positive multiple of $`\alpha_x`, as a
cooriented contactomorphism does
({forward (full := TauCeti.SmoothForm.IsContactHamiltonianVectorField.exists_pos_mpullback_flowOf_apply_eq_smul)}`IsContactHamiltonianVectorField.exists_pos_mpullback_flowOf_apply_eq_smul`).
The strictness test holds orbit by orbit: the local flow preserves $`\alpha` at $`x` at every time
at which it is defined, that is, the rescaling factor is $`1` there, exactly when $`R_{\alpha} f`
vanishes along the trajectory of $`x`
({forward (full := TauCeti.SmoothForm.IsContactHamiltonianVectorField.forall_mpullback_flowOf_apply_eq_self_iff)}`IsContactHamiltonianVectorField.forall_mpullback_flowOf_apply_eq_self_iff`).
So the local flow preserves $`\alpha` itself exactly when $`f` is invariant under the Reeb vector
field, $`R_{\alpha} f = 0`
({forward (full := TauCeti.SmoothForm.IsContactHamiltonianVectorField.mpullback_flowOf_apply_eq_self_iff)}`IsContactHamiltonianVectorField.mpullback_flowOf_apply_eq_self_iff`).
In particular the local Reeb flow, the flow of the constant Hamiltonian $`1`, preserves $`\alpha`
({forward (full := TauCeti.SmoothForm.IsContactForm.mpullback_flowOf_reebVectorField_apply)}`IsContactForm.mpullback_flowOf_reebVectorField_apply`).
None of this needs completeness.

When $`X` is complete, which holds for instance on a compact manifold
({name}`TauCeti.isCompleteVectorField_of_compactSpace`) or when $`f` is $`C^2` with compact support
({forward (full := TauCeti.SmoothForm.IsContactForm.isCompleteVectorField_contactHamiltonianVectorField_of_hasCompactSupport)}`IsContactForm.isCompleteVectorField_contactHamiltonianVectorField_of_hasCompactSupport`),
since $`X` vanishes off the support of $`f`, its maximal flow is the global flow $`\psi`, and the
time-$`t` maps are diffeomorphisms. For smooth $`f` they are then cooriented contactomorphisms of
$`\alpha`
({forward (full := TauCeti.SmoothForm.IsContactHamiltonianVectorField.preservesCoorientation_globalFlowDiffeomorph)}`IsContactHamiltonianVectorField.preservesCoorientation_globalFlowDiffeomorph`),
and strict contactomorphisms for every $`t` exactly when $`R_{\alpha} f = 0`
({forward (full := TauCeti.SmoothForm.IsContactHamiltonianVectorField.isStrictContactomorphism_globalFlowDiffeomorph_iff)}`IsContactHamiltonianVectorField.isStrictContactomorphism_globalFlowDiffeomorph_iff`).
In particular a complete Reeb flow consists of strict contactomorphisms
({forward (full := TauCeti.SmoothForm.IsContactForm.isStrictContactomorphism_globalFlowDiffeomorph_reebVectorField)}`IsContactForm.isStrictContactomorphism_globalFlowDiffeomorph_reebVectorField`),
and is packaged as a topological $`\operatorname{Flow}(\mathbb{R}, M)` in
{forward (full := TauCeti.SmoothForm.IsContactForm.reebFlow)}`IsContactForm.reebFlow` without rest
points
({forward (full := TauCeti.SmoothForm.IsContactForm.exists_reebFlow_ne)}`IsContactForm.exists_reebFlow_ne`).
The complete Reeb flow is jointly smooth
({forward (full := TauCeti.SmoothForm.IsContactForm.contMDiff_reebFlow_uncurry)}`IsContactForm.contMDiff_reebFlow_uncurry`)
and preserves $`\alpha`, $`R_{\alpha}`, $`\xi = \ker \alpha` and $`d\alpha`
({forward (full := TauCeti.SmoothForm.IsContactForm.mpullback_reebFlow_apply)}`IsContactForm.mpullback_reebFlow_apply`,
{forward (full := TauCeti.SmoothForm.IsContactForm.mfderiv_reebFlow_apply_self)}`IsContactForm.mfderiv_reebFlow_apply_self`,
{forward (full := TauCeti.SmoothForm.IsContactForm.mfderiv_reebFlow_mem_kerDistribution)}`IsContactForm.mfderiv_reebFlow_mem_kerDistribution`,
{forward (full := TauCeti.SmoothForm.IsContactForm.mextDeriv_mfderiv_reebFlow)}`IsContactForm.mextDeriv_mfderiv_reebFlow`).

## Symplectic transport and linearized Reeb return maps

* *Symplectic transport along the local Reeb flow*
  ({forward (full := TauCeti.SmoothForm.IsContactForm.kerFlowLinearMap)}`IsContactForm.kerFlowLinearMap`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.kerFlowEquiv)}`IsContactForm.kerFlowEquiv`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.isSymplectomorphism_kerFlowEquiv)}`IsContactForm.isSymplectomorphism_kerFlowEquiv`):
  wherever the local Reeb flow $`\Phi_t` is defined at $`p` and sends $`p` to $`q`, its differential
  preserves $`\alpha` and $`d\alpha`, hence restricts to a linear symplectomorphism
  $`(\xi_p, d\alpha_p) \simeq (\xi_q, d\alpha_q)`, an $`\mathbb{R}`-linear equivalence.
* *Linearized Reeb return maps*
  ({forward (full := TauCeti.SmoothForm.IsContactForm.linearizedReebReturn)}`IsContactForm.linearizedReebReturn`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.linearizedReebReturnEquiv)}`IsContactForm.linearizedReebReturnEquiv`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.linearizedReebReturn_natCast_mul)}`IsContactForm.linearizedReebReturn_natCast_mul`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.linearizedReebReturn_add)}`IsContactForm.linearizedReebReturn_add`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.conj_kerFlowEquiv_linearizedReebReturn)}`IsContactForm.conj_kerFlowEquiv_linearizedReebReturn`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.hasEigenvalue_linearizedReebReturn_iff_of_flowOf)}`IsContactForm.hasEigenvalue_linearizedReebReturn_iff_of_flowOf`,
  {forward (full := TauCeti.SmoothForm.IsContactForm.charpoly_mfderiv_flowOf_reebVectorField)}`IsContactForm.charpoly_mfderiv_flowOf_reebVectorField`):
  when the maximal flow is defined at $`(T, p)` and $`\Phi_T(p) = p`, restricting $`d\Phi_T(p)` to
  $`\xi_p` yields a linear symplectomorphism whose iterates obey the power law, which is
  multiplicative in the return time, whose conjugacy class is invariant along the trajectory, and
  whose full monodromy characteristic polynomial splits as $`(X - 1)` times its characteristic
  polynomial.

The symplectic transport, the linearized Reeb return maps and the complete Reeb flow are the case
$`\omega = d\alpha` of the characteristic flow of a stable Hamiltonian structure $`(\alpha, \omega)`
({name}`TauCeti.SmoothForm.IsStableHamiltonian.kerFlowEquiv`,
{name}`TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturn`,
{name}`TauCeti.SmoothForm.IsStableHamiltonian.characteristicFlow`), applied to the structure
$`(\alpha, d\alpha)` of a contact form
({name}`TauCeti.SmoothForm.IsContactForm.isStableHamiltonian`), and are derived from it. The action
of Reeb integral curves
({name}`TauCeti.SmoothForm.IsStableHamiltonian.pathIntegral_of_isMIntegralCurve`) and the comparison
of the linearized Reeb return map with the return derivative of a transverse section
({name}`TauCeti.SmoothForm.IsStableHamiltonian.hasEigenvalue_returnDerivative_iff`) are stated in
that generality only.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, and E. Zehnder,
  _Compactness results in Symplectic Field Theory_, Geom. Topol. 7 (2003), 799–888, Section 2.3.
* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 2.3.
-/

public section

noncomputable section

open Function Manifold Module Polynomial Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

section HamiltonianFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1} {f : M → ℝ} {X : (x : M) → TangentSpace I x}

namespace IsContactHamiltonianVectorField

/-! ### Maximal flows -/

/-- *A contact Hamiltonian flow rescales the contact form.* For a contact form {lean}`α` and the
contact Hamiltonian vector field {name}`X` of a $`C^3` function {lean}`f`, wherever the maximal flow
$`\varphi` of {name}`X` through {lean}`x` is defined at time {lean}`t`, the time-{lean}`t` map pulls
{lean}`α` back at {lean}`x` to
$`\exp\left(\int_0^t (R_{\alpha} f)(\varphi_s(x))\, ds\right) \cdot \alpha(x)`. -/
theorem mpullback_flowOf_apply (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain X) :
    TauCeti.mpullback I I (flowOf X t) α.val x =
      Real.exp (∫ s in 0..t,
        mvfderiv I f (flowOf X s x) (α.reebVectorField (flowOf X s x))) • α.val x := by
  have hX2 : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX.contMDiff hα (by simp) (by norm_num [hf])
  have hRf : Continuous fun y ↦ mvfderiv I f y (α.reebVectorField y) :=
    (hα.contMDiff_mvfderiv_reebVectorField (n := 0) (by simp) (hf.of_le (by norm_num))).continuous
  exact mpullback_flowOf_apply_eq_exp_integral_smul (hX2.of_le one_le_two) hRf α.mdifferentiable
    (hX.mlieDerivForm_eq (hX2.mdifferentiable two_ne_zero)) hx

/-- *Contact Hamiltonian flows preserve the coorientation.* For a contact form {lean}`α` and the
contact Hamiltonian vector field {name}`X` of a $`C^3` function, wherever the maximal flow of
{name}`X` through {lean}`x` is defined at time {lean}`t`, the time-{lean}`t` map pulls {lean}`α`
back at {lean}`x` to a positive multiple of $`\alpha x`. -/
theorem exists_pos_mpullback_flowOf_apply_eq_smul (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain X) :
    ∃ c : ℝ, 0 < c ∧ TauCeti.mpullback I I (flowOf X t) α.val x = c • α.val x :=
  ⟨_, Real.exp_pos _, hX.mpullback_flowOf_apply hα hf hx⟩

/-- *Strictness along one trajectory.* For a contact form {lean}`α` and the contact Hamiltonian
vector field {name}`X` of a $`C^3` function {lean}`f`, the maximal flow $`\varphi` of {name}`X`
preserves {lean}`α` at {lean}`x`, $`(\varphi_t^* \alpha)_x = \alpha_x`, at every time $`t` at which
the flow through {lean}`x` is defined exactly when $`R_{\alpha} f` vanishes along the trajectory of
{lean}`x`. Equivalently, by {name}`IsContactHamiltonianVectorField.mpullback_flowOf_apply`, the
rescaling factor $`\exp\left(\int_0^t (R_{\alpha} f)(\varphi_s(x))\, ds\right)` is $`1` at all those
times. -/
theorem forall_mpullback_flowOf_apply_eq_self_iff (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) (x : M) :
    (∀ t, (t, x) ∈ flowDomain X → TauCeti.mpullback I I (flowOf X t) α.val x = α.val x) ↔
      ∀ t, (t, x) ∈ flowDomain X →
        mvfderiv I f (flowOf X t x) (α.reebVectorField (flowOf X t x)) = 0 := by
  have hX2 : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX.contMDiff hα (by simp) (by norm_num [hf])
  have hRf : Continuous fun y ↦ mvfderiv I f y (α.reebVectorField y) :=
    (hα.contMDiff_mvfderiv_reebVectorField (n := 0) (by simp) (hf.of_le (by norm_num))).continuous
  exact TauCeti.forall_mpullback_flowOf_apply_eq_self_iff_of_mlieDerivForm_eq_smul
    (hX2.of_le one_le_two) hRf α.mdifferentiable
    (hX.mlieDerivForm_eq (hX2.mdifferentiable two_ne_zero))
    (isContactForm_iff_forall_isContactFormAt.mp hα x).ne_zero

/-- *Strict contact Hamiltonian flows.* For a contact form {lean}`α` and the contact Hamiltonian
vector field {name}`X` of a $`C^3` function {lean}`f`, the maximal flow of {name}`X` preserves
{lean}`α` wherever it is defined exactly when {lean}`f` is invariant under the Reeb vector field:
$`R_{\alpha} f = 0`. -/
theorem mpullback_flowOf_apply_eq_self_iff (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f) :
    (∀ t x, (t, x) ∈ flowDomain X → TauCeti.mpullback I I (flowOf X t) α.val x = α.val x) ↔
      ∀ x, mvfderiv I f x (α.reebVectorField x) = 0 := by
  have hX1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX.contMDiff hα (by simp) (hf.of_le (by norm_num))
  simp_rw [forall_comm (α := ℝ) (β := M), hX.forall_mpullback_flowOf_apply_eq_self_iff hα hf]
  refine ⟨fun h x ↦ ?_, fun h x t _ ↦ h _⟩
  have h0 := h x 0 (mem_flowDomain_zero (hX1 x))
  rwa [flowOf_zero] at h0

/-! ### Complete flows -/

/-- *A contact Hamiltonian flow rescales the contact form.* For a contact form {lean}`α` and a
complete contact Hamiltonian vector field {name}`X` of a $`C^3` function {lean}`f`, the
time-{lean}`t` map of the flow $`\psi` of {name}`X` pulls {lean}`α` back at {lean}`x` to
$`\exp\left(\int_0^t (R_{\alpha} f)(\psi_s(x))\, ds\right) \cdot \alpha(x)`. -/
theorem mpullback_globalFlow_apply (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) 3 f)
    (hc : IsCompleteVectorField X) (t : ℝ) (x : M) :
    TauCeti.mpullback I I
        (globalFlow X (hX.contMDiff hα (n := 1) (by simp) (hf.of_le (by norm_num))) hc t) α.val x =
      Real.exp (∫ s in 0..t,
        mvfderiv I f (globalFlow X (hX.contMDiff hα (n := 1) (by simp) (hf.of_le (by norm_num)))
          hc s x) (α.reebVectorField (globalFlow X
            (hX.contMDiff hα (n := 1) (by simp) (hf.of_le (by norm_num))) hc s x))) • α.val x := by
  rw [← flowOf_eq_globalFlow]
  exact hX.mpullback_flowOf_apply hα hf (hc.mem_flowDomain t x)

/-- *Contact Hamiltonian flows are cooriented contactomorphisms.* For a contact form {lean}`α` and a
complete contact Hamiltonian vector field {name}`X` of a smooth function, each time-{lean}`t` map of
the flow of {name}`X` pulls {lean}`α` back to a positive multiple of {lean}`α`. -/
theorem preservesCoorientation_globalFlowDiffeomorph (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsCompleteVectorField X) (t : ℝ) :
    (globalFlowDiffeomorph hc le_top (hX.contMDiff hα le_rfl (by simpa using hf))
      t).PreservesCoorientation α α := by
  rw [Diffeomorph.preservesCoorientation_def]
  intro x
  rw [SmoothForm.coe_mpullback, coe_globalFlowDiffeomorph, ← flowOf_eq_globalFlow]
  exact hX.exists_pos_mpullback_flowOf_apply_eq_smul hα (hf.of_le (by simp))
    (hc.mem_flowDomain t x)

/-- *Strict contact Hamiltonian flows.* For a contact form {lean}`α` and a complete contact
Hamiltonian vector field {name}`X` of a smooth function {lean}`f`, every time-$`t` map of the flow
of {name}`X` preserves {lean}`α` exactly when {lean}`f` is invariant under the Reeb vector field:
$`R_{\alpha} f = 0`. -/
theorem isStrictContactomorphism_globalFlowDiffeomorph_iff (hα : α.IsContactForm)
    (hX : α.IsContactHamiltonianVectorField f X) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsCompleteVectorField X) :
    (∀ t, (globalFlowDiffeomorph hc le_top (hX.contMDiff hα le_rfl (by simpa using hf))
      t).IsStrictContactomorphism α α) ↔ ∀ x, mvfderiv I f x (α.reebVectorField x) = 0 := by
  rw [← hX.mpullback_flowOf_apply_eq_self_iff hα (hf.of_le (by simp))]
  refine forall_congr' fun t ↦ ?_
  rw [Diffeomorph.isStrictContactomorphism_def, Subtype.ext_iff, SmoothForm.coe_mpullback,
    coe_globalFlowDiffeomorph, ← flowOf_eq_globalFlow, funext_iff]
  simp [hc.mem_flowDomain]

end IsContactHamiltonianVectorField

/-- *The local Reeb flow is strict.* Wherever the maximal flow of the Reeb vector field of a contact
form {lean}`α` through {lean}`x` is defined at time {lean}`t`, the time-{lean}`t` map pulls
{lean}`α` back at {lean}`x` to $`\alpha x`. -/
theorem IsContactForm.mpullback_flowOf_reebVectorField_apply (hα : α.IsContactForm) {t : ℝ}
    {x : M} (hx : (t, x) ∈ flowDomain α.reebVectorField) :
    TauCeti.mpullback I I (flowOf α.reebVectorField t) α.val x = α.val x := by
  have h := hα.isStableHamiltonian.mpullback_flowOf_characteristicVectorField_apply
    (characteristicVectorField_mextDerivₗ α ▸ hx)
  rwa [characteristicVectorField_mextDerivₗ] at h

/-- *The Reeb flow is strict.* The flow of the Reeb vector field of a contact form, when it is
complete, consists of strict contactomorphisms. -/
theorem IsContactForm.isStrictContactomorphism_globalFlowDiffeomorph_reebVectorField
    (hα : α.IsContactForm) (hc : IsCompleteVectorField α.reebVectorField) (t : ℝ) :
    (globalFlowDiffeomorph hc le_top hα.contMDiff_reebVectorField t).IsStrictContactomorphism
      α α := by
  have hX : α.IsContactHamiltonianVectorField 1 α.reebVectorField := by
    rw [← hα.contactHamiltonianVectorField_one]
    exact hα.isContactHamiltonianVectorField_contactHamiltonianVectorField 1
  exact (hX.isStrictContactomorphism_globalFlowDiffeomorph_iff hα contMDiff_const hc).2
    (fun x ↦ by simp [Pi.one_def, mvfderiv_const]) t

/-- *Compactly supported contact Hamiltonians have complete flows.* For a contact form {lean}`α` and
a compactly supported $`C^2` function {lean}`f`, the contact Hamiltonian vector field $`X_f`
vanishes off the support of {lean}`f`, so it is complete. When {lean}`f` is moreover smooth, its
flow then consists of cooriented contactomorphisms
({name}`IsContactHamiltonianVectorField.preservesCoorientation_globalFlowDiffeomorph`), with no
compactness of {lean}`M`. -/
theorem IsContactForm.isCompleteVectorField_contactHamiltonianVectorField_of_hasCompactSupport
    (hα : α.IsContactForm) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hfc : HasCompactSupport f) :
    IsCompleteVectorField (α.contactHamiltonianVectorField f) := by
  refine isCompleteVectorField_of_isCompact_of_eq_zero_off
    (hα.contMDiff_contactHamiltonianVectorField (n := 1) (by simp) (hf.of_le (by norm_num)))
    hfc.isCompact fun x hx ↦ ?_
  exact ((notMem_tsupport_iff_eventuallyEq.1 hx).contactHamiltonianVectorField_eq α).trans
    (by simp)

end HamiltonianFlow

/-! ### Symplectic transport along the local Reeb flow -/

section ReebFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1}

/-- Wherever the local Reeb flow is defined, its differential preserves {lean}`α` pointwise. -/
@[simp]
theorem IsContactForm.apply_mfderiv_flowOf_reebVectorField (hα : α.IsContactForm) {t : ℝ}
    {x : M} (hx : (t, x) ∈ flowDomain α.reebVectorField) (v : TangentSpace I x) :
    α.val (flowOf α.reebVectorField t x) ![mfderiv I I (flowOf α.reebVectorField t) x v] =
      α.val x ![v] := by
  have h := hα.isStableHamiltonian.apply_mfderiv_flowOf_characteristicVectorField
    (characteristicVectorField_mextDerivₗ α ▸ hx) v
  rwa [characteristicVectorField_mextDerivₗ] at h

/-- The differential of the local Reeb flow preserves and reflects membership in $`\ker \alpha`. -/
theorem IsContactForm.mfderiv_flowOf_reebVectorField_mem_kerDistribution_iff
    (hα : α.IsContactForm) {t : ℝ} {x : M} (hx : (t, x) ∈ flowDomain α.reebVectorField)
    (v : TangentSpace I x) :
    mfderiv I I (flowOf α.reebVectorField t) x v ∈
      α.kerDistribution (flowOf α.reebVectorField t x) ↔ v ∈ α.kerDistribution x := by
  have h := hα.isStableHamiltonian.mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff
    (characteristicVectorField_mextDerivₗ α ▸ hx) v
  rwa [characteristicVectorField_mextDerivₗ] at h

/-- Wherever the local Reeb flow is defined, its differential preserves $`d\alpha` pointwise. -/
@[simp]
theorem IsContactForm.mextDeriv_mfderiv_flowOf_reebVectorField (hα : α.IsContactForm) {t : ℝ}
    {x : M} (hx : (t, x) ∈ flowDomain α.reebVectorField) (v w : TangentSpace I x) :
    mextDeriv α.val (flowOf α.reebVectorField t x)
      ![mfderiv I I (flowOf α.reebVectorField t) x v,
        mfderiv I I (flowOf α.reebVectorField t) x w] = mextDeriv α.val x ![v, w] := by
  have h := hα.isStableHamiltonian.apply_mfderiv_flowOf_characteristicVectorField_twoForm
    (characteristicVectorField_mextDerivₗ α ▸ hx) v w
  rwa [characteristicVectorField_mextDerivₗ, mextDerivₗ_apply] at h

/-- The differential of the local Reeb flow at {lean}`p`, restricted to the contact hyperplane from
$`\xi_p` to $`\xi_q` when {lean}`flowOf α.reebVectorField t p = q`. It is the transport
{name}`TauCeti.SmoothForm.IsStableHamiltonian.kerFlowLinearMap` of the stable Hamiltonian structure
$`(\alpha, d\alpha)`. -/
def IsContactForm.kerFlowLinearMap (hα : α.IsContactForm) {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField t p = q) :
    α.kerDistribution p →ₗ[ℝ] α.kerDistribution q :=
  hα.isStableHamiltonian.kerFlowLinearMap (characteristicVectorField_mextDerivₗ α ▸ ht)
    (characteristicVectorField_mextDerivₗ α ▸ hq)

/-- Evaluating {name (full := TauCeti.SmoothForm.IsContactForm.kerFlowLinearMap)}`kerFlowLinearMap`
agrees with {name}`mfderiv` of the local Reeb flow. -/
@[simp]
theorem IsContactForm.coe_kerFlowLinearMap_apply (hα : α.IsContactForm) {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField t p = q)
    (v : α.kerDistribution p) :
    (hα.kerFlowLinearMap ht hq v : TangentSpace I q) =
      mfderiv I I (flowOf α.reebVectorField t) p v := by
  rw [IsContactForm.kerFlowLinearMap, IsStableHamiltonian.coe_kerFlowLinearMap_apply,
    characteristicVectorField_mextDerivₗ]

/-- At time $`0`,
{name (full := TauCeti.SmoothForm.IsContactForm.kerFlowLinearMap)}`kerFlowLinearMap` is the identity
of $`\xi_p`. -/
@[simp]
theorem IsContactForm.kerFlowLinearMap_zero (hα : α.IsContactForm) {p : M}
    (h0 : ((0 : ℝ), p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField 0 p = p) :
    hα.kerFlowLinearMap h0 hp = LinearMap.id :=
  hα.isStableHamiltonian.kerFlowLinearMap_zero _ _

/-- Composition law for
{name (full := TauCeti.SmoothForm.IsContactForm.kerFlowLinearMap)}`kerFlowLinearMap` along the local
Reeb flow. -/
theorem IsContactForm.kerFlowLinearMap_comp (hα : α.IsContactForm) {s t : ℝ} {p q r : M}
    (hs : (s, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField s p = q)
    (ht : (t, q) ∈ flowDomain α.reebVectorField) (hr : flowOf α.reebVectorField t q = r)
    (hst : (s + t, p) ∈ flowDomain α.reebVectorField)
    (hsr : flowOf α.reebVectorField (s + t) p = r) :
    (hα.kerFlowLinearMap ht hr).comp (hα.kerFlowLinearMap hs hq) =
      hα.kerFlowLinearMap hst hsr :=
  hα.isStableHamiltonian.kerFlowLinearMap_comp _ _ _ _ _ _

/-- The linear equivalence $`\xi_p \simeq \xi_q` over $`\mathbb{R}` induced by the differential of
the local Reeb flow when {lean}`flowOf α.reebVectorField t p = q`. Its inverse is transport along
time $`-t`. It is {name}`TauCeti.SmoothForm.IsStableHamiltonian.kerFlowEquiv` for the stable
Hamiltonian structure $`(\alpha, d\alpha)`. -/
def IsContactForm.kerFlowEquiv (hα : α.IsContactForm) {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField t p = q) :
    α.kerDistribution p ≃ₗ[ℝ] α.kerDistribution q :=
  hα.isStableHamiltonian.kerFlowEquiv (characteristicVectorField_mextDerivₗ α ▸ ht)
    (characteristicVectorField_mextDerivₗ α ▸ hq)

@[simp]
theorem IsContactForm.toLinearMap_kerFlowEquiv (hα : α.IsContactForm) {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField t p = q) :
    (hα.kerFlowEquiv ht hq).toLinearMap = hα.kerFlowLinearMap ht hq :=
  hα.isStableHamiltonian.toLinearMap_kerFlowEquiv _ _

@[simp]
theorem IsContactForm.coe_kerFlowEquiv_apply (hα : α.IsContactForm) {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField t p = q)
    (v : α.kerDistribution p) :
    (hα.kerFlowEquiv ht hq v : TangentSpace I q) =
      mfderiv I I (flowOf α.reebVectorField t) p v := by
  rw [IsContactForm.kerFlowEquiv, IsStableHamiltonian.coe_kerFlowEquiv_apply,
    characteristicVectorField_mextDerivₗ]

@[simp]
theorem IsContactForm.coe_kerFlowEquiv_symm_apply (hα : α.IsContactForm) {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField t p = q)
    (u : α.kerDistribution q) :
    ((hα.kerFlowEquiv ht hq).symm u : TangentSpace I p) =
      mfderiv I I (flowOf α.reebVectorField (-t)) q u := by
  rw [IsContactForm.kerFlowEquiv, IsStableHamiltonian.coe_kerFlowEquiv_symm_apply,
    characteristicVectorField_mextDerivₗ]

/-- *The local Reeb flow acts on the contact distribution by linear symplectomorphisms.* -/
theorem IsContactForm.isSymplectomorphism_kerFlowEquiv (hα : α.IsContactForm) {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField t p = q) :
    SymplecticForm.IsSymplectomorphism (kerSymplecticForm (hα.isStableHamiltonian.isContact p))
      (kerSymplecticForm (hα.isStableHamiltonian.isContact q)) (hα.kerFlowEquiv ht hq) :=
  hα.isStableHamiltonian.isSymplectomorphism_kerFlowEquiv _ _

/-! ### The linearized Reeb return map, monodromy and Poincaré sections -/

/-- *The linearized Reeb return map* at a point {lean}`p` returning to itself at time {lean}`T`
under the Reeb flow: the restriction of $`d(\operatorname{flowOf}(R_{\alpha}, T))_p` to $`\xi_p`. It
is the linearized return map {name}`TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturn` of the
stable Hamiltonian structure $`(\alpha, d\alpha)`. -/
def IsContactForm.linearizedReebReturn (hα : α.IsContactForm) {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain α.reebVectorField) (hp : flowOf α.reebVectorField T p = p) :
    Module.End ℝ (α.kerDistribution p) :=
  hα.isStableHamiltonian.linearizedReturn (characteristicVectorField_mextDerivₗ α ▸ hT)
    (characteristicVectorField_mextDerivₗ α ▸ hp)

/-- The linearized Reeb return map packaged as a linear equivalence of $`\xi_p`. -/
def IsContactForm.linearizedReebReturnEquiv (hα : α.IsContactForm) {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain α.reebVectorField) (hp : flowOf α.reebVectorField T p = p) :
    α.kerDistribution p ≃ₗ[ℝ] α.kerDistribution p :=
  hα.isStableHamiltonian.linearizedReturnEquiv (characteristicVectorField_mextDerivₗ α ▸ hT)
    (characteristicVectorField_mextDerivₗ α ▸ hp)

@[simp]
theorem IsContactForm.toLinearMap_linearizedReebReturnEquiv (hα : α.IsContactForm) {T : ℝ}
    {p : M} (hT : (T, p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField T p = p) :
    (hα.linearizedReebReturnEquiv hT hp).toLinearMap = hα.linearizedReebReturn hT hp :=
  hα.isStableHamiltonian.toLinearMap_linearizedReturnEquiv _ _

@[simp]
theorem IsContactForm.coe_linearizedReebReturn_apply (hα : α.IsContactForm) {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain α.reebVectorField) (hp : flowOf α.reebVectorField T p = p)
    (v : α.kerDistribution p) :
    (hα.linearizedReebReturn hT hp v : TangentSpace I p) =
      mfderiv I I (flowOf α.reebVectorField T) p v := by
  rw [IsContactForm.linearizedReebReturn, IsStableHamiltonian.coe_linearizedReturn_apply,
    characteristicVectorField_mextDerivₗ]

/-- Equal return times define the same linearized Reeb return map. -/
theorem IsContactForm.linearizedReebReturn_congr_time (hα : α.IsContactForm) {T₁ T₂ : ℝ}
    {p : M} (hT₁ : (T₁, p) ∈ flowDomain α.reebVectorField)
    (hp₁ : flowOf α.reebVectorField T₁ p = p)
    (hT₂ : (T₂, p) ∈ flowDomain α.reebVectorField)
    (hp₂ : flowOf α.reebVectorField T₂ p = p) (hT : T₁ = T₂) :
    hα.linearizedReebReturn hT₁ hp₁ = hα.linearizedReebReturn hT₂ hp₂ :=
  hα.isStableHamiltonian.linearizedReturn_congr_time _ _ _ _ hT

/-- At return time $`0`, the linearized Reeb return map is $`1`. -/
@[simp]
theorem IsContactForm.linearizedReebReturn_zero (hα : α.IsContactForm) {p : M}
    (h0 : ((0 : ℝ), p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField 0 p = p) :
    hα.linearizedReebReturn h0 hp = 1 :=
  hα.isStableHamiltonian.linearizedReturn_zero _ _

/-- *The linearized Reeb return map is a linear symplectomorphism of $`(\xi_p, d\alpha_p)`.* -/
theorem IsContactForm.isSymplectomorphism_linearizedReebReturnEquiv (hα : α.IsContactForm)
    {T : ℝ} {p : M} (hT : (T, p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField T p = p) :
    SymplecticForm.IsSymplectomorphism (kerSymplecticForm (hα.isStableHamiltonian.isContact p))
      (kerSymplecticForm (hα.isStableHamiltonian.isContact p))
      (hα.linearizedReebReturnEquiv hT hp) :=
  hα.isStableHamiltonian.isSymplectomorphism_linearizedReturnEquiv _ _

/-- *Iterate formula for the linearized Reeb return map.* At an iterate return time $`k \cdot T`,
the linearized Reeb return map is the {lean}`k`-th power of the one at time {lean}`T`. -/
theorem IsContactForm.linearizedReebReturn_natCast_mul (hα : α.IsContactForm) {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain α.reebVectorField) (hp : flowOf α.reebVectorField T p = p)
    (k : ℕ) (hkT : ((k : ℝ) * T, p) ∈ flowDomain α.reebVectorField)
    (hkp : flowOf α.reebVectorField ((k : ℝ) * T) p = p) :
    hα.linearizedReebReturn hkT hkp = hα.linearizedReebReturn hT hp ^ k :=
  hα.isStableHamiltonian.linearizedReturn_natCast_mul _ _ k _ _

/-- *Base-point conjugacy along a Reeb orbit.* Flowing {lean}`p` to {lean}`q` at time {lean}`s`
conjugates the linearized Reeb return map at {lean}`p` to that at {lean}`q` via
{name (full := TauCeti.SmoothForm.IsContactForm.kerFlowEquiv)}`kerFlowEquiv`. -/
theorem IsContactForm.conj_kerFlowEquiv_linearizedReebReturn (hα : α.IsContactForm) {s T : ℝ}
    {p q : M} (hs : (s, p) ∈ flowDomain α.reebVectorField)
    (hq : flowOf α.reebVectorField s p = q) (hT : (T, p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField T p = p) (hTq : (T, q) ∈ flowDomain α.reebVectorField)
    (hq' : flowOf α.reebVectorField T q = q) :
    (hα.kerFlowEquiv hs hq).conj (hα.linearizedReebReturn hT hp) =
      hα.linearizedReebReturn hTq hq' :=
  hα.isStableHamiltonian.conj_kerFlowEquiv_linearizedReturn _ _ _ _ _ _

/-- The characteristic polynomial of the linearized Reeb return map is invariant along the
orbit. -/
theorem IsContactForm.charpoly_linearizedReebReturn_eq_of_flowOf (hα : α.IsContactForm)
    {s T : ℝ} {p q : M} (hs : (s, p) ∈ flowDomain α.reebVectorField)
    (hq : flowOf α.reebVectorField s p = q) (hT : (T, p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField T p = p) (hTq : (T, q) ∈ flowDomain α.reebVectorField)
    (hq' : flowOf α.reebVectorField T q = q) :
    (hα.linearizedReebReturn hT hp).charpoly = (hα.linearizedReebReturn hTq hq').charpoly :=
  hα.isStableHamiltonian.charpoly_linearizedReturn_eq_of_flowOf
    (characteristicVectorField_mextDerivₗ α ▸ hs) (characteristicVectorField_mextDerivₗ α ▸ hq)
    _ _ _ _

/-- Moving the base point along a closed Reeb orbit preserves the eigenvalues of the linearized
Reeb return map on $`\xi`. -/
theorem IsContactForm.hasEigenvalue_linearizedReebReturn_iff_of_flowOf (hα : α.IsContactForm)
    {s T : ℝ} {p q : M} (hs : (s, p) ∈ flowDomain α.reebVectorField)
    (hq : flowOf α.reebVectorField s p = q) (hT : (T, p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField T p = p) (hTq : (T, q) ∈ flowDomain α.reebVectorField)
    (hq' : flowOf α.reebVectorField T q = q) (μ : ℝ) :
    (hα.linearizedReebReturn hT hp).HasEigenvalue μ ↔
      (hα.linearizedReebReturn hTq hq').HasEigenvalue μ :=
  hα.isStableHamiltonian.hasEigenvalue_linearizedReturn_iff_of_flowOf
    (characteristicVectorField_mextDerivₗ α ▸ hs) (characteristicVectorField_mextDerivₗ α ▸ hq)
    _ _ _ _ μ

/-- The linearized Reeb return map of a sum of return times is the composite of the return maps. -/
theorem IsContactForm.linearizedReebReturn_add (hα : α.IsContactForm) {T₁ T₂ : ℝ} {p : M}
    (hT₁ : (T₁, p) ∈ flowDomain α.reebVectorField) (hp₁ : flowOf α.reebVectorField T₁ p = p)
    (hT₂ : (T₂, p) ∈ flowDomain α.reebVectorField) (hp₂ : flowOf α.reebVectorField T₂ p = p)
    (hT₁₂ : (T₁ + T₂, p) ∈ flowDomain α.reebVectorField)
    (hp₁₂ : flowOf α.reebVectorField (T₁ + T₂) p = p) :
    hα.linearizedReebReturn hT₁₂ hp₁₂ =
      hα.linearizedReebReturn hT₂ hp₂ * hα.linearizedReebReturn hT₁ hp₁ :=
  hα.isStableHamiltonian.linearizedReturn_add _ _ _ _ _ _

/-- *Monodromy splitting of a closed Reeb orbit.* Because
$`T_p M = \xi_p \oplus \mathbb{R} R_{\alpha}(p)` is preserved by $`d\Phi_T(p)` with
$`d\Phi_T(p)(R_{\alpha}(p)) = R_{\alpha}(p)`, the characteristic polynomial of the full monodromy
$`d\Phi_T(p)` is $`(X - 1)` times that of the linearized Reeb return map on $`\xi_p`. -/
theorem IsContactForm.charpoly_mfderiv_flowOf_reebVectorField (hα : α.IsContactForm) {T : ℝ}
    {p : M} (hT : (T, p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField T p = p) :
    (mfderiv I I (flowOf α.reebVectorField T) p).toLinearMap.charpoly =
      (X - 1) * (hα.linearizedReebReturn hT hp).charpoly := by
  rw [← characteristicVectorField_mextDerivₗ] at hT hp ⊢
  exact hα.isStableHamiltonian.charpoly_mfderiv_flowOf_characteristicVectorField hT hp

/-- *Degeneracy of identity return in dimension at least $`3`.* If {lean}`2 ≤ finrank ℝ E` (so the
contact manifold has odd dimension $`2 n + 1 \ge 3` and $`\dim \xi_p \ge 1`) and
$`d\Phi_T(p) = \operatorname{id}`, then $`1` is an eigenvalue of the linearized Reeb return map. -/
theorem IsContactForm.hasEigenvalue_one_linearizedReebReturn_of_mfderiv_eq_id
    (hα : α.IsContactForm) {T : ℝ} {p : M} (hT : (T, p) ∈ flowDomain α.reebVectorField)
    (hp : flowOf α.reebVectorField T p = p) (hdim : 2 ≤ finrank ℝ E)
    (hid : mfderiv I I (flowOf α.reebVectorField T) p =
      ContinuousLinearMap.id ℝ (TangentSpace I p)) :
    (hα.linearizedReebReturn hT hp).HasEigenvalue 1 := by
  have hker : 0 < finrank ℝ (α.kerDistribution p) := by
    have := hα.finrank_kerDistribution_add_one p
    omega
  have : Nontrivial (α.kerDistribution p) := Module.nontrivial_of_finrank_pos hker
  obtain ⟨v, hv0⟩ := exists_ne (0 : α.kerDistribution p)
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hv0⟩
  apply Subtype.ext
  rw [SetLike.val_smul, one_smul, hα.coe_linearizedReebReturn_apply]
  exact DFunLike.congr_fun hid v.val

/-! ### Complete Reeb flows -/

/-- The global Reeb flow of a contact form whose Reeb vector field is complete: the characteristic
flow {name}`IsStableHamiltonian.characteristicFlow` of the stable Hamiltonian structure
$`(\alpha, d\alpha)`. It is reducible, so that the closed orbits of the Reeb flow are literally
those of the characteristic flow and the closed-orbit API of
{module -checked}`TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Basic` applies to them. -/
@[expose, reducible] def IsContactForm.reebFlow (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField) : Flow ℝ M :=
  hα.isStableHamiltonian.characteristicFlow (characteristicVectorField_mextDerivₗ α ▸ hc)

/-- The Reeb flow is the maximal flow of the Reeb vector field. It is not a simp lemma, since
{name}`IsContactForm.reebFlow` is reducible and simp proves it from
{name}`IsStableHamiltonian.characteristicFlow_apply`. -/
theorem IsContactForm.reebFlow_apply (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField) (t : ℝ) (x : M) :
    hα.reebFlow hc t x = flowOf α.reebVectorField t x := by
  rw [reebFlow, IsStableHamiltonian.characteristicFlow_apply, characteristicVectorField_mextDerivₗ]

/-- The Reeb flow has no rest points, since the Reeb vector field vanishes nowhere. -/
theorem IsContactForm.exists_reebFlow_ne (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField) (x : M) :
    ∃ t, hα.reebFlow hc t x ≠ x :=
  hα.isStableHamiltonian.exists_characteristicFlow_ne _ x

/-- Every orbit of {name (full := TauCeti.SmoothForm.IsContactForm.reebFlow)}`reebFlow` is an
integral curve of {lean}`α.reebVectorField`. -/
theorem IsContactForm.isMIntegralCurve_reebFlow (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField) (x : M) :
    IsMIntegralCurve (fun t ↦ hα.reebFlow hc t x) α.reebVectorField :=
  characteristicVectorField_mextDerivₗ α ▸
    hα.isStableHamiltonian.isMIntegralCurve_characteristicFlow _ x

/-- On a compact boundaryless manifold, the Reeb vector field of any contact form is complete. -/
theorem IsContactForm.isCompleteVectorField_reebVectorField [CompactSpace M]
    (hα : α.IsContactForm) : IsCompleteVectorField α.reebVectorField :=
  characteristicVectorField_mextDerivₗ α ▸
    hα.isStableHamiltonian.isCompleteVectorField_characteristicVectorField

namespace IsContactForm

section Complete

variable (hα : α.IsContactForm) (hc : IsCompleteVectorField α.reebVectorField)

/-- Unfolds {name}`IsContactForm.reebFlow` as {name}`TauCeti.globalFlow` of
{lean}`α.reebVectorField`. -/
theorem reebFlow_def :
    hα.reebFlow hc =
      globalFlow α.reebVectorField (hα.contMDiff_reebVectorField.of_le (by simp)) hc := by
  rw [reebFlow, IsStableHamiltonian.characteristicFlow_def]
  congr 1
  exact characteristicVectorField_mextDerivₗ α

/-- The Reeb flow equals the time-{lean}`t` global flow diffeomorphism at every point. -/
theorem reebFlow_eq_globalFlowDiffeomorph (t : ℝ) (x : M) :
    hα.reebFlow hc t x =
      globalFlowDiffeomorph hc le_top hα.contMDiff_reebVectorField t x := by
  rw [hα.reebFlow_def hc]
  exact (globalFlowDiffeomorph_apply hc le_top hα.contMDiff_reebVectorField t x).symm

/-- As a function, the time-{lean}`t` map of {name}`reebFlow` agrees with
{name}`globalFlowDiffeomorph`. -/
theorem reebFlow_eq_coe_globalFlowDiffeomorph (t : ℝ) :
    hα.reebFlow hc t = ⇑(globalFlowDiffeomorph hc le_top hα.contMDiff_reebVectorField t) :=
  funext (hα.reebFlow_eq_globalFlowDiffeomorph hc t)

/-- Every integral curve of the Reeb vector field is an orbit of the Reeb flow. -/
theorem reebFlow_eq_of_isMIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ α.reebVectorField) (t : ℝ) :
    hα.reebFlow hc t (γ 0) = γ t :=
  hα.isStableHamiltonian.characteristicFlow_eq_of_isMIntegralCurve _
    ((characteristicVectorField_mextDerivₗ α).symm ▸ hγ) t

/-- The Reeb flow is jointly smooth in time and space. -/
theorem contMDiff_reebFlow_uncurry :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry (hα.reebFlow hc)) :=
  hα.isStableHamiltonian.contMDiff_characteristicFlow_uncurry _

/-- The time-{lean}`t` map of the Reeb flow is smooth. -/
theorem contMDiff_reebFlow_apply (t : ℝ) :
    ContMDiff I I ∞ (hα.reebFlow hc t) :=
  hα.isStableHamiltonian.contMDiff_characteristicFlow_apply _ t

/-- Each time-{lean}`t` map of the Reeb flow pulls {lean}`α` back to {lean}`α`. -/
theorem mpullback_reebFlow_apply (t : ℝ) (x : M) :
    TauCeti.mpullback I I (hα.reebFlow hc t) α.val x = α.val x := by
  rw [show hα.reebFlow hc t = flowOf α.reebVectorField t from funext (hα.reebFlow_apply hc t)]
  exact hα.mpullback_flowOf_reebVectorField_apply (hc.mem_flowDomain t x)

/-- The differential of the Reeb flow preserves the Reeb vector field. -/
theorem mfderiv_reebFlow_apply_self (t : ℝ) (x : M) :
    mfderiv I I (hα.reebFlow hc t) x (α.reebVectorField x) =
      α.reebVectorField (hα.reebFlow hc t x) :=
  characteristicVectorField_mextDerivₗ α ▸
    hα.isStableHamiltonian.mfderiv_characteristicFlow_apply_self _ t x

/-- The differential of the Reeb flow maps the contact distribution $`\xi = \ker \alpha` to itself.
-/
theorem mfderiv_reebFlow_mem_kerDistribution (t : ℝ) {x : M} {v : TangentSpace I x}
    (hv : v ∈ α.kerDistribution x) :
    mfderiv I I (hα.reebFlow hc t) x v ∈ α.kerDistribution (hα.reebFlow hc t x) := by
  rw [show hα.reebFlow hc t = flowOf α.reebVectorField t from funext (hα.reebFlow_apply hc t)]
  exact (hα.mfderiv_flowOf_reebVectorField_mem_kerDistribution_iff
    (hc.mem_flowDomain t x) v).2 hv

/-- The Reeb flow preserves the exterior derivative $`d\alpha` on tangent vectors. -/
theorem mextDeriv_mfderiv_reebFlow (t : ℝ) (x : M) (v w : TangentSpace I x) :
    mextDeriv α.val (hα.reebFlow hc t x)
        ![mfderiv I I (hα.reebFlow hc t) x v, mfderiv I I (hα.reebFlow hc t) x w] =
      mextDeriv α.val x ![v, w] := by
  rw [show hα.reebFlow hc t = flowOf α.reebVectorField t from funext (hα.reebFlow_apply hc t)]
  exact hα.mextDeriv_mfderiv_flowOf_reebVectorField (hc.mem_flowDomain t x) v w

end Complete

end IsContactForm

end ReebFlow

end TauCeti.SmoothForm
