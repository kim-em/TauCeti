/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Manifold.Foliation.Flow
public import TauCeti.Geometry.Manifold.TwoForm.Kernel
public import TauCeti.Geometry.Symplectic.LinearReduction
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernel fields of a closed two-form and their flows

Let $`\sigma` be a smooth two-form on a real manifold $`M`. A vector field $`V` is a _kernel field_
of $`\sigma` when $`V(x)` lies in the kernel $`\ker \sigma_x` of $`\sigma_x` at every point, that
is, when its contraction $`\iota_V \sigma` vanishes
({forward}`TauCeti.SmoothForm.interior_eq_zero_iff_forall_mem_ker`). When $`\sigma` is closed,
Cartan's formula $`L_V \sigma = \iota_V d\sigma + d(\iota_V \sigma)` shows that $`\sigma` is
invariant along every differentiable kernel field
({forward}`TauCeti.SmoothForm.mlieDerivForm_eq_zero_of_mem_ker`): this is the infinitesimal form of
the invariance of $`\sigma` along the leaves of its characteristic foliation.

Integrating this along the maximal local flow $`\varphi` of a $`C^1` kernel field
({name}`TauCeti.flowOf`), on a finite-dimensional boundaryless manifold, gives, wherever
$`\varphi_t x` is defined:

* $`\varphi_t` preserves $`\sigma` at $`x`: $`(\varphi_t^* \sigma)_x = \sigma_x`
  ({forward}`TauCeti.SmoothForm.mpullback_flowOf_apply_of_mem_ker`), that is
  $`\sigma(d\varphi_t v, d\varphi_t w) = \sigma(v, w)`
  ({forward}`TauCeti.SmoothForm.bilinFormAt_mfderiv_flowOf`). For a complete kernel field,
  $`\psi_t^* \sigma = \sigma` at every time
  ({forward}`TauCeti.SmoothForm.mpullback_globalFlow_of_mem_ker`).
* $`d\varphi_t` carries the kernel of $`\sigma` at $`x` onto the kernel at $`\varphi_t x`
  ({forward}`TauCeti.SmoothForm.map_mfderiv_flowOf_ker`), since $`d\varphi_t` is invertible
  ({name}`TauCeti.bijective_mfderiv_flowOf`).
* $`\varphi_t x` lies on the leaf through $`x` of the characteristic foliation of $`\sigma` when the
  kernels have constant dimension
  ({forward}`TauCeti.SmoothForm.flowOf_mem_leaf_characteristicFoliation`).
* $`d\varphi_t` therefore induces a linear isomorphism of the _reduced tangent spaces_
  $`T_x M / \ker \sigma_x \simeq T_{\varphi_t x} M / \ker \sigma_{\varphi_t x}`
  ({forward}`TauCeti.SmoothForm.quotKerFlowEquiv`), which is a linear symplectomorphism for the
  symplectic forms induced by $`\sigma` on these quotients
  ({name}`LinearMap.BilinForm.IsAlt.symplecticFormQuotKer`;
  {forward}`TauCeti.SmoothForm.isSymplectomorphism_quotKerFlowEquiv`).

The kernel and reduced-space statements are the instances for $`d\varphi_t` of the linear algebra of
a linear equivalence preserving bilinear forms ({name}`LinearMap.BilinMap.map_ker_eq_ker`,
{name}`LinearMap.BilinMap.quotKerCongr`,
{name}`LinearMap.BilinForm.IsAlt.isSymplectomorphism_quotKerCongr`).

So moving along a characteristic leaf by the flow of a kernel field identifies the quotient tangent
spaces $`T M / \ker \sigma` symplectically. For the pullback of a symplectic form to a coisotropic
submanifold, these quotients are the tangent spaces of the coisotropic reduction.

## References

* M. J. Gotay, _On coisotropic imbeddings of presymplectic manifolds_, Proceedings of the
  American Mathematical Society 84 (1982), 111–114 (the characteristic foliation of a
  presymplectic form).
* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer GTM 218 (2013), Theorem 14.35
  (Cartan's formula).
-/

public section

open Module
open scoped ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {σ : SmoothForm I M ℝ 2} {V : (x : M) → TangentSpace I x}

/-! ### Kernel fields and the Lie derivative -/

/-- The contraction $`\iota_V \sigma` of a two-form with a vector field vanishes exactly when
{lean}`V` is a kernel field of {lean}`σ`: $`V(x)` lies in the kernel of $`\sigma_x` at every point.
-/
theorem interior_eq_zero_iff_forall_mem_ker :
    RoughForm.interior V σ.val = 0 ↔ ∀ x, V x ∈ LinearMap.ker (σ.bilinFormAt x) :=
  RoughForm.interior_eq_zero_iff.trans <| forall_congr' fun _ ↦ mem_ker_bilinFormAt_iff.symm

/-- The exterior derivative of the contraction $`\iota_V \sigma` vanishes for a kernel field
{lean}`V` of {lean}`σ`, since the contraction itself vanishes. -/
theorem mextDeriv_interior_eq_zero_of_mem_ker
    (hVσ : ∀ x, V x ∈ LinearMap.ker (σ.bilinFormAt x)) :
    mextDeriv (RoughForm.interior V σ.val) = 0 := by
  rw [interior_eq_zero_iff_forall_mem_ker.mpr hVσ, mextDeriv_zero]

/-- *A closed two-form is invariant along its kernel fields.* For a closed two-form {lean}`σ` and a
differentiable vector field {lean}`V` with $`V x \in \ker \sigma_x` at every point,
$`L_V \sigma = 0`: by Cartan's formula $`L_V \sigma = \iota_V d\sigma + d(\iota_V \sigma)`, and both
terms vanish. -/
theorem mlieDerivForm_eq_zero_of_mem_ker (hσ : σ.IsClosed)
    (hV : MDifferentiable I I.tangent (fun y ↦ (V y : TangentBundle I M)))
    (hVσ : ∀ x, V x ∈ LinearMap.ker (σ.bilinFormAt x)) :
    mlieDerivForm V σ.val = 0 := by
  rw [mlieDerivForm_eq_mextDeriv_interior hV hσ, mextDeriv_interior_eq_zero_of_mem_ker hVσ]

/-! ### Flows of kernel fields -/

section Flow

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 2 M]
  (hσ : σ.IsClosed) (hV : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
  (hVσ : ∀ x, V x ∈ LinearMap.ker (σ.bilinFormAt x)) {t : ℝ} {x : M}
include hσ hV hVσ

/-- *Local flows of kernel fields preserve a closed two-form.* If {lean}`V` is a $`C^1` kernel field
of a closed two-form {lean}`σ`, the time-{lean}`t` map of its maximal flow $`\varphi` satisfies
$`(\varphi_t^* \sigma)_x = \sigma_x` wherever $`\varphi_t x` is defined. The field need not be
complete. -/
theorem mpullback_flowOf_apply_of_mem_ker (ht : (t, x) ∈ flowDomain V) :
    TauCeti.mpullback I I (flowOf V t) σ.val x = σ.val x :=
  mpullback_flowOf_apply_of_mextDeriv_interior_eq_zero hV hσ
    (mextDeriv_interior_eq_zero_of_mem_ker hVσ) ht

/-- The local flow $`\varphi` of a $`C^1` kernel field of a closed two-form {lean}`σ` preserves
{lean}`σ` on tangent vectors: $`\sigma(d\varphi_t v, d\varphi_t w) = \sigma(v, w)` wherever
$`\varphi_t x` is defined. -/
theorem bilinFormAt_mfderiv_flowOf (ht : (t, x) ∈ flowDomain V) (v w : TangentSpace I x) :
    σ.bilinFormAt (flowOf V t x) (mfderiv I I (flowOf V t) x v) (mfderiv I I (flowOf V t) x w) =
      σ.bilinFormAt x v w := by
  have h := congr($(mpullback_flowOf_apply_of_mem_ker hσ hV hVσ ht) ![v, w])
  rw [mpullback_apply_pair] at h
  simpa only [bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using h

/-- The differential of the local flow $`\varphi` of a $`C^1` kernel field of a closed two-form
{lean}`σ` maps a tangent vector at {lean}`x` into the kernel of {lean}`σ` at $`\varphi_t x` exactly
when the vector lies in the kernel of {lean}`σ` at {lean}`x`. -/
theorem mfderiv_flowOf_mem_ker_iff (ht : (t, x) ∈ flowDomain V) {v : TangentSpace I x} :
    mfderiv I I (flowOf V t) x v ∈ LinearMap.ker (σ.bilinFormAt (flowOf V t x)) ↔
      v ∈ LinearMap.ker (σ.bilinFormAt x) :=
  LinearMap.BilinMap.apply_mem_ker_iff
    (LinearEquiv.ofBijective (mfderiv I I (flowOf V t) x).toLinearMap
      (bijective_mfderiv_flowOf hV ht))
    (bilinFormAt_mfderiv_flowOf hσ hV hVσ ht)

/-- *Local flows of kernel fields preserve the kernels.* The differential of the local flow
$`\varphi` of a $`C^1` kernel field of a closed two-form {lean}`σ` carries $`\ker \sigma_x` onto
$`\ker \sigma_{\varphi_t x}`, wherever $`\varphi_t x` is defined. -/
theorem map_mfderiv_flowOf_ker (ht : (t, x) ∈ flowDomain V) :
    (LinearMap.ker (σ.bilinFormAt x)).map (mfderiv I I (flowOf V t) x).toLinearMap =
      LinearMap.ker (σ.bilinFormAt (flowOf V t x)) :=
  LinearMap.BilinMap.map_ker_eq_ker
    (LinearEquiv.ofBijective (mfderiv I I (flowOf V t) x).toLinearMap
      (bijective_mfderiv_flowOf hV ht))
    (bilinFormAt_mfderiv_flowOf hσ hV hVσ ht)

/-- The differential of the local flow $`\varphi` of a $`C^1` kernel field of a closed two-form
{lean}`σ`, descended to the *reduced tangent spaces*: the linear isomorphism
$`T_x M / \ker \sigma_x \simeq T_{\varphi_t x} M / \ker \sigma_{\varphi_t x}`,
$`[v] \mapsto [d\varphi_t v]`, defined wherever $`\varphi_t x` is defined. It is the instance of
{name}`LinearMap.BilinMap.quotKerCongr` for $`d\varphi_t`. -/
noncomputable def quotKerFlowEquiv (ht : (t, x) ∈ flowDomain V) :
    (TangentSpace I x ⧸ LinearMap.ker (σ.bilinFormAt x)) ≃ₗ[ℝ]
      TangentSpace I (flowOf V t x) ⧸ LinearMap.ker (σ.bilinFormAt (flowOf V t x)) :=
  LinearMap.BilinMap.quotKerCongr _ _
    (LinearEquiv.ofBijective (mfderiv I I (flowOf V t) x).toLinearMap
      (bijective_mfderiv_flowOf hV ht))
    (bilinFormAt_mfderiv_flowOf hσ hV hVσ ht)

/-- {name}`quotKerFlowEquiv` sends the class of {lean}`v` to the class of $`d\varphi_t v`. -/
@[simp]
theorem quotKerFlowEquiv_mk (ht : (t, x) ∈ flowDomain V) (v : TangentSpace I x) :
    quotKerFlowEquiv hσ hV hVσ ht (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mfderiv I I (flowOf V t) x v) :=
  LinearMap.BilinMap.quotKerCongr_mk _ _ v

/-- The inverse of {name}`quotKerFlowEquiv` sends the class of {lean}`u` to the class of
$`d\varphi_{-t} u`.
-/
@[simp]
theorem quotKerFlowEquiv_symm_mk (ht : (t, x) ∈ flowDomain V)
    (u : TangentSpace I (flowOf V t x)) :
    -- `dφ₋ₜ u` is a tangent vector at `flowOf V (-t) (flowOf V t x)`, which equals `x` but not
    -- definitionally; all tangent spaces are the model space, so its class is taken at `x`.
    (quotKerFlowEquiv hσ hV hVσ ht).symm (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (p := LinearMap.ker (σ.bilinFormAt x))
        (mfderiv I I (flowOf V (-t)) (flowOf V t x) u) :=
  (LinearEquiv.symm_apply_eq _).2 <|
    (congrArg (Submodule.Quotient.mk (p := LinearMap.ker (σ.bilinFormAt (flowOf V t x))))
      (mfderiv_flowOf_mfderiv_flowOf_neg_apply hV ht u).symm).trans
      (quotKerFlowEquiv_mk hσ hV hVσ ht _).symm

/-- *Kernel flows are symplectic on the reduced tangent spaces.* The isomorphism
$`T_x M / \ker \sigma_x \simeq T_{\varphi_t x} M / \ker \sigma_{\varphi_t x}` induced by the local
flow $`\varphi` of a $`C^1` kernel field of a closed two-form {lean}`σ` is a linear
symplectomorphism for the symplectic forms that {lean}`σ` induces on these quotients. -/
theorem isSymplectomorphism_quotKerFlowEquiv (ht : (t, x) ∈ flowDomain V) :
    SymplecticForm.IsSymplectomorphism (σ.isAlt_bilinFormAt x).symplecticFormQuotKer
      (σ.isAlt_bilinFormAt (flowOf V t x)).symplecticFormQuotKer
      (quotKerFlowEquiv hσ hV hVσ ht) :=
  (σ.isAlt_bilinFormAt x).isSymplectomorphism_quotKerCongr (σ.isAlt_bilinFormAt (flowOf V t x)) _
    (bilinFormAt_mfderiv_flowOf hσ hV hVσ ht)

omit [IsManifold I 2 M] in
/-- *Flows of kernel fields move along the characteristic leaves.* If the kernels of a closed
two-form {lean}`σ` all have dimension {lean}`k`, the local flow $`\varphi` of a $`C^1` kernel field
of {lean}`σ` carries {lean}`x` into the leaf through {lean}`x` of the characteristic foliation of
{lean}`σ`, wherever $`\varphi_t x` is defined. -/
theorem flowOf_mem_leaf_characteristicFoliation {n : ℕ∞ω} [ENat.LEInfty n]
    [IsManifold I (n + 1) M] {k : ℕ} (hk : ∀ x, finrank ℝ (LinearMap.ker (σ.bilinFormAt x)) = k)
    (hn : 1 ≤ n) (ht : (t, x) ∈ flowDomain V) :
    flowOf V t x ∈ (σ.characteristicFoliation hσ hk hn).leaf x :=
  Foliation.flowOf_mem_leaf hV (fun y ↦ by simpa using hVσ y) ht

/-- *Flows of complete kernel fields preserve a closed two-form.* If {lean}`V` is a complete $`C^1`
kernel field of a closed two-form {lean}`σ`, its flow $`\psi` satisfies $`\psi_t^* \sigma = \sigma`
at every time {lean}`t`. -/
theorem mpullback_globalFlow_of_mem_ker (hc : IsCompleteVectorField V) (t : ℝ) :
    TauCeti.mpullback I I (globalFlow V hV hc t) σ.val = σ.val :=
  mpullback_globalFlow_of_mextDeriv_interior_eq_zero hc hV hσ
    (mextDeriv_interior_eq_zero_of_mem_ker hVσ) t

end Flow

end TauCeti.SmoothForm
