/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel
import TauCeti.Geometry.Lie.Exponential.LocallyConstant
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.FiberBundle.LocallyConnected
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of the ineffective kernel of the gauge action

Let $`P \to B` be a smooth principal $`G`-bundle with Lie algebra $`\mathfrak{g}` and centre
$`\mathfrak{z} \subseteq \mathfrak{g}`. The sections of the adjoint bundle $`\operatorname{ad}(P)`
are the tensorial zero-forms, the maps $`\xi : P \to \mathfrak{g}` with
$`\xi(x \cdot g) = \operatorname{Ad}(g^{-1})\, \xi(x)`
({name}`TauCeti.PrincipalBundle.IsAdTensorialForm`), and each generates the one-parameter group of
gauge functions $`x \mapsto \exp(t \xi(x))`
({name}`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`). This file computes which of them
lie in the ineffective kernel $`I_P` of the gauge action on connections
({name}`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`): the Lie algebra of $`I_P` is the space
$`H^0(\mathfrak{z}_P)` of parallel sections of the flat bundle
$`\mathfrak{z}_P = P \times_{\operatorname{Ad}} \mathfrak{z}`.

* *Locally constant sections are central.* The derivative of a tensorial zero-form along the
  fundamental vector field of $`\zeta` is $`d\xi(\zeta^\sharp) = -[\zeta, \xi]`
  ({name}`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`).
  If $`\xi` is locally constant this vanishes for every $`\zeta`, and $`\xi(x) \in \mathfrak{z}`
  ({forward}`TauCeti.PrincipalBundle.IsAdTensorialForm.mem_center_of_isLocallyConstant`).
* *They are the parallel sections of $`\mathfrak{z}_P`.* For a $`\mathfrak{z}`-valued $`\xi` and any
  $`\mathfrak{g}`-valued one-form $`A`, the covariant derivative is
  $`d_A \xi = d\xi + [A, \xi] = d\xi`
  ({forward}`TauCeti.PrincipalBundle.gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center`). So a
  tensorial zero-form is locally constant exactly when it takes values in $`\mathfrak{z}` and is
  parallel for a connection $`A`, $`d_A \xi = 0`, and then it is parallel for every connection
  ({forward (full := TauCeti.PrincipalBundle.IsAdTensorialForm.isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero)}`isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero`,
  in the namespace {name}`TauCeti.PrincipalBundle.IsAdTensorialForm`).
* *The Lie algebra of the ineffective kernel.* Over a Hausdorff σ-compact finite-dimensional base of
  positive dimension, $`I_P` consists of the locally constant gauge functions
  ({name}`TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_iff_isLocallyConstant`). The
  exponential lines $`t \mapsto \exp(t \xi(x))` determine $`\xi(x)`, so $`x \mapsto \exp(t \xi(x))`
  is locally constant for every $`t` exactly when $`\xi` is
  ({name}`forall_isLocallyConstant_mulInvariantExp_smul_iff`). Hence $`\exp(t \xi)` lies in $`I_P`
  for every $`t` exactly when $`\xi` is locally constant
  ({forward (full := TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant)}`forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant`,
  in the namespace {name}`TauCeti.PrincipalBundle`), that is, when $`\xi \in H^0(\mathfrak{z}_P)`
  ({forward}`TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff`).

*Evaluation at a point.* Let $`S \subseteq G` be the component stabilizer of a point $`x_0` of the
total space ({name}`TauCeti.componentStabilizer`), so that evaluation at $`x_0` identifies $`I_P`
with the centralizer $`C_G(S)`
({name}`TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer`). On Lie algebras,
evaluation at $`x_0` identifies $`H^0(\mathfrak{z}_P)` with the vectors of $`\mathfrak{g}` fixed by
$`\operatorname{Ad}(S)`, the Lie algebra of $`C_G(S)`:

* the value at $`x_0` of a locally constant tensorial zero-form is fixed by $`\operatorname{Ad}(s)`
  for $`s \in S`, since $`x_0 \cdot s` lies in the component of $`x_0`
  ({forward (full := TauCeti.PrincipalBundle.IsAdTensorialForm.adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant)}`adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant`,
  in the namespace {name}`TauCeti.PrincipalBundle.IsAdTensorialForm`);
* over a preconnected base, every point $`y` has a right translate $`y \cdot a` in the component of
  $`x_0`, so a locally constant tensorial zero-form is $`\xi(y) = \operatorname{Ad}(a)\, \xi(x_0)`
  and is determined by its value at $`x_0`
  ({forward}`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_isLocallyConstant_of_apply_eq`);
* conversely, for $`X` fixed by $`\operatorname{Ad}(S)` the formula
  $`\xi(y) = \operatorname{Ad}(a)\, X` defines a locally constant tensorial zero-form with
  $`\xi(x_0) = X`
  ({forward}`TauCeti.PrincipalBundle.exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff`).

For a connected total space $`S = G` and $`H^0(\mathfrak{z}_P)` is the $`\operatorname{Ad}(G)`-fixed
part of $`\mathfrak{z}`; for the trivial bundle over a connected base $`S = G^0` and it is all of
$`\mathfrak{z}`.

## Main results

* {forward}`TauCeti.PrincipalBundle.IsAdTensorialForm.mem_center_of_isLocallyConstant`: locally
  constant sections of the adjoint bundle take values in the centre of the Lie algebra.
* {forward}`TauCeti.PrincipalBundle.gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center`: the
  covariant derivative of a central section is its exterior derivative.
* {forward (full := TauCeti.PrincipalBundle.IsAdTensorialForm.isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero)}`isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero`,
  in the namespace {name}`TauCeti.PrincipalBundle.IsAdTensorialForm`: they are the central sections
  parallel for a connection.
* {forward}`TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff`:
  $`\operatorname{Lie}(I_P) = H^0(\mathfrak{z}_P)`.
* {forward}`TauCeti.PrincipalBundle.exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff` and
  {forward}`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_isLocallyConstant_of_apply_eq`:
  evaluation at $`x_0` identifies $`H^0(\mathfrak{z}_P)` with the vectors fixed by the adjoint
  action of the component stabilizer.

## References

* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces I_, Duke Math. J.
  80 (1995), 737–756, §1 (the subgroup of the gauge group acting trivially on connections).
* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group and
  their Lie algebras $`H^0`).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EG] [IG.Boundaryless]
  {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}

variable {β : EG →L[ℝ] EG →L[ℝ] EG}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IG.Boundaryless] in
/-- *The covariant derivative of a central section is its exterior derivative*: for a zero-form
{lean}`ξ` with values in the centre $`\mathfrak{z}` of the Lie algebra and any
$`\mathfrak{g}`-valued one-form {lean}`A`, the bracket term of $`d_A \xi = d\xi + [A, \xi]`
vanishes. This is the case of central values of
{name}`TauCeti.gaugeCovariantDeriv_val_eq_mextDeriv`. -/
theorem gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hz : ∀ x, ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G))
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    (gaugeCovariantDeriv β A ξ).val = mextDeriv ξ.val :=
  gaugeCovariantDeriv_val_eq_mextDeriv β A fun x a ↦ (hβ _ _).trans
    ((LieModule.mem_maxTrivSubmodule ℝ (GroupLieAlgebra IG G) (GroupLieAlgebra IG G) _).1 (hz x) a)

namespace IsAdTensorialForm

/-- *Locally constant sections of the adjoint bundle are the parallel sections of
$`\mathfrak{z}_P`.* For any $`\mathfrak{g}`-valued one-form {lean}`A`, for instance a connection
form, a tensorial zero-form {lean}`ξ` is locally constant exactly when it takes values in the centre
$`\mathfrak{z}` of the Lie algebra and is parallel, $`d_A \xi = d\xi + [A, \xi] = 0`: on
$`\mathfrak{z}`-valued forms the bracket term vanishes. A locally constant {lean}`ξ` is central
because its derivative $`d\xi(\zeta^\sharp) = -[\zeta, \xi]` along the fundamental vector field of
$`\zeta`
({name}`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`)
vanishes. -/
theorem isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hξ : IsAdTensorialForm ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    (IsLocallyConstant fun x ↦ ξ.val x 0) ↔
      (∀ x, ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G)) ∧
        gaugeCovariantDeriv β A ξ = 0 := by
  -- `ξ` is locally constant exactly when `dξ = 0`.
  have hd : (IsLocallyConstant fun x ↦ ξ.val x 0) ↔ mextDeriv ξ.val = 0 := by
    conv_rhs => rw [SmoothForm.eq_ofFunction ξ, SmoothForm.coe_ofFunction]
    exact (mextDeriv_ofFunction_eq_zero_iff
      (ξ.contMDiff_apply_zero.mdifferentiable (by simp))).symm
  refine ⟨fun hc ↦ ?_, fun ⟨hz, hA⟩ ↦ hd.2 ?_⟩
  · -- `-[ζ, ξ(x)] = dξ(ζ♯) = 0`.
    have hz (x : ManifoldTotalSpace G P) : ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) :=
      (LieModule.mem_maxTrivSubmodule ℝ (GroupLieAlgebra IG G) (GroupLieAlgebra IG G) _).2
        fun ζ ↦ by
          have h := hξ.mextDeriv_apply_rightFundamentalVectorField hβ x ζ
          rw [hd.1 hc] at h
          exact (hβ ζ _).symm.trans (neg_eq_zero.1 h.symm)
    refine ⟨hz, Subtype.ext ?_⟩
    rw [gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center hβ hz, hd.1 hc, ZeroMemClass.coe_zero]
  · rw [← gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center hβ hz A, hA, ZeroMemClass.coe_zero]

/-- *Locally constant sections of the adjoint bundle are central.* A locally constant tensorial
zero-form {lean}`ξ`, an equivariant map $`\xi : P \to \mathfrak{g}`, takes its values in the centre
$`\mathfrak{z}` of the Lie algebra: its derivative $`d\xi(\zeta^\sharp) = -[\zeta, \xi]` along the
fundamental vector field of $`\zeta` vanishes. -/
theorem mem_center_of_isLocallyConstant (hξ : IsAdTensorialForm ξ)
    (hc : IsLocallyConstant fun x ↦ ξ.val x 0) (x : ManifoldTotalSpace G P) :
    ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  -- The bracket of the Lie algebra as a continuous bilinear map.
  let β : EG →L[ℝ] EG →L[ℝ] EG := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (LieAlgebra.ad ℝ (GroupLieAlgebra IG G) :
        GroupLieAlgebra IG G →ₗ[ℝ] Module.End ℝ (GroupLieAlgebra IG G)))
  have hβ (a b : GroupLieAlgebra IG G) : β a b = ⁅a, b⁆ := LieAlgebra.ad_apply ℝ _ a b
  exact ((isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero hβ hξ 0).1
    hc).1 x

/-- *Locally constant sections of the adjoint bundle are parallel for every connection*:
$`d_A \xi = 0` for every $`\mathfrak{g}`-valued one-form {lean}`A`. -/
theorem gaugeCovariantDeriv_eq_zero_of_isLocallyConstant
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hξ : IsAdTensorialForm ξ)
    (hc : IsLocallyConstant fun x ↦ ξ.val x 0)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    gaugeCovariantDeriv β A ξ = 0 :=
  ((isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero hβ hξ A).1 hc).2

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- *The value at a point of a locally constant section is fixed by the component stabilizer*: if
$`x \cdot s` lies in the connected component of {lean}`x`, then
$`\operatorname{Ad}(s^{-1})\, \xi(x) = \xi(x \cdot s) = \xi(x)`, so
$`\operatorname{Ad}(s)\, \xi(x) = \xi(x)`. -/
theorem adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant [ContinuousMul G]
    (hξ : IsAdTensorialForm ξ) (hc : IsLocallyConstant fun x ↦ ξ.val x 0)
    {x : ManifoldTotalSpace G P} {s : G} (hs : s ∈ componentStabilizer G x) :
    Lie.adjointContinuousLinearMap (I := IG) s (ξ.val x 0 : GroupLieAlgebra IG G) = ξ.val x 0 := by
  have h := hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (mem_componentStabilizer_iff.1 (inv_mem hs)) mem_connectedComponent
  rw [hξ.apply_op_smul_zero, inv_inv] at h
  exact h

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] [PrincipalBundle G P] in
/-- *A locally constant section is the adjoint translate of its value at {lean}`x₀`*: if
$`y \cdot a` lies in the connected component of {lean}`x₀`, then
$`\xi(y) = \operatorname{Ad}(a)\, \xi(y \cdot a) = \operatorname{Ad}(a)\, \xi(x_0)`. -/
theorem apply_eq_adjointContinuousLinearMap_apply_of_isLocallyConstant (hξ : IsAdTensorialForm ξ)
    (hc : IsLocallyConstant fun x ↦ ξ.val x 0) {x₀ y : ManifoldTotalSpace G P} {a : G}
    (ha : op a • y ∈ connectedComponent x₀) :
    ξ.val y 0 = Lie.adjointContinuousLinearMap (I := IG) a (ξ.val x₀ 0 : GroupLieAlgebra IG G) := by
  have h := hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent ha
    mem_connectedComponent
  rw [hξ.apply_op_smul_zero] at h
  rw [← h]
  exact (Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv a _).symm

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- *A locally constant section is determined by its value at one point*, over a preconnected
base: every point $`y` has a right translate $`y \cdot a` in the component of {lean}`x₀`, and
$`\xi(y) = \operatorname{Ad}(a)\, \xi(x_0)`. -/
theorem eq_of_isLocallyConstant_of_apply_eq [PreconnectedSpace B]
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ)
    (hη : IsAdTensorialForm η) (hξc : IsLocallyConstant fun x ↦ ξ.val x 0)
    (hηc : IsLocallyConstant fun x ↦ η.val x 0) {x₀ : ManifoldTotalSpace G P}
    (h : ξ.val x₀ 0 = η.val x₀ 0) : ξ = η := by
  have := continuousMul_of_contMDiffMul IG ∞ (G := G)
  have := ManifoldTotalSpace.locallyConnectedSpace G P IB IG
  rw [SmoothForm.eq_ofFunction ξ, SmoothForm.eq_ofFunction η]
  congr 1
  ext y
  obtain ⟨a, ha⟩ := exists_op_smul_mem_connectedComponent x₀ y
  simp only [ContMDiffMap.coeFn_mk]
  rw [hξ.apply_eq_adjointContinuousLinearMap_apply_of_isLocallyConstant hξc ha,
    hη.apply_eq_adjointContinuousLinearMap_apply_of_isLocallyConstant hηc ha, h]

end IsAdTensorialForm

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- *The values at {lean}`x₀` of the locally constant sections of the adjoint bundle*, over a
preconnected base, are exactly the vectors fixed by the adjoint action of the component stabilizer
$`S` of {lean}`x₀`, the Lie algebra of the centralizer $`C_G(S)`. For such a vector {lean}`X`, every
point $`y` has a right translate $`y \cdot a` in the component of {lean}`x₀`, and
$`\xi(y) = \operatorname{Ad}(a)\, X` does not depend on the choice of $`a`, because two choices
differ by an element of $`S`. -/
theorem exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff [ContinuousMul G]
    [PreconnectedSpace B] {x₀ : ManifoldTotalSpace G P} {X : GroupLieAlgebra IG G} :
    (∃ ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0, IsAdTensorialForm ξ ∧
      (IsLocallyConstant fun x ↦ ξ.val x 0) ∧ ξ.val x₀ 0 = X) ↔
      ∀ s ∈ componentStabilizer G x₀, Lie.adjointContinuousLinearMap (I := IG) s X = X := by
  refine ⟨fun ⟨ξ, hξ, hc, hX⟩ s hs ↦ hX ▸
    hξ.adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant hc hs, fun hX ↦ ?_⟩
  have := ManifoldTotalSpace.locallyConnectedSpace G P IB IG
  -- `Ad(b) X` only depends on `b` up to right multiplication by the component stabilizer.
  obtain ⟨f, hlc, hf⟩ := exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent
    (α := EG) (F := fun b ↦ Lie.adjointContinuousLinearMap (I := IG) b X) fun b b' hk ↦ by
      conv_lhs => rw [← hX _ hk]
      rw [← ContinuousLinearMap.comp_apply, ← Lie.adjointContinuousLinearMap_mul,
        mul_inv_cancel_left]
  set ξ := SmoothForm.ofFunction (show C^∞⟮IB.prod IG, ManifoldTotalSpace G P; 𝓘(ℝ, EG), EG⟯ from
    ⟨f, hlc.contMDiff⟩)
  have hξ (y : ManifoldTotalSpace G P) (v : Fin 0 → TangentSpace (IB.prod IG) y) :
      ξ.val y v = f y := by
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, ContMDiffMap.coeFn_mk]
  refine ⟨ξ, ⟨fun _ _ i ↦ i.elim0, fun g y v ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_op_smul_mem_connectedComponent x₀ y
    rw [hξ, hξ, hf _ (g⁻¹ * a) (by simpa [smul_smul, ← op_mul] using ha), hf y a ha,
      Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]
  · simpa only [hξ] using hlc
  · rw [hξ, hf x₀ 1 (by simpa using mem_connectedComponent), Lie.adjointContinuousLinearMap_one,
      ContinuousLinearMap.id_apply]

/-! ### The Lie algebra of the ineffective kernel -/

section PositiveDimension

variable [T2Space G] [Nontrivial EB] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]

/-- *The one-parameter groups in the ineffective kernel*, over a Hausdorff σ-compact
finite-dimensional base of positive dimension: for a section {lean}`ξ` of the adjoint bundle, the
gauge functions $`\exp(t \xi)` lie in the ineffective kernel for every $`t` exactly when {lean}`ξ`
is locally constant. -/
theorem forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant
    (hξ : IsAdTensorialForm ξ) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val x 0 : GroupLieAlgebra IG G),
        mulInvariantExp_mem_gaugeGroup (hξ.smul t)⟩ : gaugeGroup G P IB IG) ∈
          gaugeIneffectiveKernel G P IB IG) ↔ IsLocallyConstant fun x ↦ ξ.val x 0 := by
  have := ManifoldTotalSpace.locallyConnectedSpace G P IB IG
  simp only [mem_gaugeIneffectiveKernel_iff_isLocallyConstant]
  exact forall_isLocallyConstant_mulInvariantExp_smul_iff

/-- *The Lie algebra of the ineffective kernel is $`H^0(\mathfrak{z}_P)`*, over a Hausdorff
σ-compact finite-dimensional base of positive dimension: for a section {lean}`ξ` of the adjoint
bundle and any $`\mathfrak{g}`-valued one-form {lean}`A`, for instance a connection form, the gauge
functions $`\exp(t \xi)` lie in the ineffective kernel for every $`t` exactly when {lean}`ξ` takes
values in the centre $`\mathfrak{z}` of the Lie algebra and is parallel, $`d_A \xi = 0`. -/
theorem forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hξ : IsAdTensorialForm ξ) (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val x 0 : GroupLieAlgebra IG G),
        mulInvariantExp_mem_gaugeGroup (hξ.smul t)⟩ : gaugeGroup G P IB IG) ∈
          gaugeIneffectiveKernel G P IB IG) ↔
      (∀ x, ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G)) ∧
        gaugeCovariantDeriv β A ξ = 0 :=
  (forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant hξ).trans
    (hξ.isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero hβ A)

end PositiveDimension

end TauCeti.PrincipalBundle
