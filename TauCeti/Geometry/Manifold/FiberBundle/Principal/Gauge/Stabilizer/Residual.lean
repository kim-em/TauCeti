/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel.LieAlgebra
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.LieAlgebra
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of the residual stabilizer of a connection: $`H^0_A(\mathfrak{k}_{ss}, P)`

Let $`P \to B` be a smooth principal $`K`-bundle whose structure group $`K` is a compact Lie group,
possibly disconnected, with Lie algebra $`\mathfrak{k} = \mathfrak{z} \oplus \mathfrak{k}_{ss}`,
where $`\mathfrak{z}` is the centre and $`\mathfrak{k}_{ss} = [\mathfrak{k}, \mathfrak{k}]` the
derived algebra, and let $`A` be a connection form on $`P`. The stabilizer $`\operatorname{Stab}(A)`
of $`A` in the gauge group ({name}`TauCeti.PrincipalBundle.gaugeStabilizer`) contains the
ineffective kernel $`I_P` of the gauge action on connections
({name}`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`). On the level of one-parameter groups
$`\exp(t \xi)` of sections $`\xi` of the adjoint bundle:

* $`\exp(t \xi)` lies in $`\operatorname{Stab}(A)` for every $`t` exactly when $`\xi` lies in
  $`H^0_A(ad P) = \ker (d_A : \Omega^0(ad P) \to \Omega^1(ad P))`
  ({name}`TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff`);
* $`\exp(t \xi)` lies in $`I_P` for every $`t` exactly when $`\xi` is locally constant, over a
  Hausdorff σ-compact finite-dimensional base of positive dimension
  ({name (full := TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant)}`forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant`
  in {name}`TauCeti.PrincipalBundle`). These sections are the closed central zero-forms
  ({forward}`TauCeti.PrincipalBundle.mem_adCenterClosedForms_zero_iff_isLocallyConstant`), the space
  $`H^0(B; \mathfrak{z}_P)` of parallel sections of the flat bundle
  $`\mathfrak{z}_P = P \times_{\operatorname{Ad}} \mathfrak{z}`
  ({name}`TauCeti.PrincipalBundle.adCenterClosedForms`).

This file identifies the quotient of these two spaces, as a real vector space, with the parallel
sections $`H^0_A(\mathfrak{k}_{ss}, P)` of the bundle
$`P \times_{\operatorname{Ad}} \mathfrak{k}_{ss}`
({forward}`TauCeti.PrincipalBundle.adDerivedCohomologyZero`). This is the expected Lie algebra of
the residual stabilizer $`\operatorname{Stab}(A) / I_P`; the file does not construct the quotient
group, and relates it to $`H^0_A(\mathfrak{k}_{ss}, P)` only through the one-parameter groups
$`\exp(t \xi)` above. The projection $`p_{\mathfrak{z}}` of $`\mathfrak{k}` onto $`\mathfrak{z}`
along $`\mathfrak{k}_{ss}` commutes with the adjoint action of every element of $`K`, so it acts on
sections of the adjoint bundle ({name}`TauCeti.PrincipalBundle.adCenterProjection`), and it commutes
with $`d_A` ({name}`TauCeti.PrincipalBundle.adCenterProjection_adCovariantDeriv`). Hence a parallel
section $`\xi` splits as the sum of its central part $`p_{\mathfrak{z}} \xi`, which is parallel with
central values and so locally constant, and of $`\xi - p_{\mathfrak{z}} \xi`, which is parallel with
values in $`\mathfrak{k}_{ss}`:

$`H^0_A(ad P) = H^0(B; \mathfrak{z}_P) \oplus H^0_A(\mathfrak{k}_{ss}, P)`

({forward}`TauCeti.PrincipalBundle.adCenterClosedForms_zero_sup_adDerivedCohomologyZero`,
{forward}`TauCeti.PrincipalBundle.disjoint_adCenterClosedForms_zero_adDerivedCohomologyZero`), and
$`\xi \mapsto \xi - p_{\mathfrak{z}} \xi` induces a linear isomorphism
$`H^0_A(ad P) / H^0(B; \mathfrak{z}_P) \simeq H^0_A(\mathfrak{k}_{ss}, P)`
({forward}`TauCeti.PrincipalBundle.quotientAdCenterClosedFormsEquiv`).

In particular, on the _regular semisimple locus_ $`H^0_A(\mathfrak{k}_{ss}, P) = 0` one has
$`H^0_A(ad P) = H^0(B; \mathfrak{z}_P)`
({forward}`TauCeti.PrincipalBundle.ker_adCovariantDeriv_eq_adCenterClosedForms_zero_iff`). Over a
Hausdorff σ-compact finite-dimensional base of positive dimension,
$`H^0_A(\mathfrak{k}_{ss}, P) = 0` holds exactly when every one-parameter group $`\exp(t \xi)` of
gauge transformations fixing $`A` lies in the ineffective kernel $`I_P`
({forward}`TauCeti.PrincipalBundle.adDerivedCohomologyZero_eq_bot_iff`). For $`K = U(1)` the derived
algebra is zero and every connection lies in this locus
({forward}`TauCeti.PrincipalBundle.adDerivedCohomologyZero_eq_bot`); for $`K = \operatorname{SO}(3)`
the centre is zero, $`H^0_A(ad P) = H^0_A(\mathfrak{k}_{ss}, P)`
({forward}`TauCeti.PrincipalBundle.ker_adCovariantDeriv_eq_adDerivedCohomologyZero`), and the locus
consists of the connections with $`H^0_A(ad P) = 0`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.adDerivedCohomologyZero`: the space
  $`H^0_A(\mathfrak{k}_{ss}, P)` of $`A`-parallel sections of the adjoint bundle with values in the
  derived algebra.
* {forward}`TauCeti.PrincipalBundle.quotientAdCenterClosedFormsEquiv`: the linear isomorphism
  $`H^0_A(ad P) / H^0(B; \mathfrak{z}_P) \simeq H^0_A(\mathfrak{k}_{ss}, P)`.

## Main results

* {forward}`TauCeti.PrincipalBundle.mem_adCenterClosedForms_zero_iff_isLocallyConstant`:
  $`H^0(B; \mathfrak{z}_P)` consists of the locally constant sections of the adjoint bundle.
* {forward}`TauCeti.PrincipalBundle.mem_adCenterClosedForms_zero_iff`: $`H^0(B; \mathfrak{z}_P)` is
  the part of $`H^0_A(ad P)` fixed by the central projection, for every connection form $`A`.
* {forward}`TauCeti.PrincipalBundle.adCenterClosedForms_zero_sup_adDerivedCohomologyZero`,
  {forward}`TauCeti.PrincipalBundle.disjoint_adCenterClosedForms_zero_adDerivedCohomologyZero`:
  $`H^0_A(ad P) = H^0(B; \mathfrak{z}_P) \oplus H^0_A(\mathfrak{k}_{ss}, P)`.
* {forward}`TauCeti.PrincipalBundle.adDerivedCohomologyZero_eq_bot_iff`:
  $`H^0_A(\mathfrak{k}_{ss}, P) = 0` exactly when every one-parameter group $`\exp(t \xi)` of gauge
  transformations fixing $`A` lies in the ineffective kernel.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the stabilizer of
  a connection, its Lie algebra $`H^0_A(ad P)`, and the semisimple part of the stabilizer).
* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group and
  their Lie algebras $`H^0`).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### The parallel sections of $`\mathfrak{z}_P` -/

section Connection

variable [PrincipalBundle G P] [FiniteDimensional ℝ EG] [IG.Boundaryless] [CompactSpace G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- *$`H^0(B; \mathfrak{z}_P)` consists of the locally constant sections of the adjoint bundle*: a
section {lean}`ξ` is a closed central zero-form exactly when it is locally constant. A locally
constant section has zero derivative and takes values in the centre $`\mathfrak{z}`
({name}`TauCeti.PrincipalBundle.IsAdTensorialForm.mem_center_of_isLocallyConstant`). Over a
Hausdorff σ-compact finite-dimensional base of positive dimension these are the sections {lean}`ξ`
whose one-parameter groups $`\exp(t \xi)` lie in the ineffective kernel of the gauge action
({name}`forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant`). -/
theorem mem_adCenterClosedForms_zero_iff_isLocallyConstant {ξ : adTensorialForms G P IB IG 0} :
    ξ ∈ adCenterClosedForms G P IB IG 0 ↔
      IsLocallyConstant fun x ↦
        (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  set φ := (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)
  -- `φ` is locally constant exactly when `dφ = 0`.
  have hd : mextDerivₗ (IB.prod IG) 0 φ = 0 ↔ IsLocallyConstant fun x ↦ φ.val x 0 := by
    rw [← Subtype.coe_inj, mextDerivₗ_apply, ZeroMemClass.coe_zero]
    conv_lhs => rw [SmoothForm.eq_ofFunction φ, SmoothForm.coe_ofFunction]
    exact mextDeriv_ofFunction_eq_zero_iff (φ.contMDiff_apply_zero.mdifferentiable (by simp))
  rw [mem_adCenterClosedForms, hd, and_iff_right_iff_imp]
  -- A locally constant section takes central values.
  refine fun hc ↦ adCenterProjection_eq_self_iff.2 fun x v ↦ ?_
  rw [Subsingleton.elim v 0]
  exact (mem_adTensorialForms.1 ξ.property).mem_center_of_isLocallyConstant hc x

/-- *$`H^0(B; \mathfrak{z}_P)` is the part of $`H^0_A(ad P)` fixed by the central projection*: for
every connection form {lean}`A`, a section {lean}`ξ` of the adjoint bundle is a closed central
zero-form exactly when $`d_A \xi = 0` and $`p_{\mathfrak{z}} \xi = \xi`. On sections with central
values $`d_A \xi = d\xi`. -/
theorem mem_adCenterClosedForms_zero_iff (hA : IsConnectionForm A)
    {ξ : adTensorialForms G P IB IG 0} :
    ξ ∈ adCenterClosedForms G P IB IG 0 ↔
      ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA) ∧ adCenterProjection G P IB IG 0 ξ = ξ := by
  rw [mem_adCenterClosedForms, and_comm, LinearMap.mem_ker]
  refine and_congr_left fun hp ↦ ?_
  -- On sections with central values, `d_A ξ = dξ + [A, ξ] = dξ`.
  have hz (x : ManifoldTotalSpace G P) :
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 ∈
        LieAlgebra.center ℝ (GroupLieAlgebra IG G) :=
    adCenterProjection_eq_self_iff.1 hp x 0
  have h : gaugeCovariantDeriv β A ξ = mextDerivₗ (IB.prod IG) 0 ξ := Subtype.ext <| by
    rw [mextDerivₗ_apply]
    exact gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center hβ hz A
  rw [← ZeroMemClass.coe_eq_zero (x := adCovariantDeriv hβ hA ξ), coe_adCovariantDeriv, h]

/-- The closed central zero-forms are parallel for every connection form:
$`H^0(B; \mathfrak{z}_P) \le H^0_A(ad P)`. -/
theorem adCenterClosedForms_zero_le_ker_adCovariantDeriv (hA : IsConnectionForm A) :
    adCenterClosedForms G P IB IG 0 ≤ LinearMap.ker (adCovariantDeriv hβ hA) :=
  fun _ hξ ↦ ((mem_adCenterClosedForms_zero_iff hβ hA).1 hξ).1

/-! ### The parallel sections of $`P \times_{\operatorname{Ad}} \mathfrak{k}_{ss}` and the splitting
-/

variable (hA : IsConnectionForm A)

/-- The space $`H^0_A(\mathfrak{k}_{ss}, P)` of *parallel sections of the bundle
$`P \times_{\operatorname{Ad}} \mathfrak{k}_{ss}`* for a connection form {lean}`A`: the sections
$`\xi` of the adjoint bundle with $`d_A \xi = 0` and values in the derived algebra
$`\mathfrak{k}_{ss} = [\mathfrak{k}, \mathfrak{k}]`, equivalently with vanishing central part
$`p_{\mathfrak{z}} \xi`
({forward}`TauCeti.PrincipalBundle.mem_adDerivedCohomologyZero_iff_mem_derivedSeries`). It
complements $`H^0(B; \mathfrak{z}_P)` in $`H^0_A(ad P)`, so it is linearly isomorphic to
$`H^0_A(ad P) / H^0(B; \mathfrak{z}_P)`
({forward}`TauCeti.PrincipalBundle.quotientAdCenterClosedFormsEquiv`); this is the expected Lie
algebra of the residual stabilizer $`\operatorname{Stab}(A) / I_P`. -/
def adDerivedCohomologyZero : Submodule ℝ (adTensorialForms G P IB IG 0) :=
  LinearMap.ker (adCovariantDeriv hβ hA) ⊓ LinearMap.ker (adCenterProjection G P IB IG 0)

/-- Membership in $`H^0_A(\mathfrak{k}_{ss}, P)`: $`d_A \xi = 0` and $`p_{\mathfrak{z}} \xi = 0`. -/
@[simp]
theorem mem_adDerivedCohomologyZero {ξ : adTensorialForms G P IB IG 0} :
    ξ ∈ adDerivedCohomologyZero hβ hA ↔
      adCovariantDeriv hβ hA ξ = 0 ∧ adCenterProjection G P IB IG 0 ξ = 0 := by
  rw [adDerivedCohomologyZero, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]

/-- *$`H^0_A(\mathfrak{k}_{ss}, P)` consists of the parallel sections with values in the derived
algebra.* -/
theorem mem_adDerivedCohomologyZero_iff_mem_derivedSeries {ξ : adTensorialForms G P IB IG 0} :
    ξ ∈ adDerivedCohomologyZero hβ hA ↔
      adCovariantDeriv hβ hA ξ = 0 ∧
        ∀ x, ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 :
          GroupLieAlgebra IG G) ∈ LieAlgebra.derivedSeries ℝ (GroupLieAlgebra IG G) 1 := by
  rw [mem_adDerivedCohomologyZero, adCenterProjection_eq_zero_iff]
  -- A zero-form is evaluated on the unique family of zero tangent vectors.
  exact and_congr_right' (forall_congr' fun x ↦
    ⟨fun h ↦ h 0, fun h v ↦ Subsingleton.elim v 0 ▸ h⟩)

/-- $`H^0_A(\mathfrak{k}_{ss}, P) \le H^0_A(ad P)`. -/
theorem adDerivedCohomologyZero_le_ker_adCovariantDeriv :
    adDerivedCohomologyZero hβ hA ≤ LinearMap.ker (adCovariantDeriv hβ hA) :=
  inf_le_left

/-- *The central part of a parallel section is locally constant*: if $`d_A \xi = 0`, then
$`d_A (p_{\mathfrak{z}} \xi) = p_{\mathfrak{z}} (d_A \xi) = 0`, and $`p_{\mathfrak{z}} \xi` has
central values. -/
theorem adCenterProjection_mem_adCenterClosedForms_zero_of_mem_ker
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA)) :
    adCenterProjection G P IB IG 0 ξ ∈ adCenterClosedForms G P IB IG 0 :=
  (mem_adCenterClosedForms_zero_iff hβ hA).2
    ⟨by rw [LinearMap.mem_ker, ← adCenterProjection_adCovariantDeriv, LinearMap.mem_ker.1 hξ,
      map_zero], adCenterProjection_adCenterProjection ξ⟩

/-- *The semisimple part of a parallel section*: if $`d_A \xi = 0`, then
$`\xi - p_{\mathfrak{z}} \xi` lies in $`H^0_A(\mathfrak{k}_{ss}, P)`. -/
theorem sub_adCenterProjection_mem_adDerivedCohomologyZero {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA)) :
    ξ - adCenterProjection G P IB IG 0 ξ ∈ adDerivedCohomologyZero hβ hA :=
  (mem_adDerivedCohomologyZero hβ hA).2
    ⟨by rw [map_sub, ← adCenterProjection_adCovariantDeriv, LinearMap.mem_ker.1 hξ, map_zero,
      sub_zero],
    by rw [map_sub, adCenterProjection_adCenterProjection, sub_self]⟩

/-- *The parallel sections of the adjoint bundle split*,
$`H^0_A(ad P) = H^0(B; \mathfrak{z}_P) + H^0_A(\mathfrak{k}_{ss}, P)`: a parallel section $`\xi` is
$`p_{\mathfrak{z}} \xi + (\xi - p_{\mathfrak{z}} \xi)`. The sum is direct by
{forward}`TauCeti.PrincipalBundle.disjoint_adCenterClosedForms_zero_adDerivedCohomologyZero`. -/
theorem adCenterClosedForms_zero_sup_adDerivedCohomologyZero :
    adCenterClosedForms G P IB IG 0 ⊔ adDerivedCohomologyZero hβ hA =
      LinearMap.ker (adCovariantDeriv hβ hA) :=
  le_antisymm (sup_le (adCenterClosedForms_zero_le_ker_adCovariantDeriv hβ hA)
    (adDerivedCohomologyZero_le_ker_adCovariantDeriv hβ hA)) fun _ hξ ↦
      Submodule.mem_sup.2 ⟨_, adCenterProjection_mem_adCenterClosedForms_zero_of_mem_ker hβ hA hξ,
        _, sub_adCenterProjection_mem_adDerivedCohomologyZero hβ hA hξ, add_sub_cancel _ _⟩

/-- *The splitting of the parallel sections is direct*: a section in both $`H^0(B; \mathfrak{z}_P)`
and $`H^0_A(\mathfrak{k}_{ss}, P)` satisfies $`\xi = p_{\mathfrak{z}} \xi = 0`. -/
theorem disjoint_adCenterClosedForms_zero_adDerivedCohomologyZero :
    Disjoint (adCenterClosedForms G P IB IG 0) (adDerivedCohomologyZero hβ hA) :=
  Submodule.disjoint_def.2 fun _ h₁ h₂ ↦
    ((mem_adCenterClosedForms_zero_iff hβ hA).1 h₁).2.symm.trans
      ((mem_adDerivedCohomologyZero hβ hA).1 h₂).2

/-- The splitting $`H^0_A(ad P) = H^0(B; \mathfrak{z}_P) \oplus H^0_A(\mathfrak{k}_{ss}, P)`, as
complementary submodules of $`H^0_A(ad P)`. -/
private theorem isCompl_comap_adCenterClosedForms_zero_adDerivedCohomologyZero :
    IsCompl ((adCenterClosedForms G P IB IG 0).comap
        (LinearMap.ker (adCovariantDeriv hβ hA)).subtype)
      ((adDerivedCohomologyZero hβ hA).comap (LinearMap.ker (adCovariantDeriv hβ hA)).subtype) := by
  refine ⟨Submodule.disjoint_def.2 fun ξ h₁ h₂ ↦ Subtype.ext <| Submodule.disjoint_def.1
    (disjoint_adCenterClosedForms_zero_adDerivedCohomologyZero hβ hA) ξ h₁ h₂,
    codisjoint_iff.2 <| Submodule.eq_top_iff'.2 fun ξ ↦ ?_⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1
    ((adCenterClosedForms_zero_sup_adDerivedCohomologyZero hβ hA).ge ξ.property)
  exact Submodule.mem_sup.2
    ⟨⟨y, adCenterClosedForms_zero_le_ker_adCovariantDeriv hβ hA hy⟩, hy,
      ⟨z, adDerivedCohomologyZero_le_ker_adCovariantDeriv hβ hA hz⟩, hz, Subtype.ext hyz⟩

/-- *The linear isomorphism
$`H^0_A(ad P) / H^0(B; \mathfrak{z}_P) \simeq H^0_A(\mathfrak{k}_{ss}, P)`*, the quotient by the
complement $`H^0(B; \mathfrak{z}_P)` of $`H^0_A(\mathfrak{k}_{ss}, P)` in $`H^0_A(ad P)`; it is
induced by the semisimple part $`\xi \mapsto \xi - p_{\mathfrak{z}} \xi`
({forward}`TauCeti.PrincipalBundle.coe_quotientAdCenterClosedFormsEquiv_mk`). Over a Hausdorff
σ-compact finite-dimensional base of positive dimension, $`H^0_A(ad P)` and
$`H^0(B; \mathfrak{z}_P)` consist of the generators of the one-parameter groups $`\exp(t \xi)` in
$`\operatorname{Stab}(A)` and in $`I_P`
({name}`IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv`,
{name}`forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant` and
{name}`mem_adCenterClosedForms_zero_iff_isLocallyConstant`, all in {name}`TauCeti.PrincipalBundle`),
which motivates reading $`H^0_A(\mathfrak{k}_{ss}, P)` as the Lie algebra of the residual stabilizer
$`\operatorname{Stab}(A) / I_P`. -/
def quotientAdCenterClosedFormsEquiv :
    (LinearMap.ker (adCovariantDeriv hβ hA) ⧸
      (adCenterClosedForms G P IB IG 0).comap (LinearMap.ker (adCovariantDeriv hβ hA)).subtype)
        ≃ₗ[ℝ] adDerivedCohomologyZero hβ hA :=
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_comap_adCenterClosedForms_zero_adDerivedCohomologyZero hβ hA)).trans
    (Submodule.comapSubtypeEquivOfLe (adDerivedCohomologyZero_le_ker_adCovariantDeriv hβ hA))

@[simp]
theorem coe_quotientAdCenterClosedFormsEquiv_mk (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    (quotientAdCenterClosedFormsEquiv hβ hA (Submodule.Quotient.mk ξ) :
        adTensorialForms G P IB IG 0) = ξ - adCenterProjection G P IB IG 0 ξ := by
  -- `ξ` is congruent modulo `H⁰(B; 𝔷_P)` to its semisimple part `ξ - p_𝔷 ξ ∈ H⁰_A(𝔨_ss, P)`.
  have hd := sub_adCenterProjection_mem_adDerivedCohomologyZero hβ hA ξ.property
  have hξ : (Submodule.Quotient.mk ξ : LinearMap.ker (adCovariantDeriv hβ hA) ⧸
      (adCenterClosedForms G P IB IG 0).comap (LinearMap.ker (adCovariantDeriv hβ hA)).subtype) =
      Submodule.Quotient.mk ((Submodule.comapSubtypeEquivOfLe
        (adDerivedCohomologyZero_le_ker_adCovariantDeriv hβ hA)).symm ⟨_, hd⟩ :
          LinearMap.ker (adCovariantDeriv hβ hA)) := by
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
    -- `ξ - (ξ - p_𝔷 ξ) = p_𝔷 ξ` is central and parallel.
    convert adCenterProjection_mem_adCenterClosedForms_zero_of_mem_ker hβ hA ξ.property using 1
    exact sub_sub_cancel _ _
  rw [quotientAdCenterClosedFormsEquiv, LinearEquiv.trans_apply, hξ,
    Submodule.quotientEquivOfIsCompl_apply_mk_right, LinearEquiv.apply_symm_apply]

/-- *The regular semisimple locus.* The parallel sections of the adjoint bundle are exactly the
locally constant ones, $`H^0_A(ad P) = H^0(B; \mathfrak{z}_P)`, exactly when
$`H^0_A(\mathfrak{k}_{ss}, P) = 0`. -/
theorem ker_adCovariantDeriv_eq_adCenterClosedForms_zero_iff :
    LinearMap.ker (adCovariantDeriv hβ hA) = adCenterClosedForms G P IB IG 0 ↔
      adDerivedCohomologyZero hβ hA = ⊥ := by
  refine ⟨fun h ↦ (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ ?_, fun h ↦ ?_⟩
  · exact Submodule.disjoint_def.1
      (disjoint_adCenterClosedForms_zero_adDerivedCohomologyZero hβ hA) ξ
      (h ▸ adDerivedCohomologyZero_le_ker_adCovariantDeriv hβ hA hξ) hξ
  · rw [← adCenterClosedForms_zero_sup_adDerivedCohomologyZero hβ hA, h, sup_bot_eq]

/-- *Abelian structure groups lie in the regular semisimple locus.* If the Lie algebra
$`\mathfrak{k}` is abelian, for instance for a torus, every value of a section is central, so
$`p_{\mathfrak{z}} \xi = \xi` and $`H^0_A(\mathfrak{k}_{ss}, P) = 0` for every connection form
{lean}`A`. -/
theorem adDerivedCohomologyZero_eq_bot [IsLieAbelian (GroupLieAlgebra IG G)] :
    adDerivedCohomologyZero hβ hA = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ ?_
  have hz := (LieAlgebra.isLieAbelian_iff_center_eq_top ℝ (L := GroupLieAlgebra IG G)).1
    inferInstance
  rw [← ((mem_adDerivedCohomologyZero hβ hA).1 hξ).2]
  refine (adCenterProjection_eq_self_iff.2 fun _ _ ↦ ?_).symm
  rw [hz]
  exact LieSubmodule.mem_top (R := ℝ) (L := GroupLieAlgebra IG G) (_ : GroupLieAlgebra IG G)

/-- *Centreless structure groups.* If the centre of $`\mathfrak{k}` is zero, for instance for
$`\operatorname{SO}(3)`, the derived algebra is all of $`\mathfrak{k}`, the central projection
vanishes, and every parallel section lies in $`H^0_A(\mathfrak{k}_{ss}, P)`:
$`H^0_A(ad P) = H^0_A(\mathfrak{k}_{ss}, P)`. -/
theorem ker_adCovariantDeriv_eq_adDerivedCohomologyZero
    (hz : LieAlgebra.center ℝ (GroupLieAlgebra IG G) = ⊥) :
    LinearMap.ker (adCovariantDeriv hβ hA) = adDerivedCohomologyZero hβ hA := by
  have hd : LieAlgebra.derivedSeries ℝ (GroupLieAlgebra IG G) 1 = ⊤ := by
    have h := (Lie.isCompl_center_derivedSeries_one_groupLieAlgebra IG G).sup_eq_top
    rwa [hz, bot_sup_eq] at h
  refine le_antisymm (fun ξ hξ ↦ (mem_adDerivedCohomologyZero hβ hA).2
    ⟨hξ, adCenterProjection_eq_zero_iff.2 fun _ _ ↦ ?_⟩)
    (adDerivedCohomologyZero_le_ker_adCovariantDeriv hβ hA)
  rw [hd]
  exact LieSubmodule.mem_top (R := ℝ) (L := GroupLieAlgebra IG G) (_ : GroupLieAlgebra IG G)

/-- *$`H^0_A(\mathfrak{k}_{ss}, P) = 0` exactly when every one-parameter group $`\exp(t \xi)` fixing
{lean}`A` lies in the ineffective kernel*, over a Hausdorff σ-compact finite-dimensional base of
positive dimension: the regular semisimple locus is where every one-parameter group $`\exp(t \xi)`
of gauge transformations fixing {lean}`A` lies in the ineffective kernel of the gauge action. -/
theorem adDerivedCohomologyZero_eq_bot_iff [T2Space G] [Nontrivial EB] [FiniteDimensional ℝ EB]
    [T2Space B] [SigmaCompactSpace B] :
    adDerivedCohomologyZero hβ hA = ⊥ ↔
      ∀ ξ : adTensorialForms G P IB IG 0,
        (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G)
          (t • (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 :
            GroupLieAlgebra IG G),
          mulInvariantExp_mem_gaugeGroup ((mem_adTensorialForms.1 ξ.property).smul t)⟩ :
            gaugeGroup G P IB IG) ∈ gaugeStabilizer A) →
        ∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G)
          (t • (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 :
            GroupLieAlgebra IG G),
          mulInvariantExp_mem_gaugeGroup ((mem_adTensorialForms.1 ξ.property).smul t)⟩ :
            gaugeGroup G P IB IG) ∈ gaugeIneffectiveKernel G P IB IG := by
  -- The one-parameter groups in `Stab(A)` are those of `H⁰_A(ad P)`, and those in `I_P` are
  -- those of `H⁰(B; 𝔷_P)`.
  have hS := hA.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv hβ
  have hI (ξ : adTensorialForms G P IB IG 0) :=
    (forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant
      (mem_adTensorialForms.1 ξ.property)).trans
      mem_adCenterClosedForms_zero_iff_isLocallyConstant.symm
  rw [← ker_adCovariantDeriv_eq_adCenterClosedForms_zero_iff hβ hA]
  exact ⟨fun h ξ hξ ↦ (hI ξ).2 (h ▸ (hS ξ).1 hξ),
    fun h ↦ le_antisymm (fun ξ hξ ↦ (hI ξ).1 (h ξ ((hS ξ).2 hξ)))
      (adCenterClosedForms_zero_le_ker_adCovariantDeriv hβ hA)⟩

end Connection

end TauCeti.PrincipalBundle
