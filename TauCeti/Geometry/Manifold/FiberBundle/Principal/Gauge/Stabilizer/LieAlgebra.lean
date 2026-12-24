/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
import Mathlib.Analysis.ODE.ExistUnique
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of the stabilizer of a connection: $`H^0_A(ad P)`

Let $`P \to B` be a smooth principal $`G`-bundle and $`A` a connection form on $`P`. Its stabilizer
in the gauge group ({name}`TauCeti.PrincipalBundle.gaugeStabilizer`) is the group of $`A`-parallel
gauge functions. This file shows that its Lie algebra is the space $`H^0_A(ad P)` of parallel
sections of the adjoint bundle.

For a section $`\xi` of the adjoint bundle, a tensorial zero-form, the gauge functions
$`\exp(t \xi)` fix $`A` for every $`t` exactly when $`\xi` is parallel,
$`d_A \xi = d\xi + [A, \xi] = 0`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff`),
that is, when $`\xi` lies in the kernel of the covariant derivative on sections of the adjoint
bundle
({forward (full := TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv)}`forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv`,
in the same namespace). If $`\exp(t \xi)` fixes $`A` for every $`t`, the velocity $`d_A \xi` of
$`t \mapsto \Phi_{\exp(t \xi)}^* A` at $`t = 0`
({name}`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`) vanishes.
Conversely, $`\Phi_{\exp((t + s) \xi)} = \Phi_{\exp(t \xi)} \circ \Phi_{\exp(s \xi)}`, so the same
formula at the connection form $`A_t = \Phi_{\exp(t \xi)}^* A` shows that at each point $`x` and
tangent vector $`v` the curve $`a(t) = A_t(v)` solves the linear differential equation

$`a'(t) = d\xi(v) + [a(t), \xi(x)]`.

If $`d_A \xi = 0`, the constant $`A(v)` solves the same equation, and both start at $`A(v)`, so they
agree for all $`t` by uniqueness of solutions of Lipschitz differential equations. This needs no
closed formula for the differential of the exponential of $`G`, no flatness of $`A` and no
assumption on the base. The central parallel sections $`H^0(\mathfrak{z}_P)`, the Lie algebra of the
ineffective kernel $`I_P` of the gauge action, a subgroup of the stabilizer
({name (scope := "TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel.LieAlgebra")}`TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff`),
are among these parallel sections.

For the trivial bundle whose gauge group is the group of units of the smooth functions into a normed
algebra, the same statements are
{name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Stabilizer")}`TauCeti.mgaugeAction_eq_self_iff`
and
{name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Stabilizer")}`TauCeti.forall_mgaugeAction_gaugeExp_smul_eq_self_iff`.

## Main results

* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff`:
  the one-parameter groups $`\exp(t \xi)` in the stabilizer of $`A` are those of the sections $`\xi`
  with $`d_A \xi = 0`, so the Lie algebra of the stabilizer is $`H^0_A(ad P)`.
* {forward (full := TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv)}`forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv`,
  in the namespace {name}`TauCeti.PrincipalBundle.IsConnectionForm`: the same, with $`H^0_A(ad P)`
  the kernel of the covariant derivative on sections of the adjoint bundle.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group and
  their Lie algebras $`H^0`).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the stabilizer of
  a connection and its Lie algebra $`H^0_A(ad P)`).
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

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

section Infinitesimal

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] [T2Space G]
  {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} {β : EG →L[ℝ] EG →L[ℝ] EG}

omit [PrincipalBundle G P] [IB.Boundaryless] in
variable (A ξ) in
/-- The curve $`t \mapsto \Phi_{\exp(t \xi)}^* A` of forms through {lean}`A`, for the maps
$`x \mapsto x \cdot \exp(t \xi(x))`. -/
private def expGaugeOrbit (t : ℝ) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  SmoothForm.mpullback
    (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val y 0 : GroupLieAlgebra IG G))
    (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp) A

omit [IB.Boundaryless] in
/-- The curve $`t \mapsto \Phi_{\exp(t \xi)}^* A` starts at {lean}`A`. -/
private theorem expGaugeOrbit_zero : expGaugeOrbit A ξ 0 = A := by
  rw [expGaugeOrbit, SmoothForm.mpullback_congr _ contMDiff_id
    ((congrArg gaugeMap (funext fun y ↦ ?_)).trans gaugeMap_one) A, SmoothForm.mpullback_id,
    LinearMap.id_apply]
  -- `exp(0 X) = 1`, stated in the Lie algebra rather than in the fibres of the trivial bundle where
  -- the values of `ξ` live.
  exact (congrArg _ (zero_smul ℝ (ξ.val y 0 : GroupLieAlgebra IG G))).trans mulInvariantExp_zero

omit [IB.Boundaryless] in
/-- The curve $`t \mapsto \Phi_{\exp(t \xi)}^* A` is the orbit of a one-parameter group: by the law
$`\exp((t + s) X) = \exp(t X) \exp(s X)`, its value at $`t + s` is $`\Phi_{\exp(s \xi)}^*` of its
value at {lean}`t`. -/
private theorem expGaugeOrbit_add (hξ : IsAdTensorialForm ξ) (t s : ℝ) :
    expGaugeOrbit A ξ (t + s) = expGaugeOrbit (expGaugeOrbit A ξ t) ξ s := by
  refine (SmoothForm.mpullback_congr _ (contMDiff_gaugeMap
    ((t • ξ).contMDiff_apply_zero.mulInvariantExp.mul
      (s • ξ).contMDiff_apply_zero.mulInvariantExp))
    (congrArg gaugeMap (funext fun y ↦ ?_)) A).trans
    (mpullback_gaugeMap_mul (mulInvariantExp_mem_gaugeGroup (hξ.smul t))
      (s • ξ).contMDiff_apply_zero.mulInvariantExp A)
  exact mulInvariantExp_add_smul (I := IG) (G := G) (ξ.val y 0 : GroupLieAlgebra IG G) t s

omit [IB.Boundaryless] in
/-- *The velocity of the gauge orbit along $`\exp(t \xi)` at every time*: the curve
$`t \mapsto (\Phi_{\exp(t \xi)}^* A)(v)` has derivative $`d_{A_t} \xi (v)` at {lean}`t`, for the
connection form $`A_t = \Phi_{\exp(t \xi)}^* A`. -/
private theorem hasDerivAt_expGaugeOrbit (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hξ : IsAdTensorialForm ξ) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (expGaugeOrbit A ξ r).val x ![v])
      ((gaugeCovariantDeriv β (expGaugeOrbit A ξ t) ξ).val x ![v]) t := by
  -- The velocity at `s = 0` of `s ↦ Φ_{exp(s ξ)}^* A_t`, which is the curve shifted by `t`.
  have h := hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul hβ
    (hA.mpullback_gaugeMap (mulInvariantExp_mem_gaugeGroup (hξ.smul t))) ξ x v
  have hshift : HasDerivAt (fun s : ℝ ↦ (expGaugeOrbit A ξ (t + s)).val x ![v])
      ((gaugeCovariantDeriv β (expGaugeOrbit A ξ t) ξ).val x ![v]) (t - t) := by
    rw [sub_self]
    refine h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    -- The curve of `h` is `expGaugeOrbit (expGaugeOrbit A ξ t) ξ`, with its definition unfolded.
    change (expGaugeOrbit A ξ (t + s)).val x ![v] =
      (expGaugeOrbit (expGaugeOrbit A ξ t) ξ s).val x ![v]
    rw [expGaugeOrbit_add hξ]
  exact (hshift.comp_sub_const t t).congr_of_eventuallyEq
    (.of_forall fun r ↦ by simp only [add_sub_cancel])

omit [IB.Boundaryless] in
/-- *The Lie algebra of the stabilizer of a connection form is $`H^0_A(ad P)`*: for a section
{lean}`ξ` of the adjoint bundle, the gauge functions $`\exp(t \xi)` fix the connection form
{lean}`A` for every $`t` exactly when {lean}`ξ` is parallel, $`d_A \xi = d\xi + [A, \xi] = 0`. -/
theorem forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hξ : IsAdTensorialForm ξ) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val x 0 : GroupLieAlgebra IG G),
        mulInvariantExp_mem_gaugeGroup (hξ.smul t)⟩ : gaugeGroup G P IB IG) ∈ gaugeStabilizer A) ↔
      gaugeCovariantDeriv β A ξ = 0 := by
  simp only [mem_gaugeStabilizer_iff]
  -- `exp(t ξ)` fixes `A` exactly when `expGaugeOrbit A ξ t = A`, by the definition of that curve.
  change (∀ t, expGaugeOrbit A ξ t = A) ↔ _
  refine ⟨fun h ↦ SmoothBundleForm.ext_eval₁ fun x v ↦ ?_, fun hd t ↦ ?_⟩
  · -- The orbit through `A` is constant, so its velocity `d_A ξ` at `t = 0` vanishes.
    have hd := hasDerivAt_expGaugeOrbit hβ hA hξ x v 0
    simp only [h] at hd
    exact hd.unique (hasDerivAt_const 0 _)
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  -- Both the orbit `t ↦ A_t(v)` and the constant `A(v)` solve `a' = dξ(v) + [a, ξ(x)]`.
  have hc : mextDeriv ξ.val x ![v] + β (A.val x ![v]) (ξ.val x 0) = 0 := by
    rw [← gaugeCovariantDeriv_val, hd, ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply]
  have hode := ODE_solution_unique_univ (s := fun _ ↦ Set.univ) (t₀ := 0)
    (v := fun _ a ↦ mextDeriv ξ.val x ![v] + β a (ξ.val x 0))
    (fun _ ↦ ((LipschitzWith.const _).add (β.flip (ξ.val x 0)).lipschitzWith).lipschitzOnWith)
    (fun r ↦ ⟨(hasDerivAt_expGaugeOrbit hβ hA hξ x v r).congr_deriv
      (gaugeCovariantDeriv_val β _ ξ x ![v]), Set.mem_univ _⟩)
    (fun _ ↦ ⟨(hasDerivAt_const _ (A.val x ![v])).congr_deriv hc.symm, Set.mem_univ _⟩)
    (by rw [expGaugeOrbit_zero])
  exact congrFun hode t

omit [IB.Boundaryless] in
/-- *The Lie algebra of the stabilizer of a connection form is the kernel of its covariant
derivative* on sections of the adjoint bundle: $`\exp(t \xi)` fixes {lean}`A` for every $`t` exactly
when $`\xi \in \ker (d_A : \Omega^0(ad P) \to \Omega^1(ad P)) = H^0_A(ad P)`. -/
theorem forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G)
        (t • (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 :
          GroupLieAlgebra IG G),
        mulInvariantExp_mem_gaugeGroup ((mem_adTensorialForms.1 ξ.property).smul t)⟩ :
          gaugeGroup G P IB IG) ∈ gaugeStabilizer A) ↔
      ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA) := by
  rw [forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff hβ hA
    (mem_adTensorialForms.1 ξ.property), mem_ker_adCovariantDeriv_iff hβ hA]

end Infinitesimal

end IsConnectionForm

end TauCeti.PrincipalBundle
