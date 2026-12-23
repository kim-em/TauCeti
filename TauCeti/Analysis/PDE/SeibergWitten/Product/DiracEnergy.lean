/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.ScalarOneForm
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Alternating
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Contraction
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# The integrated energy identity of the unperturbed Seiberg–Witten equations on a product

Let $`M` be an oriented Riemannian four-manifold without boundary with a parallel unit vector field
$`T`, completed to an orthonormal frame by smooth fields $`e_1, e_2, e_3` commuting with $`T`; on a
product $`S^1 \times Y` with the product metric these are $`T = \partial_s` and a frame of $`Y`. Let
$`V` be a Clifford module bundle over $`M` with a metric connection $`\nabla` compatible with
Clifford multiplication $`c` and with the Levi-Civita connection, and let $`J` be a parallel field
of skew-adjoint endomorphisms commuting with $`c`, such as multiplication by $`i` on the spinor
bundle of a $`\operatorname{Spin}^c` structure. For a smooth real one-form $`\theta`, the connection
$`\nabla' = \nabla + \theta \otimes J` has the Dirac operator $`D'` and the transverse Dirac
operator $`B'_T`, with $`D' = c(T) \nabla'_T + B'_T`.

On the spinor bundle of a $`\operatorname{Spin}^c` structure, if $`\nabla` is the spin connection of
a reference connection $`A_0` on the determinant line, then $`\nabla'` is the spin connection of
$`A = A_0 + 2 i \theta`. Write $`F_A = i F` with $`F` a real two-form. When the curvature of $`A_0`
vanishes along $`T`, as for a reference connection pulled back from $`Y`, then
$`\iota_T F = 2 \iota_T d\theta`. The curvature equation $`F_A^+ = q(\sigma)` reads
$`F^+ = q(\sigma)` with $`F^+ = (F + \star F) / 2`. The quadratic map $`q` is characterized by
$`\langle q(\sigma), \omega\rangle = \langle\!\langle \sigma, c_2(\omega) J \sigma\rangle\!\rangle / 4`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.QuadraticTwoForm")}`TauCeti.SeibergWitten.inner_quadraticTwoForm_eq_re_inner`),
and $`c_2(ds \land v^\flat) = c(T) c(v)` for $`v` orthogonal to $`T`, where
$`ds = \langle\!\langle T, \cdot\rangle\!\rangle`. The self-dual parts of the two-forms
$`ds \land v^\flat` with $`v \bot T` are all the self-dual two-forms, so for the self-dual forms
$`F^+` and $`q(\sigma)` the curvature equation is equivalent to

$`\langle\!\langle \sigma, c(T) c(v) J \sigma\rangle\!\rangle = 4 \langle ds \land v^\flat, F^+\rangle`
for every $`v \bot T`,

which is the form of the curvature equation used here.

This file combines the energy identity of the twisted Dirac operator
({name}`CovariantDerivative.IsMetricCompatible`
{name (full := CovariantDerivative.IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq)}`integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq`)
with the integrated energy identity of a two-form split along $`T`
({name}`TauCeti.SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart`): by the
curvature equation, the twisting term of the former is $`2 \langle ds \land \iota_T F, F^+\rangle`.
For every compactly supported smooth section $`\sigma` satisfying the curvature equation with a
compactly supported smooth two-form $`F`,

$`\int \|D' \sigma\|^2 = \int \|\nabla'_T \sigma\|^2 + \int \|B'_T \sigma\|^2 + \int |\iota_T F|^2 + \left(\int_M F \land F\right) / 2`

({forward}`TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`). For
a solution of the unperturbed Seiberg–Witten equations $`D' \sigma = 0` as well, and the left side
vanishes. So if $`\int_M F \land F \ge 0`, then $`\iota_T F = 0` and $`\int_M F \land F = 0`
(TauCeti.SeibergWitten.
{forward (full := TauCeti.SeibergWitten.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero)}`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`,
from {name}`TauCeti.SmoothForm`
{name (full := TauCeti.SmoothForm.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos)}`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos`).
When $`F` is the curvature of a connection on the determinant line $`L` over a closed manifold,
$`[F] = -2\pi c_1(L)`, so $`(\int_M F \land F) / 2 = 2\pi^2 \langle c_1(L)^2, [M]\rangle`, and this
is the identity
$`0 = \|\nabla_T \psi\|^2 + \|B_A \psi\|^2 + \|\iota_T F_A\|^2 + 2\pi^2 \langle c_1(L)^2, [M]\rangle`
for unperturbed solutions on $`S^1 \times Y`.

## Main results

* {forward}`TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`: the
  integrated energy identity.
* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero)}`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`:
  for a solution of the Dirac equation with $`\int_M F \land F \ge 0`, $`\iota_T F = 0` and
  $`\int_M F \land F = 0`.

## References

* S. Baldridge, _Seiberg–Witten invariants, orbifolds, and circle actions_, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem 15.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open MeasureTheory Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace G V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle G V] [VectorBundle ℝ G V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {T : Π x : M, TangentSpace I x}
  {J : Π x : M, V x →L[ℝ] V x}
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Fibre

variable (o : Manifold.Orientation I M (Fin (2 + 2)))

/-- *The twisting term at a point of the curvature equation.* Let $`T, e_1, \ldots, e_k` be an
orthonormal frame at {lean}`x`, let $`\iota_T F = 2 \iota_T d\theta` along the frame, and let
{lean}`σ` satisfy the curvature equation
$`\langle\!\langle \sigma, c(T) c(v) J \sigma\rangle\!\rangle = 4 \langle ds \land v^\flat, F^+\rangle`
for $`v \bot T`. Then the twisting term of the energy identity of $`\nabla + \theta \otimes J` at
{lean}`x` is
$`\langle\!\langle \sigma, c(T) c\left(\sum_i d\theta(T, e_i) e_i\right) J \sigma\rangle\!\rangle = 2 \langle ds \land \iota_T F, F^+\rangle`,
where $`ds = \langle\!\langle T, \cdot\rangle\!\rangle`. -/
private theorem inner_clifford_sum_mextDeriv_eq {ι : Type*} [Fintype ι] {x : M}
    {e : ι → Π y : M, TangentSpace I y} (b : OrthonormalBasis (Option ι) ℝ (TangentSpace I x))
    (hb : b none = T x) (hbe : ∀ i, b (some i) = e i x)
    (θ : SmoothForm I M ℝ 1) (F : SmoothForm I M ℝ 2)
    (hθF : ∀ i, F.val x ![T x, e i x] = 2 * mextDeriv θ.val x ![T x, e i x])
    {σ : Π y : M, V y}
    (hq : ∀ v : TangentSpace I x, ⟪v, T x⟫ = 0 →
      ⟪σ x, c x (T x) (c x v (J x (σ x)))⟫ = 4 * alternatingFormInner (TangentSpace I x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
            (innerSL ℝ v)))
        ((SmoothForm.selfDualPart o F).val x)) :
    ⟪σ x, c x (T x) (c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x) (J x (σ x)))⟫ =
      2 * alternatingFormInner (TangentSpace I x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge (RoughForm.interior T F.val x))
        ((SmoothForm.selfDualPart o F).val x) := by
  set v := ∑ i, F.val x ![T x, e i x] • e i x
  -- The contraction `ι_T F` at `x` is the metric dual of `v`.
  have hv (u : TangentSpace I x) : F.val x ![T x, u] = ⟪v, u⟫ := by
    simpa only [hb, hbe, ContinuousAlternatingMap.coe_toAlternatingMap, conj_trivial] using
      (F.val x).toAlternatingMap.apply_vecCons_eq_inner_sum b u
  -- The twisting vector is half the metric dual `v` of `ι_T F`.
  have ha : ∑ i, mextDeriv θ.val x ![T x, e i x] • e i x = (2⁻¹ : ℝ) • v := by
    simp only [v, Finset.smul_sum, smul_smul, hθF]
    exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
  have hvT : ⟪v, T x⟫ = 0 := by
    rw [← hv]
    exact (F.val x).map_eq_zero_of_eq ![T x, T x] (i := 0) (j := 1) rfl (by decide)
  -- The metric dual of `v` is the contraction `ι_T F`.
  have hflat : ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (innerSL ℝ v) =
      RoughForm.interior T F.val x := by
    rw [RoughForm.interior_apply_eq_curryLeft]
    ext w
    have hw : (Fin.cons (T x) w : Fin 2 → TangentSpace I x) = ![T x, w 0] := by
      ext j
      fin_cases j <;> rfl
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, innerSL_apply_apply]
    exact (hv (w 0)).symm.trans (congrArg (F.val x) hw.symm)
  simp only [ha, map_smul, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_right,
    hq v hvT, hflat]
  ring

end Fibre

section Integral

variable [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G V I]
  [IsContMDiffRiemannianBundle I ∞ G V] [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {cov : _root_.CovariantDerivative I G V} [ContMDiffCovariantDerivative cov ∞]
  (θ : SmoothForm I M ℝ 1)
  (hc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] G →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] G →L[ℝ] G)
      (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] V y) x (c x)))
  (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcomp : ∀ (Y : Π y : M, TangentSpace I y) (τ : Π y : M, V y), CMDiff ∞ (T% Y) →
    CMDiff ∞ (T% τ) → ∀ x u, cov (fun y ↦ c y (Y y) (τ y)) x u =
      c x (leviCivitaConnection I M Y x u) (τ x) + c x (Y x) (cov τ x u))
  (hcov : cov.IsMetricCompatible)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (G →L[ℝ] G) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hJpar : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) →
    ∀ x v, cov (fun y ↦ J y (τ y)) x v = J x (cov τ x v))
  (hTs : CMDiff ∞ (T% T)) (hTpar : ∀ x, leviCivitaConnection I M T x = 0)
  (hT1 : ∀ x, ‖T x‖ = 1) {ι : Type*} [Fintype ι] (e : ι → Π y : M, TangentSpace I y)
  (he : ∀ i, CMDiff ∞ (T% (e i)))
  (hframe : ∀ x, ∃ b : OrthonormalBasis (Option ι) ℝ (TangentSpace I x),
    b none = T x ∧ ∀ i, b (some i) = e i x)
  (hbr : ∀ i x, VectorField.mlieBracket I T (e i) x = 0)
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hσc : IsCompact (closure {x | σ x ≠ 0}))
  (hR : ∀ i x, curvatureOperator cov T (e i) σ x = 0)
  (o : Manifold.Orientation I M (Fin (2 + 2))) {F : SmoothForm I M ℝ 2}
  (hF : F ∈ compactlySupportedForms I M 2)
  (hθF : ∀ i x, F.val x ![T x, e i x] = 2 * mextDeriv θ.val x ![T x, e i x])
  (hq : ∀ x (v : TangentSpace I x), ⟪v, T x⟫ = 0 →
    ⟪σ x, c x (T x) (c x v (J x (σ x)))⟫ = 4 * alternatingFormInner (TangentSpace I x) 2
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (T x))).wedge
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ v)))
      ((SmoothForm.selfDualPart o F).val x))

local instance diracEnergyIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- {name}`IsSmoothForm.contMDiff_alternatingFormInner` needs $`C^{\infty + 1}` charts. -/
local instance diracEnergyIsManifoldTopAddOne : IsManifold I (∞ + 1) M := by
  simpa using (inferInstance : IsManifold I ∞ M)

omit [T2Space M] [I.Boundaryless] in
include hTs hframe hF hθF hq in
/-- *The integrated twisting term.* Under the curvature equation, the twisting term of the energy
identity of $`\nabla + \theta \otimes J` integrates to
$`2 \int_M \langle ds \land \iota_T F, F^+\rangle \operatorname{vol}`, where
$`ds = \langle\!\langle T, \cdot\rangle\!\rangle`. -/
private theorem integral_inner_clifford_sum_mextDeriv_eq {ds : RoughForm I M ℝ 1}
    (hds : ∀ x, ds x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x))) :
    ∫ x, ⟪σ x, c x (T x) (c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x) (J x (σ x)))⟫
        ∂riemannianVolume I M =
      2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((ds.wedge (RoughForm.interior T F.val)) x) ((SmoothForm.selfDualPart o F).val x) •
          riemannianVolumeForm o x) := by
  have hpt (x : M) :
      ⟪σ x, c x (T x) (c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x) (J x (σ x)))⟫ =
        2 * alternatingFormInner (TangentSpace I x) 2
          ((ds.wedge (RoughForm.interior T F.val)) x) ((SmoothForm.selfDualPart o F).val x) := by
    obtain ⟨b, hb, hbe⟩ := hframe x
    rw [inner_clifford_sum_mextDeriv_eq o b hb hbe θ F (fun i ↦ hθF i x) (hq x),
      RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def, hds]
  -- The one-form `ds = ⟪T, ·⟫` is smooth, so the integrand is continuous.
  have hds' : IsSmoothForm I ∞ ds := by
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y)
    have hg (x : M) : g.inner x (T x) = innerSL ℝ (T x) := by
      ext w
      simp only [g, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      -- `RiemannianBundle` installs `RiemannianBundle.g.inner` as the fibre `Inner.inner`.
      rfl
    simp only [funext hds, ← hg]
    exact isSmoothForm_ofSubsingleton_iff.2 (g.contMDiff.clm_bundle_apply hTs)
  let dsF : SmoothForm I M ℝ 1 := ⟨ds, hds'.mem_smoothBundleForms⟩
  let ιF : SmoothForm I M ℝ 1 :=
    ⟨RoughForm.interior T F.val, (F.isSmoothForm.interior hTs).mem_smoothBundleForms⟩
  have hcont := ((SmoothForm.wedge dsF ιF).isSmoothForm.contMDiff_alternatingFormInner
    (SmoothForm.selfDualPart o F).isSmoothForm).continuous
  rw [SmoothForm.coe_wedge] at hcont
  rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
    integralTopForm_smul_riemannianVolumeForm o hcont
      (by
        simpa only [formMetric_inner] using (formMetric I M (1 + 1)).hasCompactSupport_inner
          (ξ := RoughForm.wedge dsF.val ιF.val) (.inr ((mem_compactlySupportedForms I).mp
            (SmoothForm.selfDualPart_mem_compactlySupportedForms o hF))))]

include hc hskew hcomp hcov hcl hJs hJskew hJc hJpar hTs hTpar hT1 he hframe hbr hσ hσc hR hF hθF
  hq

/-- *The integrated energy identity of the unperturbed Seiberg–Witten equations on a product.* Let
$`\nabla' = \nabla + \theta \otimes J` be a Dirac connection twisted by a smooth one-form {lean}`θ`,
on an oriented Riemannian four-manifold with a parallel unit field {lean}`T` completed to an
orthonormal frame $`T, e_1, \ldots, e_k` of commuting smooth fields, with the curvature of $`\nabla`
vanishing along {lean}`T`. Let {lean}`F` be a compactly supported smooth two-form with
$`\iota_T F = 2 \iota_T d\theta`, and let the compactly supported smooth section {lean}`σ` satisfy
the curvature equation $`F^+ = q(\sigma)`, in the form
$`\langle\!\langle \sigma, c(T) c(v) J \sigma\rangle\!\rangle = 4 \langle ds \land v^\flat, F^+\rangle`
for $`v \bot T`, where $`ds = \langle\!\langle T, \cdot\rangle\!\rangle`. Then

$`\int \|D' \sigma\|^2 = \int \|\nabla'_T \sigma\|^2 + \int \|B'_T \sigma\|^2 + \int |\iota_T F|^2 + \left(\int_M F \land F\right) / 2`

for the Riemannian volume. -/
theorem integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge :
    ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x‖ ^ 2
        ∂riemannianVolume I M =
      ∫ x, ‖cov.addOneForm (smulRightOneForm θ J) σ x (T x)‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).transverseDiracOperator c T σ x‖ ^ 2
          ∂riemannianVolume I M +
        ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
          (RoughForm.interior T F.val x) ∂riemannianVolume I M +
        integralTopForm o (RoughForm.wedge F.val F.val) / 2 := by
  -- `|ι_T F|²` is continuous and supported in the compact support of `F`.
  have hιs : IsSmoothForm I ∞ (RoughForm.interior T F.val) := F.isSmoothForm.interior hTs
  have hι := (hιs.contMDiff_alternatingFormInner hιs).continuous
  have hιc : HasCompactSupport fun x ↦ alternatingFormInner (TangentSpace I x) 1
      (RoughForm.interior T F.val x) (RoughForm.interior T F.val x) := by
    simpa only [formMetric_inner] using (formMetric I M 1).hasCompactSupport_inner
      (.inl (RoughForm.isCompact_tsupport_interior T ((mem_compactlySupportedForms I).mp hF)))
  rw [IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq θ hc hskew
      hcomp hcov hcl hJs hJskew hJc hJpar hTs hTpar hT1 e he hframe hbr hσ hσc hR,
    integral_inner_clifford_sum_mextDeriv_eq θ hTs e hframe o hF hθF hq fun _ ↦ rfl,
    SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart o hT1 hTs
      (fun _ ↦ rfl) hF,
    integralTopForm_smul_riemannianVolumeForm o hι hιc]
  ring

/-- *Vanishing from the integrated energy identity.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`, if
moreover {lean}`σ` solves the Dirac equation $`D' \sigma = 0` and $`\int_M F \land F \ge 0`, then
$`\iota_T F = 0` and $`\int_M F \land F = 0`. -/
theorem interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
    (hpos : 0 ≤ integralTopForm o (RoughForm.wedge F.val F.val)) :
    RoughForm.interior T F.val = 0 ∧ integralTopForm o (RoughForm.wedge F.val F.val) = 0 := by
  -- With `D' σ = 0`, the twisting term is `-(∫ ‖∇'_T σ‖² + ∫ ‖B'_T σ‖²) ≤ 0`.
  have h := IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq θ hc
    hskew hcomp hcov hcl hJs hJskew hJc hJpar hTs hTpar hT1 e he hframe hbr hσ hσc hR
  rw [integral_inner_clifford_sum_mextDeriv_eq θ hTs e hframe o hF hθF hq fun _ ↦ rfl] at h
  simp only [hD, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at h
  have h₁ : 0 ≤ ∫ x, ‖cov.addOneForm (smulRightOneForm θ J) σ x (T x)‖ ^ 2
      ∂riemannianVolume I M := integral_nonneg fun _ ↦ sq_nonneg _
  have h₂ : 0 ≤ ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).transverseDiracOperator c T σ x‖ ^ 2
      ∂riemannianVolume I M := integral_nonneg fun _ ↦ sq_nonneg _
  exact SmoothForm.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos o
    hT1 hTs (fun _ ↦ rfl) hF (by linarith) hpos

end Integral

end TauCeti.SeibergWitten
