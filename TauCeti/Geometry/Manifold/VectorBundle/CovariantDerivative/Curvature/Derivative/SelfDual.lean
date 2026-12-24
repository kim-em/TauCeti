/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Bianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Form
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.HodgeStar
import scripts.DocRoles

set_option doc.verso true

/-!
# The divergence of the curvature of a connection over a four-manifold

Let $`\nabla` be a smooth connection on a vector bundle $`V` over a Riemannian manifold $`M`, with
curvature $`R`, and let $`\nabla^{T}` be a smooth torsion-free connection on the tangent bundle,
such as the Levi-Civita connection. At a point $`x`, the covariant derivative $`\nabla_v R` of the
curvature ({name}`CovariantDerivative.derivCurvatureTensor`) is antisymmetric in its two curvature
arguments, so it is a two-form on $`T_x M` with values in the endomorphisms of $`V(x)`,
{name}`CovariantDerivative.derivCurvatureForm`, with $`u \wedge w \mapsto (\nabla_v R)(u, w)`
({module}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Form`).
The second Bianchi identity for these forms
({name}`CovariantDerivative.derivCurvatureForm_cyclic_eq_zero`) says that this linear family of
two-forms is a Bianchi family in the sense of
{module}`TauCeti.Analysis.InnerProductSpace.HodgeStar.Bianchi`.

The *divergence of the curvature* at $`x`, along an orthonormal basis $`(e_i)` of $`T_x M`, is
$`a \mapsto \sum_i (\nabla_{e_i} R)(a, e_i)`, the endomorphism-valued one-form $`d_\nabla^* R`. When
$`M` has dimension four and $`T_x M` is oriented, the Hodge star acts on the form side of
$`\nabla_v R`, and the pointwise results of that file give:

* the divergence of the Hodge dual of $`\nabla R` vanishes,
  $`\sum_i (\star \nabla_{e_i} R)(a \wedge e_i) = 0`
  ({forward}`CovariantDerivative.sum_vectorFormHodgeStar_derivCurvatureForm_apply_ιMulti_eq_zero`);
* the divergence of the curvature is twice the divergence of the self-dual part of $`\nabla R`, and
  twice that of its anti-self-dual part:
  $`\sum_i (\nabla_{e_i} R)(a, e_i) = 2 \sum_i (\nabla_{e_i} R)^+(a \wedge e_i) = 2 \sum_i (\nabla_{e_i} R)^-(a \wedge e_i)`
  ({forward}`CovariantDerivative.sum_derivCurvatureTensor_eq_two_smul_sum_vectorFormSelfDualPart`,
  {forward}`CovariantDerivative.sum_derivCurvatureTensor_eq_two_smul_sum_vectorFormAntiSelfDualPart`).

Here $`(\nabla_v R)^+` is the self-dual part of the two-form $`\nabla_v R`, not the covariant
derivative of the self-dual part $`R^+` of the curvature. The two agree when $`\nabla^{T}` is
metric-compatible, such as the Levi-Civita connection, since $`\nabla_v` then commutes with $`\star`
({name}`CovariantDerivative.IsMetricCompatible.hom_hom_apply_eq_smul_add_smul_sum_sum_volumeForm_smul`).
For a field $`P` which near $`x` is the self-dual part of the curvature in a local frame with
constant inner products, the covariant derivative of $`P`, taken with the connection induced on
$`\operatorname{Hom}(TM, \operatorname{Hom}(TM, \operatorname{End} V))`, is the self-dual part of
$`\nabla_v R`
({forward}`CovariantDerivative.IsMetricCompatible.hom_hom_apply_eq_vectorFormSelfDualPart`), and the
identity above becomes $`d_\nabla^* F = 2 d_\nabla^* F^+` of four-dimensional gauge theory
({forward}`CovariantDerivative.IsMetricCompatible.sum_derivCurvatureTensor_eq_two_smul_sum_hom_hom`).
For the large-parameter Seiberg–Witten equations, whose curvature equation prescribes the self-dual
part of the curvature but not its anti-self-dual part, this is the route by which the curvature
equation controls the divergence $`\sum_i (\nabla_{e_i} R)(\cdot, e_i)` that enters the
differentiated Weitzenböck inequalities behind Taubes's gradient bound
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock")}`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`),
although $`\nabla R` itself is not bounded. For the twisted spin connection
$`\nabla + \theta \otimes J` this control is proved by the same argument applied to the scalar
two-form $`d\theta` ({name}`CovariantDerivative.IsMetricCompatible`
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.ScalarOneForm") (full := CovariantDerivative.IsMetricCompatible.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul)}`sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`,
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Divergence")}`TauCeti.SeibergWitten.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`).

## Main results

* {forward}`CovariantDerivative.sum_vectorFormHodgeStar_derivCurvatureForm_apply_ιMulti_eq_zero`:
  the divergence of the Hodge dual of $`\nabla R` vanishes in dimension four.
* {forward}`CovariantDerivative.sum_derivCurvatureTensor_eq_two_smul_sum_vectorFormSelfDualPart`,
  {forward}`CovariantDerivative.sum_derivCurvatureTensor_eq_two_smul_sum_vectorFormAntiSelfDualPart`:
  the divergence of the curvature is twice that of the self-dual part of $`\nabla R`, and twice that
  of its anti-self-dual part.
* {forward}`CovariantDerivative.IsMetricCompatible.hom_hom_apply_eq_vectorFormSelfDualPart`: for a
  metric-compatible $`\nabla^{T}`, the covariant derivative of the self-dual part of the curvature
  is the self-dual part of $`\nabla R`.
* {forward}`CovariantDerivative.IsMetricCompatible.sum_derivCurvatureTensor_eq_two_smul_sum_hom_hom`:
  $`d_\nabla^* F = 2 d_\nabla^* F^+` for a metric-compatible torsion-free $`\nabla^{T}`.

## References

* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, Section 2.1.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle Module exteriorPower
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [ContMDiffCovariantDerivative covT ∞]
  (ht : covT.torsion = 0) (x : M) [Fact (finrank ℝ (TangentSpace I x) = 4)]
  (o : Orientation ℝ (TangentSpace I x) (Fin 4)) (hkl : 2 + 2 = finrank ℝ (TangentSpace I x))
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (a : TangentSpace I x)
include ht

/-- *The divergence of the Hodge dual of $`\nabla R` vanishes* in dimension four: for a smooth
torsion-free $`\nabla^{T}`, an orientation of $`T_x M` and an orthonormal basis $`(e_i)`,
$`\sum_i (\star \nabla_{e_i} R)(a \wedge e_i) = 0`. -/
theorem sum_vectorFormHodgeStar_derivCurvatureForm_apply_ιMulti_eq_zero :
    ∑ i, o.vectorFormHodgeStar hkl (cov.derivCurvatureForm covT x (b i)) (ιMulti ℝ 2 ![a, b i]) =
      0 :=
  o.sum_vectorFormHodgeStar_apply_ιMulti_eq_zero hkl b _
    (cov.derivCurvatureForm_cyclic_eq_zero covT ht x) a

/-- *The divergence of the curvature is twice that of the self-dual part of $`\nabla R`* in
dimension four: for a smooth torsion-free $`\nabla^{T}`, an orientation of $`T_x M` and an
orthonormal basis $`(e_i)`,
$`\sum_i (\nabla_{e_i} R)(a, e_i) = 2 \sum_i (\nabla_{e_i} R)^+(a \wedge e_i)`. This is
$`d_\nabla^* F = 2 d_\nabla^* F^+` once $`\nabla_v` commutes with $`\star`, as it does for a
metric-compatible $`\nabla^{T}`. -/
theorem sum_derivCurvatureTensor_eq_two_smul_sum_vectorFormSelfDualPart :
    ∑ i, cov.derivCurvatureTensor covT x (b i) a (b i) =
      (2 : ℝ) • ∑ i, o.vectorFormSelfDualPart hkl (cov.derivCurvatureForm covT x (b i))
        (ιMulti ℝ 2 ![a, b i]) := by
  simpa using o.sum_apply_ιMulti_eq_two_smul_sum_vectorFormSelfDualPart hkl b _
    (cov.derivCurvatureForm_cyclic_eq_zero covT ht x) a

/-- *The divergence of the curvature is twice that of the anti-self-dual part of $`\nabla R`* in
dimension four: $`\sum_i (\nabla_{e_i} R)(a, e_i) = 2 \sum_i (\nabla_{e_i} R)^-(a \wedge e_i)`. This
is $`d_\nabla^* F = 2 d_\nabla^* F^-` once $`\nabla_v` commutes with $`\star`, as it does for a
metric-compatible $`\nabla^{T}`. -/
theorem sum_derivCurvatureTensor_eq_two_smul_sum_vectorFormAntiSelfDualPart :
    ∑ i, cov.derivCurvatureTensor covT x (b i) a (b i) =
      (2 : ℝ) • ∑ i, o.vectorFormAntiSelfDualPart hkl (cov.derivCurvatureForm covT x (b i))
        (ιMulti ℝ 2 ![a, b i]) := by
  simpa using o.sum_apply_ιMulti_eq_two_smul_sum_vectorFormAntiSelfDualPart hkl b _
    (cov.derivCurvatureForm_cyclic_eq_zero covT ht x) a

end CovariantDerivative

open Filter
open scoped Topology

namespace CovariantDerivative

section MetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {covT : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  (hT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT) {x : M}
  [Fact (finrank ℝ (TangentSpace I x) = 4)] (o : Orientation ℝ (TangentSpace I x) (Fin 4))
  (hkl : 2 + 2 = finrank ℝ (TangentSpace I x)) {ι : Type*} [Fintype ι]
  (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {e : ι → Π y : M, TangentSpace I y}
  (he : ∀ i, MDiffAt (T% (e i)) x) (hb : ∀ i, e i x = b i)
  (hon : ∀ i j, (fun y ↦ inner ℝ (e i y) (e j y)) =ᶠ[𝓝 x] fun _ ↦ inner ℝ (b i) (b j))
  {P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] V y →L[ℝ] V y}
  (hP :
    -- Cache the standard model instances while elaborating the nested operator spaces.
    let _ : NormedAddCommGroup (F →L[ℝ] F) := inferInstance
    let _ : NormedSpace ℝ (F →L[ℝ] F) := inferInstance
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] F →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] F →L[ℝ] F)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] V z →L[ℝ] V z) y (P y)) x)
  (hPR : ∀ᶠ y in 𝓝 x, ∀ i j, P y (e i y) (e j y) = (2⁻¹ : ℝ) •
    (cov.curvatureTensorCLM y (e i y) (e j y) + (2⁻¹ : ℝ) •
      ∑ k, ∑ l, o.volumeForm ![b i, b j, b k, b l] • cov.curvatureTensorCLM y (e k y) (e l y)))
include hT hkl he hb hon hP hPR

/-- *The covariant derivative of the self-dual part of the curvature is the self-dual part of
$`\nabla R`.* Let $`\nabla^{T}` be a metric-compatible connection on the tangent bundle, $`(e_k)` a
local frame near {lean}`x` with constant inner products and value an orthonormal basis $`(b_k)` at
{lean}`x`, and {lean}`o` an orientation of the four-dimensional $`T_x M`. If, near {lean}`x`, the
field {lean}`P` of endomorphism-valued two-forms is the self-dual part $`R^+ = (R + \star R) / 2` of
the curvature in the frame $`(e_k)`, then at {lean}`x` its covariant derivative is the self-dual
part of the covariant derivative of the curvature:
$`(\nabla_v P)(u, w) = (\nabla_v R)^+(u \wedge w)`. -/
theorem IsMetricCompatible.hom_hom_apply_eq_vectorFormSelfDualPart (v u w : TangentSpace I x)
    (s : V x) :
    covT.hom (covT.hom (cov.hom cov)) P x v u w s =
      o.vectorFormSelfDualPart hkl (cov.derivCurvatureForm covT x v) (ιMulti ℝ 2 ![u, w]) s := by
  -- Cache the nested operator norms to bound instance search for the Hom-bundle evaluations.
  let _ : NormedAddCommGroup (F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) := inferInstance
  have hR : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) y
        (cov.curvatureTensorCLM y)) := cov.contMDiff_curvatureTensorCLM
  have h := hT.hom_hom_apply_eq_smul_add_smul_sum_sum_volumeForm_smul (cov.hom cov) o b he hb hon
    (hR.mdifferentiableAt (by simp)) hP (2⁻¹) (2⁻¹)
    (hPR.mono fun y hy i j ↦ by rw [hy i j, smul_add]) v u w
  rw [← derivCurvatureTensorCLM_eq_hom] at h
  rw [h, o.vectorFormSelfDualPart_apply, LinearMap.smul_apply, LinearMap.add_apply,
    o.vectorFormHodgeStar_apply_ιMulti_two hkl b]
  simp [smul_add]

/-- *The divergence of the curvature is twice that of its self-dual part*,
$`d_\nabla^* F = 2 d_\nabla^* F^+`, for a smooth metric-compatible torsion-free $`\nabla^{T}`, such
as the Levi-Civita connection. If, near {lean}`x`, the field {lean}`P` is the self-dual part of the
curvature in a local frame $`(e_k)` with constant inner products and value the orthonormal basis
$`(b_k)` at {lean}`x`, then for every vector {lean}`a` and every $`s \in V x`,
$`\sum_i (\nabla_{b_i} R)(a, b_i)\, s = 2 \sum_i (\nabla_{b_i} P)(a, b_i)\, s`. So an equation
prescribing the self-dual part of the curvature controls the divergence of the whole curvature
through the derivative of the prescribed field. -/
theorem IsMetricCompatible.sum_derivCurvatureTensor_eq_two_smul_sum_hom_hom
    [ContMDiffCovariantDerivative covT ∞] (ht : covT.torsion = 0) (a : TangentSpace I x)
    (s : V x) :
    ∑ i, cov.derivCurvatureTensor covT x (b i) a (b i) s =
      (2 : ℝ) • ∑ i, covT.hom (covT.hom (cov.hom cov)) P x (b i) a (b i) s := by
  have h := LinearMap.congr_fun
    (cov.sum_derivCurvatureTensor_eq_two_smul_sum_vectorFormSelfDualPart covT ht x o hkl b a) s
  simp only [LinearMap.sum_apply, LinearMap.smul_apply] at h
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    (hT.hom_hom_apply_eq_vectorFormSelfDualPart cov o hkl b he hb hon hP hPR (b i) a (b i) s).symm

end MetricCompatible

end CovariantDerivative
