/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LinearBundleAction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Existence
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.RepresentationTheory.Compact.Haar
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant connections by Haar averaging

Let a group $`G`, which is a manifold, act on a manifold $`B` and on a smooth real vector bundle
$`E \to B` of finite rank by fibrewise linear isomorphisms
$`\Phi g y : E (g^{-1} \cdot y) \simeq L E y` covering the action on $`B`
({name}`TauCeti.LinearBundleAction`), smoothly in the sense that $`(g, v) \mapsto g^{-1} \cdot v` is
smooth on $`G \times E`. Each $`g` moves a connection $`\nabla` on $`E` to the connection
$`g \cdot \nabla` ({name}`TauCeti.LinearBundleAction.mapCovariantDerivative`). For a probability
measure $`\mu` on $`G`, the *Haar average* of $`\nabla` is the connection

$`\nabla^G = \nabla + \int (g \cdot \nabla - \nabla) \, d\mu(g)`

({forward}`TauCeti.LinearBundleAction.averageCovariantDerivative`), where $`g \cdot \nabla - \nabla`
is the $`\operatorname{Hom}(E, E)`-valued one-form {name}`CovariantDerivative.difference`. When $`G`
is a compact Lie group, $`\nabla` is smooth and $`\mu` is a probability measure, on sections
differentiable at $`y` it is the average of the moved connections,
$`\nabla^G \sigma y = \int (g \cdot \nabla) \sigma y \, d\mu(g)`
({forward}`TauCeti.LinearBundleAction.averageCovariantDerivative_apply`).

* *Invariance.* When $`G` is a compact Lie group, $`\nabla` is smooth and $`\mu` is a left-invariant
  probability measure, $`\nabla^G` commutes with the action:
  $`\nabla^G (g \cdot \sigma) y = \Phi g y \circ \nabla^G \sigma (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`
  ({forward}`TauCeti.LinearBundleAction.averageCovariantDerivative_smul_section`), since
  $`g \cdot (h \cdot \nabla) = (g \cdot h) \cdot \nabla` and the measure is invariant under
  $`h \mapsto g \cdot h`.
* *Smoothness.* When $`G` is a compact Hausdorff Lie group, $`\nabla` is smooth and $`\mu` is
  finite, $`\nabla^G` is smooth
  ({forward}`TauCeti.LinearBundleAction.contMDiffCovariantDerivative_averageCovariantDerivative`).
* *Existence.* Hence a smooth action of a compact Lie group on a smooth vector bundle of finite
  rank, over a σ-compact Hausdorff base, preserves some smooth connection
  ({forward}`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`): the Haar
  average of any smooth connection, which exists by a partition of unity
  ({name}`CovariantDerivative.exists_contMDiffCovariantDerivative`). The fibres need not be normed,
  as for subbundles of a tangent bundle: a trivialization identifies each fibre linearly and
  homeomorphically with the model fibre, so it carries a norm inducing its topology
  ({name}`IsNormableSpace`), with which the average is formed.

The difference $`g \cdot \nabla - \nabla` is a tensor, so the average is a connection with no
integrability condition on sections. Its smoothness is the main point. In the trivializations of
$`E` and $`TB` at $`x_0`, the averaged one-form evaluated on the sections $`\sigma` and $`X` with
constant coordinates is the integral over $`G` of the coordinates of
$`(g \cdot \nabla) \sigma y (X y) - \nabla \sigma y (X y)`. The first term is $`\Phi g y` applied to
the covariant derivative, along the smooth map $`(y, g) \mapsto g^{-1} \cdot y`, of the section
$`(y, g) \mapsto (\Phi g y)^{-1} (\sigma y)` in the direction $`(X y, 0)`, which is jointly smooth
in $`(y, g)` ({name}`CovariantDerivative.contMDiffAt_alongMap_apply_of_contMDiffAt`). Smoothness of
integrals over a compact manifold of parameters ({name}`TauCeti.contMDiffAt_parametric_integral`)
concludes. This is the argument of
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HaarAverage")}`TauCeti.LinearBundleAction.contMDiffAverageMetric`
for fibre metrics, with the connection moved by the action in place of the metric.

## Main definitions

* {forward}`TauCeti.LinearBundleAction.averageCovariantDerivative`: the Haar average $`\nabla^G` of
  a connection.

## Main results

* {forward}`TauCeti.LinearBundleAction.continuous_mapCovariantDerivative_difference_apply`: the
  differences $`g \cdot \nabla - \nabla` depend continuously on $`g`, so they can be integrated over
  a compact group.
* {forward}`TauCeti.LinearBundleAction.integrable_mapCovariantDerivative_difference_apply`: hence
  they are integrable for a finite measure.
* {forward}`TauCeti.LinearBundleAction.averageCovariantDerivative_difference_apply`:
  $`\nabla^G - \nabla` is the average of the differences $`g \cdot \nabla - \nabla`.
* {forward}`TauCeti.LinearBundleAction.averageCovariantDerivative_apply_eq_add`: $`\nabla^G` is
  $`\nabla` plus the averaged differences, on every section.
* {forward}`TauCeti.LinearBundleAction.averageCovariantDerivative_apply`: $`\nabla^G` is the average
  of the moved connections on differentiable sections.
* {forward}`TauCeti.LinearBundleAction.averageCovariantDerivative_smul_section`: $`\nabla^G` is
  invariant.
* {forward}`TauCeti.LinearBundleAction.contMDiffCovariantDerivative_averageCovariantDerivative`:
  $`\nabla^G` is smooth.
* {forward}`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`: smooth
  invariant connections exist.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §11 (invariant connections).
* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §6 ($`G`-invariant metrics and operators, obtained by averaging over a compact group).
-/

public section

open Bundle MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace TauCeti

namespace LinearBundleAction

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E IB]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [MulAction G B] (Φ : LinearBundleAction ℝ F E G)
  (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
    fun q : G × TotalSpace F E ↦
      TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))

include hΦ

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] in
/-- *The moved connection as a covariant derivative along the action.* For a section {lean}`σ`
differentiable at {lean}`y`, $`(g \cdot \nabla) \sigma y v` is {lean}`Φ g y` applied to the
covariant derivative, along the map $`(y, g) \mapsto g^{-1} \cdot y`, of the section
$`(y, g) \mapsto (\Phi g y)^{-1} (\sigma y)` in the direction $`(v, 0)`. -/
private theorem mapCovariantDerivative_apply_eq_alongMap (cov : CovariantDerivative IB F E) (g : G)
    {σ : ∀ x, E x} {y : B} (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g cov σ y v =
      Φ g y (cov.alongMap (IB.prod IG) (fun p : B × G ↦ p.2⁻¹ • p.1)
        (fun p ↦ (Φ p.2 p.1).symm (σ p.1)) (y, g) (v, 0)) := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)
  have hact := (Φ.contMDiff_inv_smul_of_contMDiff hΦ).mdifferentiable (by simp)
  have hι : MDifferentiableAt IB (IB.prod IG) (fun z : B ↦ (z, g)) y :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hW : MDifferentiableAt (IB.prod IG) (IB.prod 𝓘(ℝ, F))
      (fun p : B × G ↦ TotalSpace.mk' F (p.2⁻¹ • p.1) ((Φ p.2 p.1).symm (σ p.1))) (y, g) :=
    ((hΦ.mdifferentiable (by simp)) _).comp (y, g)
      (mdifferentiableAt_snd.prodMk (hσ.comp (y, g) mdifferentiableAt_fst))
  have hcomp := congrArg (· v) (cov.alongMap_comp (fun p : B × G ↦ p.2⁻¹ • p.1)
    (fun p ↦ (Φ p.2 p.1).symm (σ p.1)) hι (hact _)
    (Manifold.mdifferentiableAt_sectionCoord _ _ hW (mem_baseSet_trivializationAt F E _)))
  rw [mfderiv_prod_left] at hcomp
  have hpull := congrArg (· v) (cov.alongMap_pullback (fun z : B ↦ g⁻¹ • z)
    (Φ.mdifferentiable_inv_smul (hΦ' g) y) (Φ.mdifferentiableAt_inv_smul_section hΦ' g hσ))
  have hfun : (fun z : B ↦ (Φ g z).symm (σ z)) =
      fun z ↦ Φ g⁻¹ (g⁻¹ • z) (σ (g⁻¹⁻¹ • g⁻¹ • z)) :=
    funext fun z ↦ (Φ.map_inv_eq_symm g σ z).symm
  rw [mapCovariantDerivative_apply]
  congr 1
  refine (hpull.symm.trans ?_).trans hcomp
  exact congrArg (fun W ↦ cov.alongMap IB (fun z : B ↦ g⁻¹ • z) W y v) hfun.symm

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] in
/-- The difference $`g \cdot \nabla - \nabla` on a section differentiable at {lean}`y`, with the
moved connection written as a covariant derivative along the action
({name}`mapCovariantDerivative_apply_eq_alongMap`). -/
private theorem difference_apply_eq_alongMap (cov : CovariantDerivative IB F E) (g : G)
    {σ : ∀ x, E x} {y : B} (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g cov).difference
        cov y (σ y) v =
      Φ g y (cov.alongMap (IB.prod IG) (fun p : B × G ↦ p.2⁻¹ • p.1)
        (fun p ↦ (Φ p.2 p.1).symm (σ p.1)) (y, g) (v, 0)) - cov σ y v := by
  rw [CovariantDerivative.difference_apply _ _ hσ, sub_apply,
    Φ.mapCovariantDerivative_apply_eq_alongMap hΦ cov g hσ]

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B]
  [ContMDiffVectorBundle ∞ F E IB] in
/-- The difference $`g \cdot \nabla - \nabla` at {lean}`y`, with the tangent space read as its model
space {lean}`EB`. The tangent space has no norm of its own, so this is the form in which the
differences are integrated over {lean}`G`. -/
private def differenceEB [ContMDiffVectorBundle 1 F E IB] (cov : CovariantDerivative IB F E)
    (g : G) (y : B) : E y →L[ℝ] EB →L[ℝ] E y :=
  (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g cov).difference
    cov y

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B]
  [ContMDiffVectorBundle ∞ F E IB] in
/-- {name}`differenceEB` evaluated on vectors is the difference $`g \cdot \nabla - \nabla` evaluated
on them. -/
private theorem differenceEB_apply [ContMDiffVectorBundle 1 F E IB]
    (cov : CovariantDerivative IB F E) (g : G) (y : B) (u : E y) (v : TangentSpace IB y) :
    Φ.differenceEB hΦ cov g y u v =
      (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g cov).difference
        cov y u v :=
  (rfl)

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B]
  [ContMDiffVectorBundle ∞ F E IB] in
/-- The averaged one-form $`\int (g \cdot \nabla - \nabla) \, d\mu(g)` at {lean}`y`, the integral of
{name}`differenceEB` read back on the tangent space. -/
private def averageOneForm [ContMDiffVectorBundle 1 F E IB]
    (cov : CovariantDerivative IB F E) [MeasurableSpace G] (μ : Measure G) (y : B) :
    E y →L[ℝ] TangentSpace IB y →L[ℝ] E y :=
  haveI := VectorBundle.finiteDimensional ℝ F E y
  (∫ g, Φ.differenceEB hΦ cov g y ∂μ : E y →L[ℝ] EB →L[ℝ] E y)

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B]
  [ContMDiffVectorBundle ∞ F E IB] in
/-- *The Haar average of a connection.* For a smooth action {lean}`Φ` of a group {lean}`G`, a
measure {lean}`μ` on {lean}`G` and a connection $`\nabla` on {lean}`E`, the connection
$`\nabla + \int (g \cdot \nabla - \nabla) \, d\mu(g)`. When {lean}`G` is a compact Lie group,
$`\nabla` is smooth and {lean}`μ` is a probability measure, on sections differentiable at $`y` it is
the average $`\int (g \cdot \nabla) \, d\mu(g)` of the moved connections
({forward}`TauCeti.LinearBundleAction.averageCovariantDerivative_apply`). -/
def averageCovariantDerivative [ContMDiffVectorBundle 1 F E IB]
    (cov : CovariantDerivative IB F E) [MeasurableSpace G] (μ : Measure G) :
    CovariantDerivative IB F E :=
  cov.addOneForm (Φ.averageOneForm hΦ cov μ)

variable [LieGroup IG ∞ G]

/-- *Joint smoothness of the moved connections.* For a smooth connection, a section {lean}`σ` and a
vector field {lean}`X` smooth at {lean}`x₀`, the vectors $`(g \cdot \nabla) \sigma y (X y)`, written
as the covariant derivatives along the action of {name}`mapCovariantDerivative_apply_eq_alongMap`,
depend smoothly on $`(y, g)` near $`(x_0, g_0)`. -/
private theorem contMDiffAt_apply_alongMap
    (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {σ : ∀ x, E x} {X : Π x : B, TangentSpace IB x} {x₀ : B} (g₀ : G)
    (hσ : CMDiffAt ∞ (T% σ) x₀) (hX : CMDiffAt ∞ (T% X) x₀) :
    ContMDiffAt (IB.prod IG) (IB.prod 𝓘(ℝ, F)) ∞
      (fun p : B × G ↦ TotalSpace.mk' F p.1 (Φ p.2 p.1 (cov.alongMap (IB.prod IG)
        (fun p : B × G ↦ p.2⁻¹ • p.1) (fun p ↦ (Φ p.2 p.1).symm (σ p.1)) p (X p.1, 0))))
      (x₀, g₀) := by
  have hW : ContMDiffAt (IB.prod IG) (IB.prod 𝓘(ℝ, F)) ∞
      (fun p : B × G ↦ TotalSpace.mk' F (p.2⁻¹ • p.1) ((Φ p.2 p.1).symm (σ p.1))) (x₀, g₀) :=
    hΦ.contMDiffAt.comp (x₀, g₀) (contMDiffAt_snd.prodMk (hσ.comp (x₀, g₀) contMDiffAt_fst))
  -- The vector field `(X, 0)` on `B × G`.
  have hXp : ContMDiffAt (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, EB × EG)) ∞
      (fun p : B × G ↦ TotalSpace.mk' (EB × EG) (E := TangentSpace (IB.prod IG)) p
        ((X p.1, 0) : TangentSpace (IB.prod IG) p)) (x₀, g₀) :=
    (contMDiff_equivTangentBundleProd_symm (I := IB) (M := B) (I' := IG) (M' := G)).contMDiffAt.comp
      (x₀, g₀) ((hX.comp (x₀, g₀) contMDiffAt_fst).prodMk
        ((contMDiff_zeroSection ℝ (TangentSpace IG : G → Type _)).contMDiffAt.comp (x₀, g₀)
          contMDiffAt_snd))
  -- The covariant derivative along a map loses one derivative, so its smoothness lemma asks for
  -- the bundle, the map and the section at order `n + 1`; for `n := ∞` that is `∞ + 1 = ∞`
  -- (`ENat.coe_top_add_one`).
  have : ContMDiffVectorBundle ((∞ : ℕ∞ω) + 1) F E IB := .of_le ENat.coe_top_add_one.le
  have hA := cov.contMDiffAt_alongMap_apply_of_contMDiffAt (n := ∞)
    ((Φ.contMDiff_inv_smul_of_contMDiff hΦ).contMDiffAt.of_le ENat.coe_top_add_one.le)
    (hW.of_le ENat.coe_top_add_one.le) hXp
  -- Move the result forward by `g`, which is moving it back by `g⁻¹`.
  refine (hΦ.contMDiffAt.comp (x₀, g₀)
    (((contMDiff_inv IG ∞).contMDiffAt.comp (x₀, g₀) contMDiffAt_snd).prodMk
      hA)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  exact Φ.totalSpaceMk_apply p.2 p.1 _

variable (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- *The moved connections depend continuously on the group element.* For a smooth connection
$`\nabla`, the difference $`g \cdot \nabla - \nabla`, evaluated at {lean}`y` on a vector {lean}`u`
and a tangent vector {lean}`v`, depends continuously on $`g`. -/
theorem continuous_mapCovariantDerivative_difference_apply (y : B) (u : E y)
    (v : TangentSpace IB y) :
    Continuous fun g : G ↦
      (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g cov).difference
        cov y u v := by
  -- Evaluate the differences on the extensions `σ` of `u` and `X` of `v`.
  rw [← FiberBundle.extend_apply_self EB (E := TangentSpace IB) v,
    ← FiberBundle.extend_apply_self F u]
  set σ := FiberBundle.extend F u
  set X := FiberBundle.extend EB (E := TangentSpace IB) v
  have hσ : CMDiffAt ∞ (T% σ) y := FiberBundle.contMDiffAt_extend IB F u
  have hX : CMDiffAt ∞ (T% X) y := FiberBundle.contMDiffAt_extend IB EB (V := TangentSpace IB) v
  simp_rw [Φ.difference_apply_eq_alongMap hΦ cov _ (hσ.mdifferentiableAt (by simp))]
  refine Continuous.sub ?_ continuous_const
  refine ((FiberBundle.totalSpaceMk_isInducing F E y).continuous_iff).2 ?_
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  exact ((Φ.contMDiffAt_apply_alongMap hΦ cov g₀ hσ hX).continuousAt).comp
    (continuous_const.prodMk continuous_id).continuousAt

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)

/-- *The moved connections are integrable in the group element.* For a smooth connection $`\nabla`
and a finite measure {lean}`μ` on a compact Lie group, the difference $`g \cdot \nabla - \nabla`,
evaluated at {lean}`y` on a vector {lean}`u` and a tangent vector {lean}`v`, is integrable in $`g`.
-/
theorem integrable_mapCovariantDerivative_difference_apply [IsFiniteMeasure μ] (y : B) (u : E y)
    (v : TangentSpace IB y) :
    Integrable (fun g : G ↦
      (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g cov).difference
        cov y u v) μ :=
  (Φ.continuous_mapCovariantDerivative_difference_apply hΦ cov y u
    v).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The averaged one-form $`\int (g \cdot \nabla - \nabla) \, d\mu(g)` at {lean}`y`, evaluated on
vectors, is the integral of the differences evaluated on them. -/
private theorem averageOneForm_apply [IsFiniteMeasure μ] (y : B) (u : E y)
    (v : TangentSpace IB y) :
    Φ.averageOneForm hΦ cov μ y u v =
      ∫ g, (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g
        cov).difference cov y u v ∂μ := by
  have := VectorBundle.finiteDimensional ℝ F E y
  -- Instance search for the normed group of maps into maps, `E y →L[ℝ] EB →L[ℝ] E y`, exceeds its
  -- budget once the fibre-metric API (imported for metric connections) is in scope; supply it.
  let : NormedAddCommGroup (E y →L[ℝ] EB →L[ℝ] E y) := ContinuousLinearMap.toNormedAddCommGroup
  have hc : Continuous fun g : G ↦ Φ.differenceEB hΦ cov g y :=
    continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦
      (Φ.continuous_mapCovariantDerivative_difference_apply hΦ cov y u v).congr fun g ↦
        (Φ.differenceEB_apply hΦ cov g y u v).symm
  rw [averageOneForm]
  -- `ContinuousLinearMap.integral_apply` cannot rewrite here: `averageOneForm` is applied as a map
  -- on the tangent space, while the integral is a map on `EB`; `trans` matches the two.
  refine (congrArg (fun f : EB →L[ℝ] E y ↦ f v) (ContinuousLinearMap.integral_apply
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) u)).trans ?_
  rw [ContinuousLinearMap.integral_apply
    ((hc.clm_apply continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)) v]
  simp only [differenceEB_apply]

/-- *The Haar average is $`\nabla` plus the averaged differences.* For a compact Lie group
{lean}`G`, a smooth connection $`\nabla` and a finite measure {lean}`μ`, on every section {lean}`σ`,
$`\nabla^G \sigma y v = \nabla \sigma y v + \int (g \cdot \nabla - \nabla) (\sigma y) v \, d\mu(g)`.
-/
theorem averageCovariantDerivative_apply_eq_add [IsFiniteMeasure μ] (σ : ∀ x, E x) (y : B)
    (v : TangentSpace IB y) :
    Φ.averageCovariantDerivative hΦ cov μ σ y v = cov σ y v +
      ∫ g, (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g
        cov).difference cov y (σ y) v ∂μ := by
  rw [averageCovariantDerivative, CovariantDerivative.addOneForm_apply,
    add_apply, averageOneForm_apply]

/-- *The difference of the Haar average from $`\nabla` is the average of the differences.* For a
compact Lie group {lean}`G`, a smooth connection $`\nabla` and a finite measure {lean}`μ`,
$`(\nabla^G - \nabla) u v = \int (g \cdot \nabla - \nabla) u v \, d\mu(g)`. -/
theorem averageCovariantDerivative_difference_apply [IsFiniteMeasure μ] (y : B) (u : E y)
    (v : TangentSpace IB y) :
    (Φ.averageCovariantDerivative hΦ cov μ).difference cov y u v =
      ∫ g, (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g
        cov).difference cov y u v ∂μ := by
  rw [CovariantDerivative.difference_apply_eq_extend, sub_apply,
    Φ.averageCovariantDerivative_apply_eq_add, FiberBundle.extend_apply_self]
  abel

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [LieGroup IG ∞ G]
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
/-- The moved connections, on a section differentiable at {lean}`y`, are $`\nabla` plus the
differences.
-/
private theorem mapCovariantDerivative_apply_eq_add (g : G) {σ : ∀ x, E x} {y : B}
    (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g cov σ y v =
      cov σ y v +
        (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g
          cov).difference cov y (σ y) v := by
  rw [CovariantDerivative.difference_apply _ _ hσ]
  simp

/-- *The Haar average is the average of the moved connections.* For a compact Lie group {lean}`G`, a
smooth connection $`\nabla` and a probability measure {lean}`μ`, on a section {lean}`σ`
differentiable at {lean}`y`, $`\nabla^G \sigma y = \int (g \cdot \nabla) \sigma y \, d\mu(g)`. -/
theorem averageCovariantDerivative_apply [IsProbabilityMeasure μ] {σ : ∀ x, E x} {y : B}
    (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.averageCovariantDerivative hΦ cov μ σ y v =
      ∫ g, Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g cov σ y v
        ∂μ := by
  have := VectorBundle.finiteDimensional ℝ F E y
  simp_rw [Φ.averageCovariantDerivative_apply_eq_add,
    Φ.mapCovariantDerivative_apply_eq_add hΦ cov _ hσ]
  rw [integral_add (integrable_const _)
    (Φ.integrable_mapCovariantDerivative_difference_apply hΦ cov μ y (σ y) v), integral_const,
    probReal_univ, one_smul]

/-- *The Haar average is invariant.* For a compact Lie group {lean}`G`, a smooth connection
$`\nabla` and a left-invariant probability measure {lean}`μ`, the Haar average $`\nabla^G` commutes
with the action: on a section {lean}`σ` differentiable at $`g^{-1} \cdot y`,
$`\nabla^G (g \cdot \sigma) y = \Phi g y \circ \nabla^G \sigma (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`.
-/
theorem averageCovariantDerivative_smul_section [IsProbabilityMeasure μ] [MeasurableMul G]
    [μ.IsMulLeftInvariant] (g : G)
    {σ : ∀ x, E x} {y : B} (hσ : MDiffAt (T% σ) (g⁻¹ • y)) :
    Φ.averageCovariantDerivative hΦ cov μ (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
      (Φ g y : E (g⁻¹ • y) →L[ℝ] E y) ∘L Φ.averageCovariantDerivative hΦ cov μ σ (g⁻¹ • y) ∘L
        mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Φ.averageCovariantDerivative_apply hΦ cov μ (Φ.mdifferentiableAt_smul_section hΦ' g hσ),
    Φ.averageCovariantDerivative_apply hΦ cov μ hσ, ContinuousLinearEquiv.coe_coe,
    ← ContinuousLinearEquiv.integral_comp_comm]
  -- `g • (h • ∇) = (g * h) • ∇`, and the measure is left-invariant.
  have h (k : G) : Φ g y (Φ.mapCovariantDerivative hΦ' k cov σ (g⁻¹ • y)
      (mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y v)) =
      Φ.mapCovariantDerivative hΦ' (g * k) cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y v := by
    rw [← Φ.mapCovariantDerivative_mapCovariantDerivative hΦ',
      Φ.mapCovariantDerivative_apply_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  simp_rw [h]
  exact (integral_mul_left_eq_self
    (fun k ↦ Φ.mapCovariantDerivative hΦ' k cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y v) g).symm

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- *Joint smoothness of the differences.* Let $`\sigma` and $`X` be the sections with constant
coordinates {lean}`w` and {lean}`v` in the trivializations of {lean}`E` and $`TB` at {lean}`x₀`. The
coordinates of $`(g \cdot \nabla - \nabla) (\sigma y) (X y)` in the trivialization at {lean}`x₀` are
smooth in $`(y, g)` near $`(x_0, g_0)`. -/
private theorem contMDiffAt_trivializationAt_difference (x₀ : B) (g₀ : G) (w : F) (v : EB) :
    ContMDiffAt (IB.prod IG) 𝓘(ℝ, F) ∞ (Function.uncurry fun (y : B) (g : G) ↦
      (trivializationAt F E x₀ ⟨y,
        (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g
          cov).difference cov y ((trivializationAt F E x₀).symm y w)
          ((trivializationAt EB (TangentSpace IB) x₀).symm y v)⟩).2) (x₀, g₀) := by
  set e := trivializationAt F E x₀
  set eT := trivializationAt EB (TangentSpace IB) x₀
  have hU : e.baseSet ∩ eT.baseSet ∈ 𝓝 x₀ :=
    Filter.inter_mem (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀))
      (eT.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EB (TangentSpace IB) x₀))
  set σ : ∀ x, E x := fun z ↦ e.symm z w
  set X : Π x : B, TangentSpace IB x := fun z ↦ eT.symm z v
  have hσ := e.contMDiffOn_section_symm (IB := IB) (n := ∞) subset_rfl
    (contMDiffOn_const (c := w))
  have hX := eT.contMDiffOn_section_symm (IB := IB) (n := ∞) subset_rfl
    (contMDiffOn_const (c := v))
  -- The moved connection, as a covariant derivative along the action, is jointly smooth.
  have hA := (contMDiffAt_totalSpace_iff.1 (Φ.contMDiffAt_apply_alongMap hΦ cov g₀ (σ := σ) (X := X)
    (hσ.contMDiffAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)))
    (hX.contMDiffAt (eT.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt EB (TangentSpace IB) x₀))))).2
  -- So is the connection itself, which does not depend on `g`.
  have hcov : ContMDiffAt IB 𝓘(ℝ, F) ∞ (fun y ↦ (e ⟨y, cov σ y (X y)⟩).2) x₀ := by
    -- `contMDiffOn_apply` asks for the section at order `n + 1`; here `∞ + 1 = ∞`.
    have h := cov.contMDiffOn_apply (e.open_baseSet.inter eT.open_baseSet) (X := X) (σ := σ)
      (hX.mono Set.inter_subset_right)
      ((hσ.mono Set.inter_subset_left).of_le ENat.coe_top_add_one.le)
    exact (contMDiffAt_section_iff x₀).1 (h.contMDiffAt hU)
  refine (hA.sub (hcov.comp (x₀, g₀) contMDiffAt_fst)).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds hU Filter.univ_mem] with ⟨y, g⟩ ⟨⟨hy, _⟩, _⟩
  have hσy : MDiffAt (T% σ) y :=
    (hσ.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  -- Restate the goal with `σ` and `X`, so that `difference_apply_eq_alongMap` can rewrite it.
  change (e ⟨y, _⟩).2 = (e ⟨y, _⟩).2 - (e ⟨y, _⟩).2
  rw [Φ.difference_apply_eq_alongMap hΦ cov g hσy (X y)]
  simp only [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, map_sub]

/-- In the trivializations at {lean}`x₀`, the averaged one-form evaluated on the sections with
constant coordinates {lean}`w` and {lean}`v` is the integral of the coordinates of the differences.
-/
private theorem trivializationAt_averageOneForm_apply [IsFiniteMeasure μ] (x₀ : B) {y : B}
    (hy : y ∈ (trivializationAt F E x₀).baseSet)
    (hyT : y ∈ (trivializationAt EB (TangentSpace IB) x₀).baseSet) (w : F) (v : EB) :
    (trivializationAt (F →L[ℝ] EB →L[ℝ] F) (fun x ↦ E x →L[ℝ] TangentSpace IB x →L[ℝ] E x) x₀
      ⟨y, Φ.averageOneForm hΦ cov μ y⟩).2 w v =
      ∫ g, (trivializationAt F E x₀ ⟨y,
        (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)) g
          cov).difference cov y ((trivializationAt F E x₀).symm y w)
          ((trivializationAt EB (TangentSpace IB) x₀).symm y v)⟩).2 ∂μ := by
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ hy hyT hy, averageOneForm_apply]
  simp only [Trivialization.coe_linearMapAt_of_mem _ hy]
  set e := trivializationAt F E x₀
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy,
    ← e.coe_continuousLinearEquivAt_eq (R := ℝ) hy, ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [e.coe_continuousLinearEquivAt_eq (R := ℝ) hy,
    e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy]

/-- *The Haar average of a smooth connection is smooth.* For a compact Hausdorff Lie group
{lean}`G`, a smooth connection $`\nabla` and a finite measure {lean}`μ`, the Haar average
$`\nabla^G` is smooth.
-/
theorem contMDiffCovariantDerivative_averageCovariantDerivative [T2Space G] [IsFiniteMeasure μ] :
    CovariantDerivative.ContMDiffCovariantDerivative
      (Φ.averageCovariantDerivative hΦ cov μ) ∞ := by
  unfold averageCovariantDerivative
  refine CovariantDerivative.ContMDiffCovariantDerivative.addOneForm inferInstance fun x₀ ↦ ?_
  refine (contMDiffAt_section_iff x₀).2 (contMDiffAt_clm_apply.2 fun w ↦
    contMDiffAt_clm_apply.2 fun v ↦ ?_)
  -- In the trivializations at `x₀`, each value is an integral over the compact group of a function
  -- which is smooth in `(y, g)`.
  refine (contMDiffAt_parametric_integral (J := IG) (μ := μ) fun g₀ ↦
    Φ.contMDiffAt_trivializationAt_difference hΦ cov x₀ g₀ w v).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E x₀),
    (trivializationAt EB (TangentSpace IB) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt EB (TangentSpace IB) x₀)] with y hy hyT
  exact Φ.trivializationAt_averageOneForm_apply hΦ cov μ x₀ hy hyT w v

end LinearBundleAction

/-- *Smooth invariant connections exist.* A smooth linear action of a compact Lie group {lean}`G` on
a smooth real vector bundle of finite rank, over a σ-compact Hausdorff manifold modelled on a
finite-dimensional space, preserves some smooth connection $`\nabla`: for every $`g` and every
section $`\sigma` differentiable at $`g^{-1} \cdot y`,
$`\nabla (g \cdot \sigma) y = \Phi g y \circ \nabla \sigma (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`.
It is the Haar average of any smooth connection. The fibres need not carry norms: they may be any
topological vector spaces making {lean}`E` a vector bundle, such as subspaces of tangent spaces. -/
theorem LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
    [SigmaCompactSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
    [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E IB]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [CompactSpace G] [T2Space G] [MulAction G B] (Φ : LinearBundleAction ℝ F E G)
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) :
    ∃ cov : CovariantDerivative IB F E, CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      ∀ (g : G) {σ : ∀ x, E x} {y : B}, MDiffAt (T% σ) (g⁻¹ • y) →
        cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
          (Φ g y : E (g⁻¹ • y) →L[ℝ] E y) ∘L cov σ (g⁻¹ • y) ∘L
            mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y := by
  -- Norm each fibre compatibly with its topology and its linear structure: it is linearly
  -- homeomorphic to `F` by a trivialization, hence normable and Hausdorff.
  have (x : B) : IsNormableSpace ℝ (E x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F E x).isNormableSpace
  have (x : B) : T2Space (E x) := FiberBundle.t2Space F E x
  let _ (x : B) : SeminormedAddCommGroup (E x) := IsNormableSpace.toSeminormedAddCommGroup ℝ (E x)
  let _ (x : B) : NormedAddCommGroup (E x) :=
    NormedAddCommGroup.ofSeparation fun _ hv ↦ (inseparable_zero_iff_norm.2 hv).eq
  let _ (x : B) : NormedSpace ℝ (E x) := IsNormableSpace.toNormedSpace ℝ (E x)
  obtain ⟨cov, hcov⟩ := CovariantDerivative.exists_contMDiffCovariantDerivative
    (I := IB) (F := F) (V := E) (n := ⊤) (k := ∞) (by simp)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  borelize G
  let μ : Measure G := haarProb G
  exact ⟨Φ.averageCovariantDerivative hΦ cov μ,
    Φ.contMDiffCovariantDerivative_averageCovariantDerivative hΦ cov μ,
    fun g _ _ hσ ↦ Φ.averageCovariantDerivative_smul_section hΦ cov μ g hσ⟩

end TauCeti
